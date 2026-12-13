import LeanSVM.Compiler.LowerEffects
import LeanSVM.Compiler.LowerScratchCore

/-!
Syscall buffer framing for roadmap Steps 74, 75, 77 and 78.
Intervals are natural-address intervals, with explicit no-wrap obligations.
The runtime represents log64 observations as decimal strings, rather than tuples.
CPI invocations retain pointers: equality of that record does not imply equality of
pointed-to instruction data, program keys, metas or signer seeds. Furthermore arbitrary
host handlers can inspect private memory. CPI agreement therefore needs an explicit
host read contract, in addition to argument decoding and account-memory agreement.
-/
namespace LeanSVM.Compiler.LowerSyscallFraming

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerScratchObs
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.LowerProofs

abbrev Memory := UInt64 → UInt8
abbrev Args := UInt64 × UInt64 × UInt64 × UInt64 × UInt64

/-- Half-open byte interval without modular endpoint arithmetic. -/
def Buffer (p : UInt64) (n : Nat) (a : UInt64) : Prop :=
  p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + n

/-- Geometry needed to protect machine spills, ABI slots and live read buffers. -/
def BufferSeparated (p : UInt64) (n : Nat) (reserved : UInt64 → Prop) : Prop :=
  ∀ a, Buffer p n a → ¬ reserved a

/-- Appending exactly the runtime's five-word decimal observation. -/
def logHost (h : SvmMeta) (a b c d e : UInt64) : SvmMeta :=
  { h with logs := h.logs ++ [s!"{a} {b} {c} {d} {e}"] }

theorem log64_exact (m : Memory) (h : SvmMeta) (a b c d e : UInt64) :
    solanaSyscallSem.call "sol_log_64_" (a, b, c, d, e) m h =
      some (0, m, logHost h a b c d e) := rfl

theorem log64_observation (priv : Input → UInt64 → Prop) (x : Input)
    (m₁ m₂ : Memory) (h : SvmMeta) (a b c d e : UInt64)
    (hm : MemAgreeOutside (priv x) m₁ m₂) :
    ObsEqOutside priv x ⟨0, m₁, logHost h a b c d e⟩
      ⟨0, m₂, logHost h a b c d e⟩ := ⟨rfl, rfl, hm⟩

theorem writeBytes_meta (s : SvmState) (p : UInt64) (bs : List UInt8) :
    (s.writeBytes p bs).toMeta = s.toMeta := by
  induction bs generalizing s p with
  | nil => rfl
  | cons b bs ih => exact ih (s.writeU8 p b) (p + 1)

/-- Identical writes preserve agreement even when the write buffer intersects privacy. -/
theorem writeBytes_agree (R : UInt64 → Prop) (s t : SvmState) (p : UInt64) (bs : List UInt8)
    (hm : MemAgreeOutside R s.mem t.mem) :
    MemAgreeOutside R (s.writeBytes p bs).mem (t.writeBytes p bs).mem := by
  induction bs generalizing s t p with
  | nil => exact hm
  | cons b bs ih =>
    apply ih
    intro a ha
    simp only [SvmState.writeU8]
    split
    · rfl
    · exact hm a ha

/-- The read footprint follows modular pointer arithmetic exactly, including wrapping reads. -/
def BytesVisible (R : UInt64 → Prop) (p : UInt64) : Nat → Prop
  | 0 => True
  | n + 1 => ¬ R p ∧ BytesVisible R (p + 1) n

theorem readBytes_agree (R : UInt64 → Prop) (s t : SvmState) (p : UInt64) (n : Nat)
    (hm : MemAgreeOutside R s.mem t.mem) (hr : BytesVisible R p n) :
    s.readBytes p n = t.readBytes p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [SvmState.readBytes]
    rw [show s.readU8 p = t.readU8 p from hm p hr.1, ih (p + 1) hr.2]

/-- Exact modular addresses read by the runtime's two 32-bit halves. -/
def WordVisible (R : UInt64 → Prop) (p : UInt64) : Prop :=
  ∀ q ∈ [p, p + 1, p + 2, p + 3, p + 4, (p + 4) + 1, (p + 4) + 2, (p + 4) + 3], ¬ R q

theorem readWord_agree (R : UInt64 → Prop) (s t : SvmState) (p : UInt64)
    (hm : MemAgreeOutside R s.mem t.mem) (hr : WordVisible R p) : s.readU64 p = t.readU64 p := by
  have he (q : UInt64) (hq : q ∈
      [p, p + 1, p + 2, p + 3, p + 4, (p + 4) + 1, (p + 4) + 2, (p + 4) + 3]) := hm q (hr q hq)
  simp only [SvmState.readU64, SvmState.readU32]
  rw [he p (by simp), he (p + 1) (by simp), he (p + 2) (by simp), he (p + 3) (by simp),
    he (p + 4) (by simp), he ((p + 4) + 1) (by simp),
    he ((p + 4) + 2) (by simp), he ((p + 4) + 3) (by simp)]

/-- Covers both words of every descriptor and every byte of each referenced slice. -/
def SlicesVisible (R : UInt64 → Prop) (s : SvmState) (p : UInt64) : Nat → Prop
  | 0 => True
  | n + 1 => WordVisible R p ∧ WordVisible R (p + 8) ∧
    BytesVisible R (s.readU64 p) (s.readU64 (p + 8)).toNat ∧
    SlicesVisible R s (p + 16) n

theorem readSlices_agree (R : UInt64 → Prop) (s t : SvmState) (p : UInt64) (n : Nat)
    (hm : MemAgreeOutside R s.mem t.mem) (hr : SlicesVisible R s p n) :
    s.readSliceVec p n = t.readSliceVec p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have hp := readWord_agree R s t p hm hr.1
    have hl := readWord_agree R s t (p + 8) hm hr.2.1
    simp only [SvmState.readSliceVec, ← hp, ← hl]
    rw [readBytes_agree R s t _ _ hm hr.2.2.1, ih (p + 16) hr.2.2.2]

/-- Scalar argument validation is independent of memory. -/
def ShaValid (p n out : UInt64) : Prop :=
  (out == 0 || (n != 0 && (p == 0 || p.toNat % 8 != 0)) || n > 20000) = false

theorem sha256_exact (m : Memory) (h : SvmMeta) (p n out : UInt64) (hv : ShaValid p n out) :
    solanaSyscallSem.call "sol_sha256" (p, n, out, 0, 0) m h =
      some (0, ((SvmState.ofMemMeta m h).writeBytes out
        (Sha256.hash ((SvmState.ofMemMeta m h).readSliceVec p n.toNat))).mem, h) := by
  unfold ShaValid at hv
  simp only [solanaSyscallSem, sysSha256, hv, Bool.false_eq_true, ite_false]
  rw [writeBytes_meta, SvmState.toMeta_ofMemMeta]

theorem sha256_buffer_frame (s : SvmState) (p n out : UInt64)
    (hn : out.toNat + 32 ≤ 2 ^ 64) :
    let t := s.writeBytes out (Sha256.hash (s.readSliceVec p n.toNat))
    t.readBytes out 32 = Sha256.hash (s.readSliceVec p n.toNat) ∧
    t.toMeta = s.toMeta ∧ ∀ a, ¬ Buffer out 32 a → t.mem a = s.mem a := by
  dsimp only
  have hl := Sha256.hash_length (s.readSliceVec p n.toNat)
  constructor
  · have hr := SvmState.readBytes_writeBytes_same s out
      (Sha256.hash (s.readSliceVec p n.toNat)) (by omega)
    rwa [hl] at hr
  · refine ⟨writeBytes_meta _ _ _, ?_⟩
    intro a ha
    apply SvmState.writeBytes_mem_outside
    · omega
    · unfold Buffer at ha
      omega

theorem sha256_observation (priv : Input → UInt64 → Prop) (x : Input)
    (m₁ m₂ : Memory) (h : SvmMeta) (p n out : UInt64)
    (hm : MemAgreeOutside (priv x) m₁ m₂)
    (hr : SlicesVisible (priv x) (SvmState.ofMemMeta m₁ h) p n.toNat) :
    let s := SvmState.ofMemMeta m₁ h
    let t := SvmState.ofMemMeta m₂ h
    ObsEqOutside priv x
      ⟨0, (s.writeBytes out (Sha256.hash (s.readSliceVec p n.toNat))).mem, h⟩
      ⟨0, (t.writeBytes out (Sha256.hash (t.readSliceVec p n.toNat))).mem, h⟩ := by
  dsimp only
  rw [← readSlices_agree (priv x) (SvmState.ofMemMeta m₁ h) (SvmState.ofMemMeta m₂ h) p n.toNat hm hr]
  exact ⟨rfl, rfl, writeBytes_agree _ _ _ _ _ hm⟩

/-- All successful digest writes protect arbitrary disjoint machine/ABI/read regions. -/
theorem sha256_protected (s : SvmState) (p n out : UInt64) (reserved : UInt64 → Prop)
    (hn : out.toNat + 32 ≤ 2 ^ 64) (hs : BufferSeparated out 32 reserved)
    (a : UInt64) (ha : reserved a) :
    (s.writeBytes out (Sha256.hash (s.readSliceVec p n.toNat))).mem a = s.mem a :=
  (sha256_buffer_frame s p n out hn).2.2 a (fun hb => hs a hb ha)

/-- A selected PDA result, before output pointer validation. -/
def pdaResult (s : SvmState) (p n pid : UInt64) : Option (List UInt8 × UInt8) :=
  (decodeSignerSeedGroup s.mem p n.toNat).bind (fun seeds => tryFindPda seeds (s.readBytes pid 32))

def PdaValid (p n pid out bump : UInt64) : Prop :=
  (pid == 0 || n > MAX_PDA_SEEDS || (n != 0 && (p == 0 || p.toNat % 8 != 0))) = false ∧
  n ≠ MAX_PDA_SEEDS ∧
  (out == 0 || bump == 0 || (out.toNat ≤ bump.toNat && bump.toNat < out.toNat + 32)) = false

theorem pda_run (s : SvmState) (p n pid out bp : UInt64)
    (seeds digest : List UInt8) (bump : UInt8) (hv : PdaValid p n pid out bp)
    (hd : decodeSignerSeedGroup s.mem p n.toNat = some seeds)
    (hf : tryFindPda seeds (s.readBytes pid 32) = some (digest, bump)) :
    sysTryFindProgramAddress p n pid out bp s = .ok 0 ((s.writeU8 bp bump).writeBytes out digest) := by
  unfold sysTryFindProgramAddress
  rw [hv.1]
  simp only [Bool.false_eq_true, ite_false]
  rw [hd]
  rw [beq_false_of_ne hv.2.1]
  simp only [Bool.false_eq_true, ite_false, tryFindPdaDecoded]
  rw [hf]
  unfold applyPdaResult
  rw [hv.2.2]
  rfl

theorem pda_exact (m : Memory) (h : SvmMeta) (p n pid out bp : UInt64)
    (seeds digest : List UInt8) (bump : UInt8) (hv : PdaValid p n pid out bp)
    (hd : decodeSignerSeedGroup m p n.toNat = some seeds)
    (hf : tryFindPda seeds ((SvmState.ofMemMeta m h).readBytes pid 32) = some (digest, bump)) :
    solanaSyscallSem.call "sol_try_find_program_address" (p, n, pid, out, bp) m h =
      some (0, (((SvmState.ofMemMeta m h).writeU8 bp bump).writeBytes out digest).mem, h) := by
  change (match sysTryFindProgramAddress p n pid out bp (SvmState.ofMemMeta m h) with
    | .ok rc s => some (rc, s.mem, s.toMeta)
    | .err _ _ => none) = _
  rw [pda_run (SvmState.ofMemMeta m h) p n pid out bp seeds digest bump hv hd hf]
  dsimp only
  rw [writeBytes_meta]
  rfl

theorem pda_buffer_frame (s : SvmState) (out bp : UInt64) (digest : List UInt8) (bump : UInt8)
    (hl : digest.length = 32) (hn : out.toNat + 32 ≤ 2 ^ 64)
    (hs : ¬ Buffer out 32 bp) :
    let t := (s.writeU8 bp bump).writeBytes out digest
    t.readBytes out 32 = digest ∧ t.readU8 bp = bump ∧ t.toMeta = s.toMeta ∧
      ∀ a, ¬ (Buffer out 32 a ∨ a = bp) → t.mem a = s.mem a := by
  dsimp only
  constructor
  · have hr := SvmState.readBytes_writeBytes_same (s.writeU8 bp bump) out digest (by omega)
    rwa [hl] at hr
  · have frame (a : UInt64) (ha : ¬ Buffer out 32 a) :
        ((s.writeU8 bp bump).writeBytes out digest).mem a = (s.writeU8 bp bump).mem a := by
      apply SvmState.writeBytes_mem_outside
      · omega
      · unfold Buffer at ha
        omega
    refine ⟨?_, ?_, ?_⟩
    · change ((s.writeU8 bp bump).writeBytes out digest).mem bp = bump
      rw [frame bp hs]
      simp [SvmState.writeU8]
    · rw [writeBytes_meta]
      rfl
    · intro a ha
      rw [frame a (fun hb => ha (Or.inl hb))]
      simp [SvmState.writeU8, show a ≠ bp from fun he => ha (Or.inr he)]

theorem pda_observation (priv : Input → UInt64 → Prop) (x : Input)
    (s t : SvmState) (out bp : UInt64) (digest : List UInt8) (bump : UInt8)
    (hm : MemAgreeOutside (priv x) s.mem t.mem) (hh : s.toMeta = t.toMeta) :
    ObsEqOutside priv x
      ⟨0, ((s.writeU8 bp bump).writeBytes out digest).mem, s.toMeta⟩
      ⟨0, ((t.writeU8 bp bump).writeBytes out digest).mem, t.toMeta⟩ := by
  refine ⟨rfl, hh, writeBytes_agree _ _ _ _ _ ?_⟩
  intro a ha
  simp only [SvmState.writeU8]
  split
  · rfl
  · exact hm a ha

/-- Matching seed decoding and visible program bytes determine the exact PDA and bump. -/
theorem pda_inputs_agree (R : UInt64 → Prop) (s t : SvmState) (p n pid : UInt64)
    (hm : MemAgreeOutside R s.mem t.mem)
    (hd : decodeSignerSeedGroup s.mem p n.toNat = decodeSignerSeedGroup t.mem p n.toNat)
    (hr : BytesVisible R pid 32) : pdaResult s p n pid = pdaResult t p n pid := by
  unfold pdaResult
  rw [hd, readBytes_agree R s t pid 32 hm hr]

/-- Overlapping PDA and bump outputs are rejected whenever derivation finds a result. -/
theorem pda_overlap_rejected (s : SvmState) (out : UInt64) (digest : List UInt8) (bump : UInt8)
    :
    applyPdaResult out out s (some (digest, bump)) = .err Err.invalidInstructionData s := by
  simp [applyPdaResult]

/-- A buffer overlapping protected byte 47 cannot receive a separation certificate. -/
theorem overlapping_write_rejected : ¬ BufferSeparated 16 32 (fun a => a = 47) := by
  intro hs
  exact hs 47 (by exact ⟨by decide, by decide⟩) rfl

/-- The actual decoded pointer-bearing instruction and account-info record. -/
def invocation (m : Memory) (h : SvmMeta) (a : Args) : CpiInvocation :=
  decodeCpiInvocation m a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2
    h.callerProgramId h.txDataAllocated h.callerSlotPrivileges

def cpiWindows (m prop : Memory) (h : SvmMeta) (inv : CpiInvocation) :=
  inv.infos.filterMap (cpiWriteWindowOf m prop inv · (cpiModeOf (SvmState.ofMemMeta m h) inv))

def cpiMemory (m prop : Memory) (h : SvmMeta) (inv : CpiInvocation) : Memory :=
  fun a => if (cpiWindows m prop h inv).any (·.contains a) then prop a else m a

def cpiReturn (m : Memory) (h : SvmMeta) (inv : CpiInvocation) : List UInt8 × List UInt8 :=
  match h.cpiReturnDataHandler m inv with
  | none => ([], [])
  | some (pid, bytes) => if bytes.isEmpty then ([], []) else (bytes, pid)

def cpiHost (m prop : Memory) (h : SvmMeta) (inv : CpiInvocation) : SvmMeta :=
  { h with
    txDataAllocated := h.txDataAllocated + cpiTotalDataIncrease m prop inv inv.infos
    returnData := (cpiReturn m h inv).1
    returnDataProgramId := (cpiReturn m h inv).2
    cpiTrace := h.cpiTrace ++ [inv] }

/-- Runtime guard facts for a successful CPI, with no observation conclusion.
Baseline snapshots must be absent: otherwise the exact host metadata embeds all post-memory.
The callee proposal is tied to the real handler, not selected independently of execution. -/
structure CpiReady (m prop : Memory) (h : SvmMeta) (a : Args) : Prop where
  pointers : (a.1 == 0 || (a.2.2.1 != 0 && a.2.1 == 0) || a.2.2.1 > 255) = false
  privileges : cpiPrivilegesValid m (invocation m h a) = true
  infos : cpiAccountInfosValid (invocation m h a) = true
  baseline : h.cpiBaselineMem = none
  callee : h.cpiHandler m (invocation m h a) = (0, prop)
  committed : (cpiModeOf (SvmState.ofMemMeta m h) (invocation m h a) == .committed &&
    !cpiCommittedWritebackOk m prop (invocation m h a)) = false
  lengths : cpiDataLensValid m prop (invocation m h a) (invocation m h a).infos = true
  budget :
    (h.txDataAllocated + cpiTotalDataIncrease m prop (invocation m h a) (invocation m h a).infos <
      h.txDataAllocated ||
    h.txDataAllocated + cpiTotalDataIncrease m prop (invocation m h a) (invocation m h a).infos >
      MAX_TX_DATA_ALLOC) = false

theorem invoke_exact (m prop : Memory) (h : SvmMeta) (a : Args) (hr : CpiReady m prop h a) :
    solanaSyscallSem.call "sol_invoke_signed_c" a m h =
      some (0, cpiMemory m prop h (invocation m h a), cpiHost m prop h (invocation m h a)) := by
  simp only [solanaSyscallSem, sysInvokeSignedC, hr.pointers, Bool.false_eq_true, ite_false]
  change (match (if !cpiPrivilegesValid m (invocation m h a) ||
      !cpiAccountInfosValid (invocation m h a) then _ else _ : SvmStep UInt64) with
    | .ok rc s => some (rc, s.mem, s.toMeta)
    | .err _ _ => none) = _
  simp only [hr.privileges, hr.infos, Bool.not_true, Bool.or_self, Bool.false_eq_true, ite_false]
  simp only [SvmState.ofMemMeta, hr.baseline, Option.isSome_none, Bool.false_and,
    Bool.false_eq_true, ite_false]
  have hc := hr.callee
  unfold invocation at hc
  rw [hc]
  simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
  have hcomm := hr.committed
  unfold invocation at hcomm
  simp only [SvmState.ofMemMeta, hr.baseline] at hcomm
  rw [hcomm]
  simp only [Bool.false_eq_true, ite_false]
  have hl := hr.lengths
  have hb := hr.budget
  unfold invocation at hl hb
  rw [hl]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  rw [hb]
  simp only [Bool.false_eq_true, ite_false]
  simp only [cpiHost, cpiReturn, SvmState.toMeta, invocation, hr.baseline]
  rfl

/-- Agreement of individual host reads and proposals is sufficient for exact CPI observations.
No privacy restriction is placed on the argument buffers. The read agreements must be
established for the chosen callee and account layout, since arbitrary handlers read all memory. -/
theorem invoke_observation (priv : Input → UInt64 → Prop) (x : Input)
    (m₁ m₂ prop₁ prop₂ : Memory) (h : SvmMeta) (a : Args)
    (hm : MemAgreeOutside (priv x) m₁ m₂)
    (hp : MemAgreeOutside (priv x) prop₁ prop₂)
    (hi : invocation m₁ h a = invocation m₂ h a)
    (hw : cpiWindows m₁ prop₁ h (invocation m₁ h a) = cpiWindows m₂ prop₂ h (invocation m₂ h a))
    (hg : cpiTotalDataIncrease m₁ prop₁ (invocation m₁ h a) (invocation m₁ h a).infos =
      cpiTotalDataIncrease m₂ prop₂ (invocation m₂ h a) (invocation m₂ h a).infos)
    (hd : cpiReturn m₁ h (invocation m₁ h a) = cpiReturn m₂ h (invocation m₂ h a)) :
    ObsEqOutside priv x
      ⟨0, cpiMemory m₁ prop₁ h (invocation m₁ h a), cpiHost m₁ prop₁ h (invocation m₁ h a)⟩
      ⟨0, cpiMemory m₂ prop₂ h (invocation m₂ h a), cpiHost m₂ prop₂ h (invocation m₂ h a)⟩ := by
  refine ⟨rfl, ?_, ?_⟩
  · unfold cpiHost
    rw [hg, hd, hi]
  · intro addr ha
    simp only [cpiMemory, hw]
    split
    · exact hp addr ha
    · exact hm addr ha

/-- Actual CPI calls with equal decoding, host reads and callee proposals have identical
return codes, complete host traces/metadata and memory outside the selected private region. -/
theorem invoke_calls_agree (priv : Input → UInt64 → Prop) (x : Input)
    (m₁ m₂ prop₁ prop₂ : Memory) (h : SvmMeta) (a : Args)
    (ready₁ : CpiReady m₁ prop₁ h a) (ready₂ : CpiReady m₂ prop₂ h a)
    (hm : MemAgreeOutside (priv x) m₁ m₂) (hp : MemAgreeOutside (priv x) prop₁ prop₂)
    (hi : invocation m₁ h a = invocation m₂ h a)
    (hw : cpiWindows m₁ prop₁ h (invocation m₁ h a) = cpiWindows m₂ prop₂ h (invocation m₂ h a))
    (hg : cpiTotalDataIncrease m₁ prop₁ (invocation m₁ h a) (invocation m₁ h a).infos =
      cpiTotalDataIncrease m₂ prop₂ (invocation m₂ h a) (invocation m₂ h a).infos)
    (hd : cpiReturn m₁ h (invocation m₁ h a) = cpiReturn m₂ h (invocation m₂ h a)) :
    let y : Output := ⟨0, cpiMemory m₁ prop₁ h (invocation m₁ h a), cpiHost m₁ prop₁ h (invocation m₁ h a)⟩
    let z : Output := ⟨0, cpiMemory m₂ prop₂ h (invocation m₂ h a), cpiHost m₂ prop₂ h (invocation m₂ h a)⟩
    solanaSyscallSem.call "sol_invoke_signed_c" a m₁ h = some (y.retCode, y.finalMem, y.finalHost) ∧
    solanaSyscallSem.call "sol_invoke_signed_c" a m₂ h = some (z.retCode, z.finalMem, z.finalHost) ∧
      ObsEqOutside priv x y z :=
  ⟨invoke_exact _ _ _ _ ready₁, invoke_exact _ _ _ _ ready₂,
    invoke_observation priv x m₁ m₂ prop₁ prop₂ h a hm hp hi hw hg hd⟩

/-- A real source extern call with all five arguments and a live scalar return. -/
def syscallSource (sym : String) (a : Args) : MonoProgram :=
  { entry := `entry
    decls := [{
      name := `entry
      params := [0]
      body := .letBind 1 (.externCall sym [.lit (.uint64 a.1), .lit (.uint64 a.2.1),
        .lit (.uint64 a.2.2.1), .lit (.uint64 a.2.2.2.1), .lit (.uint64 a.2.2.2.2)]) (.ret 1) }] }

/-- A real IR syscall, with separate registers for each positional argument. -/
def syscallIR (sym : String) (a : Args) : Program :=
  { entry := { name := "syscall", params := #[0], blocks := #[
      { id := 0, stmts := #[.constImm 1 a.1, .constImm 2 a.2.1, .constImm 3 a.2.2.1,
          .constImm 4 a.2.2.2.1, .constImm 5 a.2.2.2.2, .syscall (some 6) sym #[1, 2, 3, 4, 5]],
        term := .ret 6 }] }
    rodata := ByteArray.empty }

/-- Symbolic execution of the source and IR programs for arbitrary successful host calls. -/
theorem syscall_halts (sym : String) (a : Args) (x : Input) (rv : UInt64) (m : Memory) (h : SvmMeta)
    (hc : solanaSyscallSem.call sym a x.initMem x.hostState = some (rv, m, h)) :
    MonoHalts (syscallSource sym a) [] x ⟨rv, m, h⟩ ∧
      IRHalts (syscallIR sym a) x ⟨rv, m, h⟩ := by
  constructor
  · have hs : MonoStep (syscallSource sym a) [] (MonoState.init (syscallSource sym a) x)
        (.running (.ret 1) ((MonoEnv.empty.bind 0 (.scalar x.ptr)).bind 1 (.scalar rv)) []
          ⟨m, h, x.initStackSp⟩) := by
      apply MonoStep.letVal
      simp [evalRhs, evalAtoms, evalAtom, litVal, sysArgs, hc]
    exact .step hs (.step (.retTop rfl) (.refl _))
  · refine ⟨1, ?_⟩
    unfold IRHaltsWithFuel evalIRProg
    simp [syscallIR, evalIRProgBlocks, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm,
      initFuncIRState, findBlock?, bindParallelVals, IRState.setVReg, evalCallArgs, hc]

/-- Positive witness: all five arbitrary log words reach both operational semantics. -/
theorem log64_halts (x : Input) (a b c d e : UInt64) :
    MonoHalts (syscallSource "sol_log_64_" (a, b, c, d, e)) [] x
      ⟨0, x.initMem, logHost x.hostState a b c d e⟩ ∧
    IRHalts (syscallIR "sol_log_64_" (a, b, c, d, e)) x
      ⟨0, x.initMem, logHost x.hostState a b c d e⟩ :=
  syscall_halts _ _ _ _ _ _ (log64_exact _ _ _ _ _ _ _)

/-- Positive witness: arbitrary slice descriptors and arbitrary input memory. -/
theorem sha256_halts (x : Input) (p n out : UInt64) (hv : ShaValid p n out) :
    let m := ((SvmState.ofMemMeta x.initMem x.hostState).writeBytes out
      (Sha256.hash ((SvmState.ofMemMeta x.initMem x.hostState).readSliceVec p n.toNat))).mem
    MonoHalts (syscallSource "sol_sha256" (p, n, out, 0, 0)) [] x ⟨0, m, x.hostState⟩ ∧
      IRHalts (syscallIR "sol_sha256" (p, n, out, 0, 0)) x ⟨0, m, x.hostState⟩ :=
  syscall_halts _ _ _ _ _ _ (sha256_exact _ _ _ _ _ hv)

/-- Positive witness for every selected canonical PDA and bump, without evaluating crypto in tactics. -/
theorem pda_halts (x : Input) (p n pid out bp : UInt64) (seeds digest : List UInt8) (bump : UInt8)
    (hv : PdaValid p n pid out bp) (hd : decodeSignerSeedGroup x.initMem p n.toNat = some seeds)
    (hf : tryFindPda seeds ((SvmState.ofMemMeta x.initMem x.hostState).readBytes pid 32) =
      some (digest, bump)) :
    let m := (((SvmState.ofMemMeta x.initMem x.hostState).writeU8 bp bump).writeBytes out digest).mem
    MonoHalts (syscallSource "sol_try_find_program_address" (p, n, pid, out, bp)) [] x
      ⟨0, m, x.hostState⟩ ∧
    IRHalts (syscallIR "sol_try_find_program_address" (p, n, pid, out, bp)) x ⟨0, m, x.hostState⟩ :=
  syscall_halts _ _ _ _ _ _ (pda_exact _ _ _ _ _ _ _ _ _ _ hv hd hf)

/-- Positive CPI witness: actual argument decoding, guards, handler, trace and return data. -/
theorem invoke_halts (x : Input) (a : Args) (prop : Memory) (hr : CpiReady x.initMem prop x.hostState a) :
    let inv := invocation x.initMem x.hostState a
    let m := cpiMemory x.initMem prop x.hostState inv
    let h := cpiHost x.initMem prop x.hostState inv
    MonoHalts (syscallSource "sol_invoke_signed_c" a) [] x ⟨0, m, h⟩ ∧
      IRHalts (syscallIR "sol_invoke_signed_c" a) x ⟨0, m, h⟩ :=
  syscall_halts _ _ _ _ _ _ (invoke_exact _ _ _ _ hr)

/-- Failed canonical search returns one without touching memory or any host metadata. -/
theorem pda_none_exact (m : Memory) (h : SvmMeta) (p n pid out bp : UInt64)
    (seeds : List UInt8) (hv : PdaValid p n pid out bp)
    (hd : decodeSignerSeedGroup m p n.toNat = some seeds)
    (hf : tryFindPda seeds ((SvmState.ofMemMeta m h).readBytes pid 32) = none) :
    solanaSyscallSem.call "sol_try_find_program_address" (p, n, pid, out, bp) m h = some (1, m, h) := by
  have run : sysTryFindProgramAddress p n pid out bp (SvmState.ofMemMeta m h) =
      .ok 1 (SvmState.ofMemMeta m h) := by
    unfold sysTryFindProgramAddress
    rw [hv.1]
    simp only [Bool.false_eq_true, ite_false, SvmState.mem_ofMemMeta, hd]
    rw [beq_false_of_ne hv.2.1]
    simp only [Bool.false_eq_true, ite_false, tryFindPdaDecoded]
    rw [hf]
    rfl
  change (match sysTryFindProgramAddress p n pid out bp (SvmState.ofMemMeta m h) with
    | .ok rc t => some (rc, t.mem, t.toMeta)
    | .err _ _ => none) = _
  rw [run]
  rfl

/-- Unconditional PDA non-vacuity over arbitrary memory and hosts. Both possible canonical
search outcomes execute the real syscall in both semantics. The halting relations bind the output. -/
theorem zero_seed_pda_halts (x : Input) :
    ∃ y, MonoHalts (syscallSource "sol_try_find_program_address" (0, 0, 1, 64, 96)) [] x y ∧
      IRHalts (syscallIR "sol_try_find_program_address" (0, 0, 1, 64, 96)) x y := by
  have hv : PdaValid 0 0 1 64 96 := ⟨rfl, by decide, rfl⟩
  cases hf : tryFindPda [] ((SvmState.ofMemMeta x.initMem x.hostState).readBytes 1 32) with
  | none =>
    exact ⟨⟨1, x.initMem, x.hostState⟩,
      syscall_halts "sol_try_find_program_address" (0, 0, 1, 64, 96) x 1 x.initMem x.hostState
        (pda_none_exact x.initMem x.hostState 0 0 1 64 96 [] hv rfl hf)⟩
  | some pair =>
    rcases pair with ⟨digest, bump⟩
    exact ⟨_, pda_halts x 0 0 1 64 96 [] digest bump hv rfl hf⟩

/-- Unconditional SHA witness on arbitrary memory, with the exact empty-message digest. -/
theorem empty_sha256_halts (x : Input) :
    let s := SvmState.ofMemMeta x.initMem x.hostState
    let y : Output := ⟨0, (s.writeBytes 16 (Sha256.hash [])).mem, x.hostState⟩
    MonoHalts (syscallSource "sol_sha256" (0, 0, 16, 0, 0)) [] x y ∧
      IRHalts (syscallIR "sol_sha256" (0, 0, 16, 0, 0)) x y :=
  sha256_halts x 0 0 16 rfl

/-- Combined actual-call and observation theorem for SHA buffer writes. -/
theorem sha256_calls_agree (priv : Input → UInt64 → Prop) (x : Input)
    (m₁ m₂ : Memory) (h : SvmMeta) (p n out : UInt64) (hv : ShaValid p n out)
    (hm : MemAgreeOutside (priv x) m₁ m₂)
    (hr : SlicesVisible (priv x) (SvmState.ofMemMeta m₁ h) p n.toNat) :
    let s := SvmState.ofMemMeta m₁ h
    let t := SvmState.ofMemMeta m₂ h
    let y : Output := ⟨0, (s.writeBytes out (Sha256.hash (s.readSliceVec p n.toNat))).mem, h⟩
    let z : Output := ⟨0, (t.writeBytes out (Sha256.hash (t.readSliceVec p n.toNat))).mem, h⟩
    solanaSyscallSem.call "sol_sha256" (p, n, out, 0, 0) m₁ h =
      some (y.retCode, y.finalMem, y.finalHost) ∧
    solanaSyscallSem.call "sol_sha256" (p, n, out, 0, 0) m₂ h =
      some (z.retCode, z.finalMem, z.finalHost) ∧ ObsEqOutside priv x y z :=
  ⟨sha256_exact _ _ _ _ _ hv, sha256_exact _ _ _ _ _ hv,
    sha256_observation priv x m₁ m₂ h p n out hm hr⟩

/-- Selected canonical PDA/bump bytes agree, and both actual calls have equal observations. -/
theorem pda_calls_agree (priv : Input → UInt64 → Prop) (x : Input)
    (m₁ m₂ : Memory) (h : SvmMeta) (p n pid out bp : UInt64)
    (seeds digest : List UInt8) (bump : UInt8) (hv : PdaValid p n pid out bp)
    (hm : MemAgreeOutside (priv x) m₁ m₂)
    (hd₁ : decodeSignerSeedGroup m₁ p n.toNat = some seeds)
    (hd₂ : decodeSignerSeedGroup m₂ p n.toNat = some seeds)
    (hr : BytesVisible (priv x) pid 32)
    (hf : tryFindPda seeds ((SvmState.ofMemMeta m₁ h).readBytes pid 32) = some (digest, bump)) :
    let s := SvmState.ofMemMeta m₁ h
    let t := SvmState.ofMemMeta m₂ h
    let y : Output := ⟨0, ((s.writeU8 bp bump).writeBytes out digest).mem, h⟩
    let z : Output := ⟨0, ((t.writeU8 bp bump).writeBytes out digest).mem, h⟩
    solanaSyscallSem.call "sol_try_find_program_address" (p, n, pid, out, bp) m₁ h =
      some (y.retCode, y.finalMem, y.finalHost) ∧
    solanaSyscallSem.call "sol_try_find_program_address" (p, n, pid, out, bp) m₂ h =
      some (z.retCode, z.finalMem, z.finalHost) ∧ ObsEqOutside priv x y z := by
  have he := readBytes_agree (priv x) (SvmState.ofMemMeta m₁ h) (SvmState.ofMemMeta m₂ h) pid 32 hm hr
  refine ⟨pda_exact _ _ _ _ _ _ _ _ _ _ hv hd₁ hf,
    pda_exact _ _ _ _ _ _ _ _ _ _ hv hd₂ (he ▸ hf), ?_⟩
  simpa only [SvmState.toMeta_ofMemMeta] using
    pda_observation priv x (SvmState.ofMemMeta m₁ h) (SvmState.ofMemMeta m₂ h) out bp digest bump hm
      ((SvmState.toMeta_ofMemMeta m₁ h).trans (SvmState.toMeta_ofMemMeta m₂ h).symm)

/-- An actual changed byte beyond the advertised buffer refutes its frame claim. -/
theorem outside_write_detected (s : SvmState) (v : UInt8) (hv : v ≠ s.mem 48) :
    ¬ (∀ a, ¬ Buffer 16 32 a → (s.writeU8 48 v).mem a = s.mem a) := by
  intro hf
  have he := hf 48 (by simp [Buffer])
  simp only [SvmState.writeU8, beq_self_eq_true, ite_true] at he
  exact hv he

/-- This permitted host demonstrates why decoded invocation equality alone is insufficient. -/
def inspectingHost : SvmMeta :=
  { cpiHandler := fun m _ => ((m 99).toUInt64, m) }

def zeroMemory : Memory := fun _ => 0

def privateByteMemory : Memory := fun a => if a = 99 then 1 else 0

def emptyCpiArgs : Args := (1, 0, 0, 0, 0)

theorem empty_cpi_ready : CpiReady zeroMemory zeroMemory inspectingHost emptyCpiArgs := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem empty_cpi_halts (x : Input) :
    let y := { x with initMem := zeroMemory, hostState := inspectingHost }
    let inv := invocation zeroMemory inspectingHost emptyCpiArgs
    MonoHalts (syscallSource "sol_invoke_signed_c" emptyCpiArgs) [] y
      ⟨0, cpiMemory zeroMemory zeroMemory inspectingHost inv,
        cpiHost zeroMemory zeroMemory inspectingHost inv⟩ ∧
    IRHalts (syscallIR "sol_invoke_signed_c" emptyCpiArgs) y
      ⟨0, cpiMemory zeroMemory zeroMemory inspectingHost inv,
        cpiHost zeroMemory zeroMemory inspectingHost inv⟩ :=
  invoke_halts _ _ _ empty_cpi_ready

/-- Private byte 99 does not belong to the instruction or account descriptors. -/
theorem cpi_private_inputs_agree :
    MemAgreeOutside (fun a => a = 99) zeroMemory privateByteMemory ∧
    invocation zeroMemory inspectingHost emptyCpiArgs =
      invocation privateByteMemory inspectingHost emptyCpiArgs := by
  constructor
  · intro a ha
    simp [zeroMemory, privateByteMemory, ha]
  · rfl

/-- The very same host rejects the second memory after inspecting private scratch.
Both decoded invocations and every outside byte agree, but the actual calls differ. -/
theorem cpi_private_read_changes_call :
    solanaSyscallSem.call "sol_invoke_signed_c" emptyCpiArgs privateByteMemory inspectingHost = none ∧
    solanaSyscallSem.call "sol_invoke_signed_c" emptyCpiArgs zeroMemory inspectingHost ≠ none := by
  constructor
  · have he : sysInvokeSignedC 1 0 0 0 0 (SvmState.ofMemMeta privateByteMemory inspectingHost) =
        .err 1 (SvmState.ofMemMeta privateByteMemory inspectingHost) := rfl
    change (match sysInvokeSignedC 1 0 0 0 0 (SvmState.ofMemMeta privateByteMemory inspectingHost) with
      | .ok rc t => some (rc, t.mem, t.toMeta)
      | .err _ _ => none) = none
    rw [he]
  · rw [invoke_exact zeroMemory zeroMemory inspectingHost emptyCpiArgs empty_cpi_ready]
    exact Option.some_ne_none _

/-- The counterexample also has identical pointed-to program keys. Its instruction data,
metas, account infos and signer groups are all empty, so those complete inputs agree too. -/
theorem cpi_private_program_keys_agree : memReadBytes zeroMemory 0 32 =
    memReadBytes privateByteMemory 0 32 := rfl

/-- The unconditional Step 74 premise is false for the runtime's arbitrary host handlers. -/
theorem invoke_does_not_respect_arbitrary_privacy :
    ¬ LowerEffects.Respects (fun a => a = 99) "sol_invoke_signed_c" := by
  intro hr
  obtain ⟨m, hc, _⟩ := hr emptyCpiArgs zeroMemory privateByteMemory inspectingHost 0
    (cpiMemory zeroMemory zeroMemory inspectingHost (invocation zeroMemory inspectingHost emptyCpiArgs))
    (cpiHost zeroMemory zeroMemory inspectingHost (invocation zeroMemory inspectingHost emptyCpiArgs))
    cpi_private_inputs_agree.1 (invoke_exact _ _ _ _ empty_cpi_ready)
  rw [cpi_private_read_changes_call.1] at hc
  contradiction

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerSyscallFraming."
end LeanSVM.Compiler.LowerSyscallFraming
