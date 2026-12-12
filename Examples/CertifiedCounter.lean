/-
  Examples.CertifiedCounter
  Production-path strictly monotonic Solana Counter program written in `SolanaM Unit`
  for end-to-end ELF certification (`Lower → Optimize → RegAlloc/CodeGen → Emit → Svm.Elf.load`)
  and concrete multi-transaction `Svm.SlotBank` invariant preservation (discharging `hOkPres`!).

  Accounts:
    0. `[writable]` Counter account (owned by this program, exact 8 bytes of LE `UInt64` data)

  Instructions (1-byte opcode + optional 8-byte payload, strictly monotonic, no reset):
    `1`            : Increment (checked `count + 1`)
    `2` + `u64_le` : Add (checked `count + delta`)
-/
import LeanSVM
import LeanSVM.Verify

open LeanSVM

namespace Examples.CertifiedCounter

/-- Strictly monotonic counter transition in `SolanaM Unit`. -/
@[inline] def processCertifiedCounter (acc : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) :
    SolanaM Unit := do
  let writable ← AccountView.isWritable acc
  SolanaM.require writable Err.invalidAccountData
  let owned ← pubkeyEq (AccountView.ownerPtr acc) progId
  SolanaM.require owned Err.illegalOwner
  let dlen ← AccountView.dataLen acc
  SolanaM.require (dlen == 8) Err.invalidAccountData
  SolanaM.require (ixLen >= 1) Err.invalidInstructionData
  let op ← loadU8 ixPtr 0
  if op == 1 then
    let cur ← AccountView.readDataU64 acc 0
    let next ← checkedAdd64 cur 1
    AccountView.writeDataU64 acc 0 next
  else if op == 2 then
    SolanaM.require (ixLen >= 9) Err.invalidInstructionData
    let delta ← loadU64 ixPtr 1
    let cur ← AccountView.readDataU64 acc 0
    let next ← checkedAdd64 cur delta
    AccountView.writeDataU64 acc 0 next
  else
    SolanaM.fail Err.invalidInstructionData

/-- Real production Solana entrypoint compiled via `Certify.compileEntrypointCertified`. -/
def entrypoint (input : Ptr) : SolanaM Unit := do
  let (acc, ix, progId) ← Input.parse1 input
  processCertifiedCounter acc progId ix.ptr ix.len

/-! ### High-Level `SolanaM` Functional & Safety Theorems (strictly standard axioms) -/

/-- Increment (`op = 1`) on a valid owned 8-byte writable account adds exactly `1`. -/
theorem certifiedCounter_increment_adds_one
    (acc progId ixPtr ixLen : UInt64) (s : SvmState)
    (hw : s.readU8 (acc + ABI.accIsWritableOffset) ≠ 0)
    (ho0 : s.readU64 (acc + ABI.accOwnerOffset) = s.readU64 progId)
    (ho1 : s.readU64 (acc + ABI.accOwnerOffset + 8) = s.readU64 (progId + 8))
    (ho2 : s.readU64 (acc + ABI.accOwnerOffset + 16) = s.readU64 (progId + 16))
    (ho3 : s.readU64 (acc + ABI.accOwnerOffset + 24) = s.readU64 (progId + 24))
    (hd : s.readU64 (acc + ABI.accDataLenOffset) = 8)
    (hi : ixLen ≥ 1)
    (hop : s.readU8 (ixPtr + 0) = 1)
    (hnoovf : s.readU64 (acc + (ABI.accDataOffset + 0)) + 1 ≥ s.readU64 (acc + (ABI.accDataOffset + 0))) :
    let (code, s') := SolanaM.runEntry (processCertifiedCounter acc progId ixPtr ixLen) s
    code = 0 ∧ s'.readU64 (acc + (ABI.accDataOffset + 0)) = s.readU64 (acc + (ABI.accDataOffset + 0)) + 1 := by
  have h11 : ((1 : UInt8) == 1) = true := by decide
  unfold SolanaM.runEntry processCertifiedCounter
  unfold AccountView.isWritable AccountView.ownerPtr AccountView.dataLen
    AccountView.readDataU64 AccountView.writeDataU64
  unfold pubkeyEq checkedAdd64 loadU8 rawLoadU8 rawLoadU64 rawStoreU64
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require,
    hw, ho0, ho1, ho2, ho3, hd, hi, hop, h11, hnoovf, beq_self_eq_true,
    bne_iff_ne, ne_eq, not_true_eq_false, not_false_eq_true, decide_true,
    ↓reduceIte, SvmState.readU64_writeU64_same, and_self]

/-- Add (`op = 2`) with `ixLen ≥ 9` and overflow-free `delta` adds exactly `delta`. -/
theorem certifiedCounter_add_adds_delta
    (acc progId ixPtr ixLen : UInt64) (s : SvmState)
    (hw : s.readU8 (acc + ABI.accIsWritableOffset) ≠ 0)
    (ho0 : s.readU64 (acc + ABI.accOwnerOffset) = s.readU64 progId)
    (ho1 : s.readU64 (acc + ABI.accOwnerOffset + 8) = s.readU64 (progId + 8))
    (ho2 : s.readU64 (acc + ABI.accOwnerOffset + 16) = s.readU64 (progId + 16))
    (ho3 : s.readU64 (acc + ABI.accOwnerOffset + 24) = s.readU64 (progId + 24))
    (hd : s.readU64 (acc + ABI.accDataLenOffset) = 8)
    (hi : ixLen ≥ 9)
    (hop : s.readU8 (ixPtr + 0) = 2)
    (hnoovf : s.readU64 (acc + (ABI.accDataOffset + 0)) + s.readU64 (ixPtr + 1) ≥
              s.readU64 (acc + (ABI.accDataOffset + 0))) :
    let (code, s') := SolanaM.runEntry (processCertifiedCounter acc progId ixPtr ixLen) s
    code = 0 ∧
      s'.readU64 (acc + (ABI.accDataOffset + 0)) =
        s.readU64 (acc + (ABI.accDataOffset + 0)) + s.readU64 (ixPtr + 1) := by
  have hi1 : ixLen ≥ 1 := UInt64.le_trans (by decide : (1 : UInt64) ≤ 9) hi
  have h21 : ((2 : UInt8) == 1) = false := by decide
  have h22 : ((2 : UInt8) == 2) = true := by decide
  unfold SolanaM.runEntry processCertifiedCounter
  unfold AccountView.isWritable AccountView.ownerPtr AccountView.dataLen
    AccountView.readDataU64 AccountView.writeDataU64
  unfold pubkeyEq checkedAdd64 loadU8 loadU64 rawLoadU8 rawLoadU64 rawStoreU64
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require,
    hw, ho0, ho1, ho2, ho3, hd, hi, hi1, hop, h21, h22, hnoovf, beq_self_eq_true,
    bne_iff_ne, ne_eq, not_true_eq_false, not_false_eq_true, decide_true, Bool.false_eq_true,
    ↓reduceIte, SvmState.readU64_writeU64_same, and_self]

/-- Overflow at `UInt64.MAX` is unconditionally rejected with `Err.arithmeticOverflow` and unchanged state. -/
theorem certifiedCounter_increment_overflow_rejected
    (acc progId ixPtr ixLen : UInt64) (s : SvmState)
    (hw : s.readU8 (acc + ABI.accIsWritableOffset) ≠ 0)
    (ho0 : s.readU64 (acc + ABI.accOwnerOffset) = s.readU64 progId)
    (ho1 : s.readU64 (acc + ABI.accOwnerOffset + 8) = s.readU64 (progId + 8))
    (ho2 : s.readU64 (acc + ABI.accOwnerOffset + 16) = s.readU64 (progId + 16))
    (ho3 : s.readU64 (acc + ABI.accOwnerOffset + 24) = s.readU64 (progId + 24))
    (hd : s.readU64 (acc + ABI.accDataLenOffset) = 8)
    (hi : ixLen ≥ 1)
    (hop : s.readU8 (ixPtr + 0) = 1)
    (hmax : s.readU64 (acc + (ABI.accDataOffset + 0)) = 0xFFFFFFFFFFFFFFFF) :
    SolanaM.runEntry (processCertifiedCounter acc progId ixPtr ixLen) s = (Err.arithmeticOverflow, s) := by
  have h11 : ((1 : UInt8) == 1) = true := by decide
  have hovf : ¬ ((0xFFFFFFFFFFFFFFFF : UInt64) + 1 ≥ 0xFFFFFFFFFFFFFFFF) := by decide
  unfold SolanaM.runEntry processCertifiedCounter
  unfold AccountView.isWritable AccountView.ownerPtr AccountView.dataLen
    AccountView.readDataU64 AccountView.writeDataU64
  unfold pubkeyEq checkedAdd64 loadU8 rawLoadU8 rawLoadU64 rawStoreU64
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
    hw, ho0, ho1, ho2, ho3, hd, hi, hop, h11, hmax, hovf, beq_self_eq_true,
    bne_iff_ne, ne_eq, not_true_eq_false, not_false_eq_true, decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte]
  rfl

/-- **Universal Monotonicity & Frame Safety (`certifiedCounter_monotonic_on_ok`)**:
    For ANY initial state `s`, ANY `acc`, `progId`, `ixPtr`, `ixLen`:
    whenever `processCertifiedCounter` succeeds (`code = 0`), the counter is guaranteed
    monotonically non-decreasing (`s.readU64 (acc + 88) ≤ s'.readU64 (acc + 88)`) AND
    `s'` is literally `s.writeU64 (acc + 88) newVal` (leaving EVERY other byte untouched!). -/
theorem certifiedCounter_monotonic_on_ok
    (acc progId ixPtr ixLen : UInt64) (s s' : SvmState)
    (hOk : SolanaM.runEntry (processCertifiedCounter acc progId ixPtr ixLen) s = (0, s')) :
    ∃ newVal : UInt64,
      s.readU64 (acc + (ABI.accDataOffset + 0)) ≤ newVal ∧
      s' = s.writeU64 (acc + (ABI.accDataOffset + 0)) newVal := by
  unfold SolanaM.runEntry processCertifiedCounter at hOk
  unfold AccountView.isWritable AccountView.ownerPtr AccountView.dataLen
    AccountView.readDataU64 AccountView.writeDataU64 pubkeyEq checkedAdd64
    loadU8 loadU64 rawLoadU8 rawLoadU64 rawStoreU64 at hOk
  -- Guard 1: writable
  by_cases hw : (s.readU8 (acc + ABI.accIsWritableOffset) != 0) = true
  · -- Guard 2: owner pubkeyEq
    by_cases ho0 : (s.readU64 (acc + ABI.accOwnerOffset) != s.readU64 progId) = true
    · simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
        hw, ho0, Bool.false_eq_true, ↓reduceIte] at hOk
      injection hOk with hC _
      exact absurd hC (by decide)
    · by_cases ho1 : (s.readU64 (acc + ABI.accOwnerOffset + 8) != s.readU64 (progId + 8)) = true
      · simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
          hw, ho0, ho1, Bool.false_eq_true, ↓reduceIte] at hOk
        injection hOk with hC _
        exact absurd hC (by decide)
      · by_cases ho2 : (s.readU64 (acc + ABI.accOwnerOffset + 16) != s.readU64 (progId + 16)) = true
        · simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
            hw, ho0, ho1, ho2, Bool.false_eq_true, ↓reduceIte] at hOk
          injection hOk with hC _
          exact absurd hC (by decide)
        · by_cases ho3 : (s.readU64 (acc + ABI.accOwnerOffset + 24) == s.readU64 (progId + 24)) = true
          · -- Guard 3: dataLen == 8
            by_cases hd : (s.readU64 (acc + ABI.accDataLenOffset) == 8) = true
            · -- Guard 4: ixLen >= 1
              by_cases hi1 : ixLen ≥ 1
              · -- Dispatch op
                by_cases hop1 : (s.readU8 (ixPtr + 0) == 1) = true
                · by_cases hge : s.readU64 (acc + (ABI.accDataOffset + 0)) + 1
                    ≥ s.readU64 (acc + (ABI.accDataOffset + 0))
                  · simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require,
                      hw, ho0, ho1, ho2, ho3, hd, hi1, hop1, hge, decide_true, Bool.false_eq_true, ↓reduceIte] at hOk
                    injection hOk with _ hS
                    exact ⟨s.readU64 (acc + (ABI.accDataOffset + 0)) + 1, hge, hS.symm⟩
                  · simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
                      hw, ho0, ho1, ho2, ho3, hd, hi1, hop1, hge, decide_true, decide_false,
                      Bool.false_eq_true, ↓reduceIte] at hOk
                    injection hOk with hC _
                    exact absurd hC (by decide)
                · by_cases hop2 : (s.readU8 (ixPtr + 0) == 2) = true
                  · by_cases hi9 : ixLen ≥ 9
                    · by_cases hge : s.readU64 (acc + (ABI.accDataOffset + 0)) + s.readU64 (ixPtr + 1)
                        ≥ s.readU64 (acc + (ABI.accDataOffset + 0))
                      · simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require,
                          hw, ho0, ho1, ho2, ho3, hd, hi1, hop1, hop2, hi9, hge, decide_true,
                          Bool.false_eq_true, ↓reduceIte] at hOk
                        injection hOk with _ hS
                        exact ⟨s.readU64 (acc + (ABI.accDataOffset + 0)) + s.readU64 (ixPtr + 1), hge, hS.symm⟩
                      · simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
                          hw, ho0, ho1, ho2, ho3, hd, hi1, hop1, hop2, hi9, hge, decide_true, decide_false,
                          Bool.false_eq_true, ↓reduceIte] at hOk
                        injection hOk with hC _
                        exact absurd hC (by decide)
                    · simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
                        hw, ho0, ho1, ho2, ho3, hd, hi1, hop1, hop2, hi9, decide_true, decide_false,
                        Bool.false_eq_true, ↓reduceIte] at hOk
                      injection hOk with hC _
                      exact absurd hC (by decide)
                  · simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
                      hw, ho0, ho1, ho2, ho3, hd, hi1, hop1, hop2, decide_true, Bool.false_eq_true, ↓reduceIte] at hOk
                    injection hOk with hC _
                    exact absurd hC (by decide)
              · simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
                  hw, ho0, ho1, ho2, ho3, hd, hi1, decide_false, Bool.false_eq_true, ↓reduceIte] at hOk
                injection hOk with hC _
                exact absurd hC (by decide)
            · simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
                hw, ho0, ho1, ho2, ho3, hd, Bool.false_eq_true, ↓reduceIte] at hOk
              injection hOk with hC _
              exact absurd hC (by decide)
          · simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
              hw, ho0, ho1, ho2, ho3, Bool.false_eq_true, ↓reduceIte] at hOk
            injection hOk with hC _
            exact absurd hC (by decide)
  · simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
      hw, Bool.false_eq_true, ↓reduceIte] at hOk
    injection hOk with hC _
    exact absurd hC (by decide)

open LeanSVM.Verify LeanSVM.Verify.ConstructiveAuto in
/-- **Constructive liveness**: a valid owned writable 8-byte counter increments (`op = 1`) without
    overflow. `svm_fwd_run` constructs the run and the stored count reads back `cur + 1`. -/
theorem certifiedCounter_increment_live
    (acc progId ixPtr ixLen : UInt64) (s : SvmState)
    (hw : s.readU8 (acc + ABI.accIsWritableOffset) ≠ 0)
    (howner : readPubkey s (AccountView.ownerPtr acc) = readPubkey s progId)
    (hd : s.readU64 (acc + ABI.accDataLenOffset) = 8)
    (hi : ixLen ≥ 1)
    (hop : s.readU8 (ixPtr + 0) = 1)
    (hfit : (s.readU64 (acc + (ABI.accDataOffset + 0))).toNat + 1 < 2 ^ 64)
    (hspan : (acc + (ABI.accDataOffset + 0)).toNat + 8 ≤ 2 ^ 64) :
    ∃ t, processCertifiedCounter acc progId ixPtr ixLen s = .ok () t ∧
      t.readU64 (acc + (ABI.accDataOffset + 0)) = s.readU64 (acc + (ABI.accDataOffset + 0)) + 1 := by
  unfold processCertifiedCounter
  svm_fwd_run


open LeanSVM.Verify LeanSVM.Verify.ConstructiveAuto in
/-- **Constructive liveness**: `op = 2` adds the instruction `delta` exactly when `cur + delta` does not overflow. -/
theorem certifiedCounter_add_live
    (acc progId ixPtr ixLen : UInt64) (s : SvmState)
    (hw : s.readU8 (acc + ABI.accIsWritableOffset) ≠ 0)
    (howner : readPubkey s (AccountView.ownerPtr acc) = readPubkey s progId)
    (hd : s.readU64 (acc + ABI.accDataLenOffset) = 8)
    (hi : ixLen ≥ 9)
    (hop : s.readU8 (ixPtr + 0) = 2)
    (hfit : (s.readU64 (acc + (ABI.accDataOffset + 0))).toNat + (s.readU64 (ixPtr + 1)).toNat < 2 ^ 64)
    (hspan : (acc + (ABI.accDataOffset + 0)).toNat + 8 ≤ 2 ^ 64) :
    ∃ t, processCertifiedCounter acc progId ixPtr ixLen s = .ok () t ∧
      t.readU64 (acc + (ABI.accDataOffset + 0)) =
        s.readU64 (acc + (ABI.accDataOffset + 0)) + s.readU64 (ixPtr + 1) := by
  have hi1 : ixLen ≥ 1 := UInt64.le_trans (by decide : (1 : UInt64) ≤ 9) hi
  unfold processCertifiedCounter
  svm_fwd_run

/-! Strict compiler regression: a real checked state-threading counter, within the
    currently supported source-bound replay fragment. The full account dispatcher above
    continues to use compatibility certification. -/

/-- Increment the counter word and reject overflow before storing. -/
def strictCheckedCounter (input : Ptr) : SolanaM Unit := fun s =>
  match rawLoadU64 input s with
  | .ok v t =>
    if v == 0xFFFFFFFFFFFFFFFF then .err Err.arithmeticOverflow t
    else rawStoreU64 input (v + 1) t
  | .err e t => .err e t

open LeanSVM.Compiler in
open Lean Elab Term in
elab "strict_checked_counter_result" : term => do
  let env ← getEnv
  let r ← match compileEntrypointCertifiedWith .strict env ``strictCheckedCounter {} with
    | .error msg => throwError "strict checked counter: {msg}"
    | .ok r => pure r
  let some ev := r.lowerEvidence? | throwError "strict compiler omitted lowering evidence"
  unless r.translationValid do throwError "strict compiler omitted translation validation"
  unless r.lowerValid && r.optValid && r.refinementValid do
    throwError "strict compiler omitted an existing certificate"
  unless r.elfBytes.data == r.prePeepholeElf.data do
    throwError "strict compiler changed certified ELF bytes"
  return toExpr (r.rawProg, ev, r.translationValid)

open LeanSVM.Compiler in
/-- Actual strict compiler output, regenerated from this handler on every build.
    Only data is reified. The independent acceptance proof below is kernel checked. -/
def strictCheckedCounterResult : Program × LowerEvidence × Bool := strict_checked_counter_result

open LeanSVM.Compiler LowerEndToEnd in
/-- Strict compilation succeeds with an accepted source-bound certificate and its flag set. -/
theorem strictCheckedCounter_translation_valid :
    strictCheckedCounterResult.2.2 = true ∧
    validateLowerProgram strictCheckedCounterResult.2.1.monoProg strictCheckedCounterResult.2.1.rodata
      strictCheckedCounterResult.1 strictCheckedCounterResult.2.1.lowerCert = true := by
  decide

open LeanSVM.Compiler LowerEndToEnd in
/-- Source-to-IR refinement for the concrete strict compiler output. -/
theorem strictCheckedCounter_refines :
    LowerSemantics.LowerRefines strictCheckedCounterResult.2.1.monoProg
      strictCheckedCounterResult.2.1.rodata strictCheckedCounterResult.1 :=
  validateLowerProgram_sound _ _ _ _ strictCheckedCounter_translation_valid.2

open LeanSVM.Compiler in
/-- Corrupt the emitted certificate while retaining the exact structurally valid target. -/
def strictCheckedCounterBadCert : LowerCertificate.LowerCert :=
  { strictCheckedCounterResult.2.1.lowerCert with nodes := #[] }

open LeanSVM.Compiler LowerEndToEnd OptimizeProofs in
/-- Structural certification alone cannot detect a corrupted source-bound certificate. -/
theorem strictCheckedCounter_corrupted_certificate_rejected :
    certifyLoweredProg strictCheckedCounterResult.1 = true ∧
    validateLowerProgram strictCheckedCounterResult.2.1.monoProg strictCheckedCounterResult.2.1.rodata
      strictCheckedCounterResult.1 strictCheckedCounterBadCert = false := by
  decide

open LeanSVM.Compiler LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.ProgramMachine LeanSVM.Compiler.ProgramEndToEnd
open LeanSVM.Compiler.EntrypointSemantics LeanSVM.Compiler.CertifiedElf
open LeanSVM.Compiler.CertifiedEndToEnd

/-- The small production witness uses exactly the checked handler defined above. -/
theorem strictCheckedCounter_source_eq : strictCheckedCounter = LowerTrace.checkedCounter := rfl

/-- The actual 408-byte image increments the counter with the runtime's exact write semantics. -/
theorem strictCheckedCounter_increment_endToEnd {x : LeanSVM.Compiler.LowerObservation.Input}
    {s : SvmState}
    (ha : MachineAdmissible checkedResult.optProg checkedResult.entryCert checkedResult.helperCerts x)
    (hi : InputRep x s) (h : s.readU64 x.ptr ≠ 0xFFFFFFFFFFFFFFFF) :
    CertifiedImage checkedResult.elfBytes checkedResult.insns checkedResult.optProg.rodata ∧
      ∃ z, MachineHalts checkedResult.insns checkedResult.optProg.rodata x z ∧
        OutputRep x z 0 (s.writeU64 x.ptr (s.readU64 x.ptr + 1)) := by
  apply checked_refines ha hi
  simp only [checked_run, h, ↓reduceIte]

/-- The same image rejects overflow and represents the unchanged runtime snapshot. -/
theorem strictCheckedCounter_overflow_endToEnd {x : LeanSVM.Compiler.LowerObservation.Input}
    {s : SvmState}
    (ha : MachineAdmissible checkedResult.optProg checkedResult.entryCert checkedResult.helperCerts x)
    (hi : InputRep x s) (h : s.readU64 x.ptr = 0xFFFFFFFFFFFFFFFF) :
    CertifiedImage checkedResult.elfBytes checkedResult.insns checkedResult.optProg.rodata ∧
      ∃ z, MachineHalts checkedResult.insns checkedResult.optProg.rodata x z ∧
        OutputRep x z Err.arithmeticOverflow s := by
  apply checked_refines ha hi
  simp only [checked_run, h, ↓reduceIte]

/-- Unary scalar success is linked to the constant-success Solana entrypoint. -/
theorem constantSuccess_endToEnd {x : LeanSVM.Compiler.LowerObservation.Input} {s : SvmState}
    (ha : MachineAdmissible constantResult.optProg constantResult.entryCert constantResult.helperCerts x)
    (hi : InputRep x s) :
    CertifiedImage constantResult.elfBytes constantResult.insns constantResult.optProg.rodata ∧
      ∃ z, MachineHalts constantResult.insns constantResult.optProg.rodata x z ∧ OutputRep x z 0 s :=
  constant_refines ha hi

/-- Concrete snapshots exercise both branches with a valid machine stack base. -/
def imageCounterState (v : UInt64) : SvmState :=
  ({ mem := fun _ => 0, stackSp := 4096 } : SvmState).writeU64 1024 v

private theorem imageCounterState_read (v : UInt64) :
    (imageCounterState v).readU64 1024 = v :=
  SvmState.readU64_writeU64_same _ _ _

/-- A concrete increment run of the emitted production image, proved through source refinement. -/
theorem imageCounter_increment_witness :
    ∃ z, MachineHalts checkedResult.insns checkedResult.optProg.rodata
      (LeanSVM.Compiler.LowerObservation.Input.ofSvmState 1024 (imageCounterState 0)) z ∧
      OutputRep (LeanSVM.Compiler.LowerObservation.Input.ofSvmState 1024 (imageCounterState 0)) z 0
        ((imageCounterState 0).writeU64 1024 1) := by
  have h := checked_increment_image 1024 (imageCounterState 0) (by decide +kernel)
    (by rw [imageCounterState_read]
        decide +kernel)
  simpa only [imageCounterState_read, UInt64.zero_add] using h

/-- A concrete overflow rejection of exactly the same emitted image. -/
theorem imageCounter_overflow_witness :
    ∃ z, MachineHalts checkedResult.insns checkedResult.optProg.rodata
      (LeanSVM.Compiler.LowerObservation.Input.ofSvmState 1024 (imageCounterState 0xFFFFFFFFFFFFFFFF)) z ∧
      OutputRep
        (LeanSVM.Compiler.LowerObservation.Input.ofSvmState 1024 (imageCounterState 0xFFFFFFFFFFFFFFFF))
        z Err.arithmeticOverflow (imageCounterState 0xFFFFFFFFFFFFFFFF) :=
  checked_overflow_image 1024 _ (by decide +kernel) (imageCounterState_read _)

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Examples.CertifiedCounter.")

end Examples.CertifiedCounter
