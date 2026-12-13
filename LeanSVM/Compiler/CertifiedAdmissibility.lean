import LeanSVM.Compiler.CertifiedEndToEnd
import LeanSVM.Compiler.LowerStackAlloc
import LeanSVM.Compiler.LowerSyscallFraming
import LeanSVM.Compiler.CertificateSHA256

/-!
Steps 85–88. Source extraction is connected by an operational simulation obligation,
never by trusting an extractor flag. Runtime obligations concern only IR reachability,
frame geometry, memory accesses and host contracts. They contain no machine runs.

The ELF bridge binds complete bytes, their pure SHA-256 digest, and assembled text.
The remaining execution TCB is the Agave sBPF loader and hardware/interpreter execution
matching `ProgramMachine` instruction semantics, including syscall semantics and initial
memory placement. This module does not prove Agave's implementation. A digest is an
identifier, not an injectivity assumption: loaded bytes must equal the certified bytes.
Lean's kernel and the standard axioms are the proof TCB. Source simulation and runtime
contracts remain explicit proof obligations for each program. Internal stack cursors are
compared exactly here, so static allocation clients must justify that stronger policy.
-/

namespace LeanSVM.Compiler.CertifiedAdmissibility

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open LowerObservation LowerSource LowerSemantics EntrypointSemantics
open ProgramRefinement ProgramMachine ProgramEndToEnd ProgramBlockRefinement
open ProgramCallRefinement LowerProofs CompileProofs Proofs CertifiedEmission
open LowerScratchObs CertifiedElf

/-- Runtime output observations with only the internal allocation cursor normalized. -/
def CursorOutputRep (x : Input) (machine : Output) (code : UInt64) (post : SvmState) : Prop :=
  CursorObsEq x ⟨code, post.mem, post.toMeta⟩ machine

/-- Checked cursor-aware lowering reaches the machine with the actual runtime return code,
all non-cursor host effects, and every byte outside the declared private region preserved. -/
theorem validated_stackAlloc_runtime_observations
    {t : LowerEvidence} {f : Entrypoint} {raw opt : Program} {oc : OptimizeProofs.OptProgramCert}
    {ec : FuncCert} {hs : List FuncCert} {x : Input} {s post : SvmState} {code : UInt64}
    {spillPriv : Input → Ptr → Prop}
    (hsource : SourceCorrespondence f t.monoProg t.rodata)
    (hlower : CertifiedEndToEnd.LowerEvidence.CursorRefinementConditions t raw x)
    (hopt : OptimizeProofs.validateOptProgram raw opt oc = true)
    (hmac : validateMachineProgram opt ec hs = true)
    (hadm : MachineAdmissible opt ec hs { x with privateRegion := spillPriv x })
    (hspill : ∀ a, spillPriv x a → x.privateRegion a)
    (hi : InputRep x s) (hr : SolanaM.runEntry (f x.ptr) s = (code, post)) :
    ∃ machine, MachineHalts (certifiedInsns opt ec hs) opt.rodata x machine ∧
      CursorOutputRep x machine code post := by
  obtain ⟨source, hs, hrep⟩ := hsource x s hi code post hr
  obtain ⟨machine, hm, ho⟩ := CertifiedEndToEnd.validated_stackAlloc_refines_machine
    hlower hopt hmac hadm hs
  have hsourceObs : ObsEq x ⟨code, post.mem, post.toMeta⟩ source :=
    ⟨hrep.1.symm, hrep.2.1.symm, MemAgreeOutside.symm hrep.2.2⟩
  refine ⟨machine, hm, hsourceObs.cursor.trans ?_⟩
  refine ⟨ho.1, ho.2.1, ?_⟩
  intro a ha
  exact ho.2.2 a (fun h => h.elim (fun hf => hf) (fun hp => ha (hspill a hp)))

/-- A deterministic pair-return model can be reused across source wrappers and dispatchers.
The Mono premise is about actual execution, with exact memory and host observations.
In particular its return code is already normalized by `runEntry`.
-/
theorem sourceCorrespondence_of_runEntry
    {f : Entrypoint} {m : MonoProgram} {ro : MonoRodata}
    (model : Ptr → SvmState → UInt64 × SvmState)
    (hlean : ∀ ptr s, SolanaM.runEntry (f ptr) s = model ptr s)
    (hmono : ∀ x, let result := model x.ptr (SvmState.ofMemMeta x.initMem x.hostState)
      MonoHalts m ro x ⟨result.1, result.2.mem, result.2.toMeta⟩) :
    SourceCorrespondence f m ro := by
  intro x s hi rc post hr
  have he : SvmState.ofMemMeta x.initMem x.hostState = s := by
    rw [hi.1, hi.2.2, SvmState.ofMemMeta_toMeta]
  have hm := hmono x
  rw [he, ← hlean, hr] at hm
  exact ⟨_, hm, OutputRep.of_exact rfl rfl rfl⟩

/-- Observational version: a source simulation may hide its declared private bytes.
It suffices to simulate the canonical runtime snapshot, rather than every representation
and every equation naming a returned pair. The simulator itself remains a proof premise.
-/
theorem sourceCorrespondence_of_runEntry_refines
    {f : Entrypoint} {m : MonoProgram} {ro : MonoRodata}
    (model : Ptr → SvmState → UInt64 × SvmState)
    (hlean : ∀ ptr s, SolanaM.runEntry (f ptr) s = model ptr s)
    (hmono : ∀ x, let result := model x.ptr (SvmState.ofMemMeta x.initMem x.hostState)
      ∃ y, MonoHalts m ro x y ∧ ObsEq x ⟨result.1, result.2.mem, result.2.toMeta⟩ y) :
    SourceCorrespondence f m ro := by
  intro x s hi rc post hr
  have he : SvmState.ofMemMeta x.initMem x.hostState = s := by
    rw [hi.1, hi.2.2, SvmState.ofMemMeta_toMeta]
  obtain ⟨y, hy, ho⟩ := hmono x
  rw [he, ← hlean, hr] at ho
  exact ⟨y, hy, (OutputRep.of_exact rfl rfl rfl).transport ho⟩

/-- Compose independently modeled handler results through an opcode guard.
Applying this theorem repeatedly handles nested opcode dispatchers.
-/
theorem runEntry_dispatch (test : Ptr → Bool) (f g : Entrypoint)
    (left right : Ptr → SvmState → UInt64 × SvmState)
    (hl : ∀ p s, SolanaM.runEntry (f p) s = left p s)
    (hr : ∀ p s, SolanaM.runEntry (g p) s = right p s) (p : Ptr) (s : SvmState) :
    SolanaM.runEntry (if test p then f p else g p) s = if test p then left p s else right p s := by
  cases h : test p
  · simpa only [h, Bool.false_eq_true, ↓reduceIte] using hr p s
  · simpa only [h, ↓reduceIte] using hl p s

/-- Replace a wrapper by an extensionally equal `runEntry`, including nested opcode tests. -/
theorem sourceCorrespondence_congr {f g : Entrypoint} {m : MonoProgram} {ro : MonoRodata}
    (h : ∀ ptr s, SolanaM.runEntry (f ptr) s = SolanaM.runEntry (g ptr) s)
    (hg : SourceCorrespondence g m ro) : SourceCorrespondence f m ro := by
  intro x s hi rc post hr
  exact hg x s hi rc post ((h x.ptr s).symm.trans hr)

/-- A location in the IR evaluator. Statement suffixes retain their originating frame. -/
inductive Location where
  | block (bid : BlockId)
  | stmts (ss : List Stmt)

/-- Operational reachability, independent of fuel and all machine safety conclusions.
Call returns and block jumps use precisely the production IR evaluators.
-/
inductive Reach (p : Program) (ec : FuncCert) (hs : List FuncCert) (x : Input) :
    Func → FuncCert → Nat → List (UInt64 × Nat × Nat) → Location → IRState → Host → Prop where
  | entry : Reach p ec hs x p.entry ec 0 [] (.block 0)
      (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata) x.hostState
  | body {f fc d saved bid ir env b} :
      Reach p ec hs x f fc d saved (.block bid) ir env →
      findBlock? f.blocks.toList bid = some b →
      Reach p ec hs x f fc d saved (.stmts b.stmts.toList) ir env
  | plain {f fc d saved s ss ir env ir'} :
      Reach p ec hs x f fc d saved (.stmts (s :: ss)) ir env →
      evalIRStmt s ir = some ir' → Reach p ec hs x f fc d saved (.stmts ss) ir' env
  | syscall {f fc d saved dst sym args ss ir env rv mem' env'} :
      Reach p ec hs x f fc d saved (.stmts (.syscall dst sym args :: ss)) ir env →
      solanaSyscallSem.call sym (evalCallArgs ir args) ir.mem env = some (rv, mem', env') →
      Reach p ec hs x f fc d saved (.stmts ss) (retState ir dst rv mem') env'
  | callee {f fc d saved dst name args ss ir env hf hc} :
      Reach p ec hs x f fc d saved (.stmts (.call dst name args :: ss)) ir env →
      findHelper? p.helpers.toList name = some hf → args.size = hf.params.size →
      hc ∈ hs → hc.func.name = hf.name →
      Reach p ec hs x hf hc (d + 1) ((ir.stackPtr, fcBase fc, fcTotal fc) :: saved) (.block 0)
        (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
          ir.rodataBase ir.rodataBytes) env
  | resume {f fc d saved dst name args ss ir env hf fuel rv mem' env'} :
      Reach p ec hs x f fc d saved (.stmts (.call dst name args :: ss)) ir env →
      findHelper? p.helpers.toList name = some hf → args.size = hf.params.size →
      evalIRProgBlocks p solanaSyscallSem hf fuel 0
        (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
          ir.rodataBase ir.rodataBytes) env = .halted rv mem' env' →
      Reach p ec hs x f fc d saved (.stmts ss) (retState ir dst rv mem') env'
  | jump {f fc d saved bid ir env b fuel ir' env' tgt args tb} :
      Reach p ec hs x f fc d saved (.block bid) ir env →
      findBlock? f.blocks.toList bid = some b →
      evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem fuel b.stmts.toList ir env = some (ir', env') →
      evalIRTerm b.term ir' = .jump tgt args →
      findBlock? f.blocks.toList tgt = some tb → args.size = tb.params.size →
      Reach p ec hs x f fc d saved (.block tgt) (bindBlockParams tb.params args ir') env'

/-- Auditable runtime conditions. Stack room includes the entry's complete backend frame.
Each reached invocation separately checks depth, nonwrapping addresses and saved spills.
Host contracts are `SpillFrame`, including exact host agreement, as required by the
clock, CPI, PDA and hashing framing lemmas. No universal host-read assumption is inferred
from buffer geometry alone. Account addresses are never private.
-/
structure RuntimeAdmissibility (p : Program) (ec : FuncCert) (hs : List FuncCert) (x : Input) : Prop where
  aligned : x.initStackSp.toNat % 8 = 0
  stack_lo : STACK_MEM_LO.toNat + fcTotal ec ≤ x.initStackSp.toNat
  stack_hi : x.initStackSp.toNat ≤ STACK_MEM_HI.toNat
  stack_min : 4096 ≤ x.initStackSp.toNat
  account_lo : ACC_MEM_LO.toNat ≤ x.ptr.toNat
  account_visible : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → ¬ x.privateRegion a
  rodata : RodataMirror x.initMem x.rodataBase p.rodata
  frame : ∀ f fc d saved loc ir env, Reach p ec hs x f fc d saved loc ir env →
    ir.stackPtr = x.initStackSp + 4096 * UInt64.ofNat d ∧
    d < maxCallDepth ∧ x.initStackSp.toNat + 4096 * d < 2 ^ 64 ∧
    STACK_MEM_LO.toNat + fcTotal fc ≤ ir.stackPtr.toNat ∧
    ir.stackPtr.toNat ≤ STACK_MEM_HI.toNat ∧
    (∀ a, inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) a → x.privateRegion a) ∧
    (∀ fr ∈ saved, ∀ a, inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) a →
      ¬ inFrameSpill fr.1 fr.2.1 fr.2.2 a)
  access : ∀ f fc d saved s ss ir env,
    Reach p ec hs x f fc d saved (.stmts (s :: ss)) ir env →
    stmtMemDisjointFromSpills x.privateRegion ir s
  host : ∀ f fc d saved dst sym args ss ir env,
    Reach p ec hs x f fc d saved (.stmts (.syscall dst sym args :: ss)) ir env →
    ∀ mem rv mem' env', MemAgreeOutside x.privateRegion ir.mem mem →
      SpillFrame x.privateRegion x.privateRegion
        (fun m => solanaSyscallSem.call sym (evalCallArgs ir args) m env) ir.mem mem rv mem' env'

/-- Derive the recursive machine premises by induction on fuel and statement suffixes. -/
theorem machineAdmissible_of_runtime {p ec hs x} (h : RuntimeAdmissibility p ec hs x) :
    MachineAdmissible p ec hs x := by
  refine ⟨h.rodata, ?_⟩
  have blocks : ∀ fuel f fc d saved bid ir env,
      Reach p ec hs x f fc d saved (.block bid) ir env →
      BlocksAdmissible p hs x fuel f fc d saved bid ir env := by
    intro fuel
    induction fuel with
    | zero => intros
              trivial
    | succ fuel ih =>
      intro f fc d saved bid ir env hr
      have hf := h.frame f fc d saved (.block bid) ir env hr
      refine ⟨⟨hf.1, hf.2.1, h.stack_min, hf.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2⟩, ?_⟩
      intro b hb
      constructor
      · have statements : ∀ ss st md,
            Reach p ec hs x f fc d saved (.stmts ss) st md →
            StatementsAdmissible p hs x fuel
              (fun g gc st' md' => BlocksAdmissible p hs x fuel g gc (d + 1)
                ((ir.stackPtr, fcBase fc, fcTotal fc) :: saved) 0 st' md') ss st md := by
          intro ss
          induction ss with
          | nil => intros
                   trivial
          | cons s ss rest =>
            intro st md hsuf
            cases s with
            | syscall dst sym args =>
              refine ⟨h.host f fc d saved dst sym args ss st md hsuf, ?_⟩
              intro rv mem' md' he
              exact rest _ _ (.syscall hsuf he)
            | call dst name args =>
              intro g hg hargs
              constructor
              · intro gc hgc hname
                have hc := Reach.callee hsuf hg hargs hgc hname
                have heq : st.stackPtr = ir.stackPtr := by
                  exact (h.frame f fc d saved (.stmts (.call dst name args :: ss)) st md hsuf).1.trans
                    hf.1.symm
                have hi := ih _ _ _ _ _ _ _ hc
                simpa only [heq] using hi
              · intro rv mem' md' he
                exact rest _ _ (.resume hsuf hg hargs he)
            | _ =>
              exact ⟨h.access _ _ _ _ _ _ _ _ hsuf, fun st' he => rest _ _ (.plain hsuf he)⟩
        exact statements _ _ _ (.body hr hb)
      · intro ir' env' he tgt args hj tb ht ha
        exact ih _ _ _ _ _ _ _ (.jump hr hb he hj ht ha)
  intro fuel
  exact blocks fuel _ _ _ _ _ _ _ .entry

/-- Validated lowering, optimization and the derived runtime premises give exact
user observations. Source privacy is instantiated with the empty set, independently
of the backend spill policy, so source account bytes cannot be hidden by correspondence.
-/
theorem validated_fault_free_outcome
    {f : Entrypoint} {m : MonoProgram} {ro : MonoRodata} {raw opt : Program}
    {lc : LowerCertificate.LowerCert} {oc : OptimizeProofs.OptProgramCert} {ec : FuncCert} {hs : List FuncCert}
    {x : Input} {s post : SvmState} {rc : UInt64}
    (hsource : SourceCorrespondence f m ro)
    (hlower : LowerEndToEnd.validateLowerProgram m ro raw lc = true)
    (hopt : OptimizeProofs.validateOptProgram raw opt oc = true)
    (hmac : validateMachineProgram opt ec hs = true)
    (hruntime : RuntimeAdmissibility opt ec hs x)
    (hi : InputRep x s) (hr : SolanaM.runEntry (f x.ptr) s = (rc, post)) :
    ∃ z, MachineHalts (certifiedInsns opt ec hs) opt.rodata x z ∧
      z.retCode = rc ∧ z.finalHost = post.toMeta ∧
      (∀ a, ACC_MEM_LO.toNat ≤ a.toNat → z.finalMem a = post.mem a) ∧
      (∀ other, MachineHalts (certifiedInsns opt ec hs) opt.rodata x other → other = z) := by
  let clean : Input := { x with privateRegion := fun _ => False }
  obtain ⟨y, hy, hrep⟩ := hsource clean s hi rc post hr
  have hsep : Separated EmptyPrivate (fun q => q.privateRegion) accountInput x := by
    refine ⟨?_, ?_, hruntime.account_visible⟩
    · intro a ha
      exact False.elim ha
    · intro a _ ha
      exact False.elim ha
  obtain ⟨z, hz, hobs, _, hvis⟩ := compose_validated_lower_and_machine_obs (fun _ hv => hsep.visible_outside hv)
    (lowerRefines_weaken (LowerEndToEnd.validateLowerProgram_sound m ro raw lc hlower) EmptyPrivate x)
    hopt hmac (machineAdmissible_of_runtime hruntime) hy
  refine ⟨z, hz, hobs.1.symm.trans hrep.1, hobs.2.1.symm.trans hrep.2.1, ?_, ?_⟩
  · intro a ha
    exact (hvis a ha).symm.trans (hrep.2.2 a (fun h => h))
  · intro other ho
    exact machineHalts_deterministic _ _ _ _ _ ho hz

/-- Halting excludes a trap at every prefix, including prefixes beyond the halt fuel. -/
theorem machineHalts_fault_free {insns ro x y} (h : MachineHalts insns ro x y) (n : Nat) :
    (machineRun insns ro n (initState x)).status ≠ .trapped := by
  obtain ⟨start, final, ⟨rfl, _⟩, ⟨fuel, he⟩, hf⟩ := h
  intro ht
  have hhalt : (machineRun insns ro fuel (initState x)).status = .halted := he ▸ hf.1
  by_cases hn : n ≤ fuel
  · have hs := machineRun_status_stable insns ro (initState x) n (fuel - n)
      (by rw [ht]
          decide)
    rw [Nat.add_sub_of_le hn] at hs
    have hc := congrArg MachineState.status hs
    rw [hhalt, ht] at hc
    cases hc
  · have hs := machineRun_status_stable insns ro (initState x) fuel (n - fuel)
      (by rw [hhalt]
          decide)
    rw [Nat.add_sub_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hn))] at hs
    have hc := congrArg MachineState.status hs
    rw [hhalt, ht] at hc
    cases hc

/-- Digest of the complete exact ELF, using the pure certificate SHA-256 implementation. -/
def sha256Hex (elfBytes : ByteArray) : String :=
  CertificateSHA256.toHex (CertificateSHA256.sha256 elfBytes)

/-- Loaded artifact identity. Equality of bytes, rather than equality of hashes alone,
binds the runtime image to its certificate. Text bytes are supplied by the real assembler.
-/
structure LoadedArtifact where
  elfBytes : ByteArray
  sha256Hex : String
  textBytes : ByteArray

def ArtifactBinding (a : LoadedArtifact) (insns : Array SBPF.Insn) (ro : ByteArray) : Prop :=
  a.sha256Hex = sha256Hex a.elfBytes ∧
  CertifiedImage a.elfBytes insns ro ∧
  ∃ asm, SBPF.assemble insns (if ro.size > 0 then 8 else 0) ro.size = .ok asm ∧
    a.textBytes = asm.bytes ∧ verifyCertifiedElfBytes a.elfBytes a.textBytes ro = .ok ()

/-- Both the ELF segment and named `.text` readback are checked against assembled bytes. -/
theorem artifact_of_certifiedImage {elf insns ro} (h : CertifiedImage elf insns ro) :
    ∃ a : LoadedArtifact, a.elfBytes = elf ∧ ArtifactBinding a insns ro := by
  obtain ⟨asm, ha, hv⟩ := h.text
  exact ⟨⟨elf, sha256Hex elf, asm.bytes⟩, rfl, rfl, h, asm, ha, rfl, hv⟩

/-- Rodata address encoded by the ELF assembler, including the empty-pool case. -/
def elfRodataBase (ro : ByteArray) : UInt64 := if ro.size > 0 then 8 else 0

/-- Binding the loader address repairs the reported rodata/immediate collision:
both actual instruction runs halt and return eight for every nonempty pool.
-/
theorem rodata_immediate_agree (ro : ByteArray) (x : Input)
    (hro : ro.size > 0) (hbase : x.rodataBase = elfRodataBase ro) :
    let a := machineRun #[.lddwRodata .r0 0, .exit] ro 2 (initState x)
    let b := machineRun #[.lddw .r0 8, .exit] ro 2 (initState x)
    a.status = .halted ∧ b.status = .halted ∧ a.regs .r0 = 8 ∧ b.regs .r0 = 8 := by
  have hb : x.rodataBase = 8 := by
    simpa only [elfRodataBase, hro, ↓reduceIte] using hbase
  change Status.halted = .halted ∧ Status.halted = .halted ∧ x.rodataBase + 0 = 8 ∧ (8 : UInt64) = 8
  rw [hb]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Label definitions in instruction order. -/
def labelsOf (insns : Array SBPF.Insn) : List String :=
  insns.toList.filterMap fun
    | .label s => some s
    | _ => none

/-- Unique definitions make first-label and last-label resolution agree. -/
def labelsUnique (insns : Array SBPF.Insn) : Prop := (labelsOf insns).Nodup

/-- The explicit external execution trust boundary. This is a parameter, not an axiom
or a claim that the Agave implementation has been verified in Lean.
-/
def LoaderAgreement (exec : ByteArray → Input → Output → Prop) : Prop :=
  ∀ elf insns ro x z, CertifiedImage elf insns ro → labelsUnique insns →
    x.rodataBase = elfRodataBase ro → MachineHalts insns ro x z → exec elf x z

/-- Transport a checked instruction execution to an exact-byte loaded artifact, under
the documented external loader/execution agreement. Hash equality is never used to
deduce byte equality, so this theorem needs no collision-resistance assumption.
-/
theorem loadedElf_execution {exec : ByteArray → Input → Output → Prop}
    (htcb : LoaderAgreement exec) {a : LoadedArtifact} {elf insns ro x z}
    (hbytes : a.elfBytes = elf) (hb : ArtifactBinding a insns ro)
    (hlabels : labelsUnique insns)
    (hbase : x.rodataBase = elfRodataBase ro) (hm : MachineHalts insns ro x z) :
    exec elf x z ∧ a.sha256Hex = sha256Hex elf ∧
      ∀ n, (machineRun insns ro n (initState x)).status ≠ .trapped := by
  refine ⟨?_, ?_, machineHalts_fault_free hm⟩
  · rw [← hbytes]
    exact htcb _ _ _ _ _ hb.2.1 hlabels hbase hm
  · exact hb.1.trans (congrArg sha256Hex hbytes)

/-- Two explicit byte opcodes: zero succeeds and one fails with seven.
The default branch fails with nine, distinguishing unknown opcodes.
-/
def dispatcher (p : Ptr) : SolanaM Unit := do
  let op ← rawLoadU8 p
  if op == 0 then pure ()
  else if op == 1 then SolanaM.fail 7
  else SolanaM.fail 9

def dispatcherModel (p : Ptr) (s : SvmState) : UInt64 × SvmState :=
  (if s.readU8 p == 0 then 0 else if s.readU8 p == 1 then 7 else 9, s)

def dispatcherMono : MonoProgram :=
  mkProg (.letBind 10 (.app `LeanSVM.rawLoadU8 [.var 0, .erased])
    (.cases 10 [(0, [11, 12],
      .cases 11 [(0, [], LowerEndToEnd.pairBody 0), (1, [], LowerEndToEnd.pairBody 7)]
        (some (LowerEndToEnd.pairBody 9)))] none))

theorem dispatcher_run (p : Ptr) (s : SvmState) :
    SolanaM.runEntry (dispatcher p) s = dispatcherModel p s := by
  by_cases h : s.readU8 p = 0
  · simp [dispatcher, dispatcherModel, SolanaM.runEntry,
      SolanaM.pure, pure, bind, SolanaM.bind, rawLoadU8, h]
  · by_cases h1 : s.readU8 p = 1
    all_goals simp [dispatcher, dispatcherModel, SolanaM.runEntry, SolanaM.fail,
      bind, SolanaM.bind, rawLoadU8, h, h1]

theorem dispatcher_mono_halts (x : Input) :
    MonoHalts dispatcherMono [] x
      ⟨if x.initMem x.ptr == 0 then 0 else if x.initMem x.ptr == 1 then 7 else 9,
        x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.casesTake rfl) ?_
  let e := (((MonoEnv.empty.bind 0 (.scalar x.ptr)).bind 10
    (okVal (.scalar (x.initMem x.ptr).toUInt64))).bind 11
      (.scalar (x.initMem x.ptr).toUInt64)).bind 12 .erased
  by_cases h : x.initMem x.ptr = 0
  · simp only [h, beq_self_eq_true, ↓reduceIte]
    refine .step (.casesTake (e' := e) (b := LowerEndToEnd.pairBody 0) ?_) ?_
    · simp [casesTarget, selectAlt, MonoEnv.bind, loadBytes, h, bindAll, e]
    · refine .step (.letVal rfl) ?_
      refine .step (.letVal rfl) ?_
      exact .step (.retTop rfl) (.refl _)
  · have hn : (x.initMem x.ptr).toNat ≠ 0 := by
      intro he
      exact h (UInt8.toNat_inj.mp he)
    simp only [beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : x.initMem x.ptr = 1
    · simp only [h1, beq_self_eq_true, ↓reduceIte]
      refine .step (.casesTake (e' := e) (b := LowerEndToEnd.pairBody 7) ?_) ?_
      · simp [casesTarget, selectAlt, MonoEnv.bind, loadBytes, h1, bindAll, e]
      · refine .step (.letVal rfl) ?_
        refine .step (.letVal rfl) ?_
        exact .step (.retTop rfl) (.refl _)
    · have hn1 : (x.initMem x.ptr).toNat ≠ 1 := by
        intro he
        exact h1 (UInt8.toNat_inj.mp he)
      simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
      refine .step (.casesTake (e' := e) (b := LowerEndToEnd.pairBody 9) ?_) ?_
      · simp [casesTarget, selectAlt, MonoEnv.bind, loadBytes, UInt8.toNat_toUInt64,
          Ne.symm hn, Ne.symm hn1, e]
      · refine .step (.letVal rfl) ?_
        refine .step (.letVal rfl) ?_
        exact .step (.retTop rfl) (.refl _)

/-- Reusable pair-return bridge instantiated on all three dispatcher branches. -/
theorem dispatcher_correspondence : SourceCorrespondence dispatcher dispatcherMono [] := by
  apply sourceCorrespondence_of_runEntry dispatcherModel dispatcher_run
  intro x
  exact dispatcher_mono_halts x

theorem dispatcher_success (p : Ptr) (s : SvmState) (h : s.readU8 p = 0) :
    SolanaM.runEntry (dispatcher p) s = (0, s) := by
  simp [dispatcher_run, dispatcherModel, h]

theorem dispatcher_error (p : Ptr) (s : SvmState) (h : s.readU8 p = 1) :
    SolanaM.runEntry (dispatcher p) s = (7, s) := by
  simp [dispatcher_run, dispatcherModel, h]

theorem dispatcher_default (p : Ptr) (s : SvmState)
    (h0 : s.readU8 p ≠ 0) (h1 : s.readU8 p ≠ 1) :
    SolanaM.runEntry (dispatcher p) s = (9, s) := by
  simp [dispatcher_run, dispatcherModel, h0, h1]

theorem dispatcher_opcodes (s : SvmState) :
    SolanaM.runEntry (dispatcher ACC_MEM_LO) { s with mem := fun _ => 0 } =
      (0, { s with mem := fun _ => 0 }) ∧
    SolanaM.runEntry (dispatcher ACC_MEM_LO) { s with mem := fun _ => 1 } =
      (7, { s with mem := fun _ => 1 }) ∧
    SolanaM.runEntry (dispatcher ACC_MEM_LO) { s with mem := fun _ => 2 } =
      (9, { s with mem := fun _ => 2 }) :=
  ⟨dispatcher_success _ _ rfl, dispatcher_error _ _ rfl,
    dispatcher_default _ _ (by change (2 : UInt8) ≠ 0
                               decide) (by change (2 : UInt8) ≠ 1
                                           decide)⟩

theorem dispatcher_well_formed : MonoWF dispatcherMono :=
  checkMonoProgram_sound dispatcherMono (by decide)

open Lean Elab Term in
elab "admissibility_dispatcher_source" : term => do
  let env ← getEnv
  match LowerExtract.extractForLower env ``dispatcher with
  | .error msg => throwError "dispatcher extraction: {msg}"
  | .ok (m, _) => return toExpr m

/-- The production extractor's actual dispatcher AST, reified as ordinary Lean data.
No extractor correctness claim is trusted: the following theorem proves its execution.
-/
def extractedDispatcher : MonoProgram := admissibility_dispatcher_source

theorem byte_mask (b : UInt8) : b.toUInt64 &&& 255 = b.toUInt64 := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_and, UInt8.toNat_toUInt64]
  change b.toNat &&& (2 ^ 8 - 1) = b.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt b.toNat_lt]

/-- Symbolic execution of production extraction, including both `SvmStep` constructors.
The separate pair-return witness above covers the `runEntry` wrapper's `Prod.mk` ABI.
-/
theorem extracted_dispatcher_halts (x : Input) :
    MonoHalts extractedDispatcher [] x
      ⟨if x.initMem x.ptr == 0 then 0 else if x.initMem x.ptr == 1 then 7 else 9,
        x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.casesTake rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  change MonoStepStar extractedDispatcher []
    (.running (.cases 6 _ _) _ _ _) _
  simp only [loadBytes, byte_mask]
  by_cases h : x.initMem x.ptr = 0
  · simp only [h, beq_self_eq_true, boolW, ↓reduceIte]
    refine .step (.casesTake rfl) ?_
    refine .step (.letVal rfl) ?_
    refine .step (.letVal rfl) ?_
    exact .step (.retTop rfl) (.refl _)
  · have hn : (x.initMem x.ptr).toUInt64 ≠ 0 := by
      intro he
      have hh := congrArg UInt64.toNat he
      rw [UInt8.toNat_toUInt64] at hh
      exact h (UInt8.toNat_inj.mp hh)
    have hc : ((x.initMem x.ptr).toUInt64 == (0 : UInt8).toUInt64) = false :=
      beq_eq_false_iff_ne.mpr hn
    simp only [beq_eq_false_iff_ne.mpr h, hc, boolW, Bool.false_eq_true, ↓reduceIte]
    refine .step (.casesTake rfl) ?_
    refine .step (.letVal rfl) ?_
    refine .step (.letVal rfl) ?_
    simp only [byte_mask]
    by_cases h1 : x.initMem x.ptr = 1
    · simp only [h1, beq_self_eq_true, boolW, ↓reduceIte]
      refine .step (.casesTake rfl) ?_
      refine .step (.letVal rfl) ?_
      refine .step (.letVal rfl) ?_
      exact .step (.retTop rfl) (.refl _)
    · have hn1 : (x.initMem x.ptr).toUInt64 ≠ (1 : UInt8).toUInt64 := by
        intro he
        have hh := congrArg UInt64.toNat he
        rw [UInt8.toNat_toUInt64, UInt8.toNat_toUInt64] at hh
        exact h1 (UInt8.toNat_inj.mp hh)
      simp only [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr hn1,
        boolW, Bool.false_eq_true, ↓reduceIte]
      refine .step (.casesTake rfl) ?_
      refine .step (.letVal rfl) ?_
      refine .step (.letVal rfl) ?_
      exact .step (.retTop rfl) (.refl _)

theorem extracted_dispatcher_correspondence : SourceCorrespondence dispatcher extractedDispatcher [] := by
  apply sourceCorrespondence_of_runEntry dispatcherModel dispatcher_run
  exact extracted_dispatcher_halts

/-- A nonzero error fixture, using the validated pair ABI rather than success-only code. -/
def errorProgram : Program := LowerEndToEnd.pairTarget 7

def errorCert : FuncCert :=
  { CertifiedEndToEnd.constantResult.entryCert with
    func := errorProgram.entry
    alloc := { CertifiedEndToEnd.constantResult.entryCert.alloc with
      orderedBlocks := errorProgram.entry.blocks
      locs := CertifiedEndToEnd.constantResult.entryCert.alloc.locs.insert 1 (.imm 7) } }

theorem error_machine_checked : validateMachineProgram errorProgram errorCert [] = true := by
  cbv

def errorBlock : Block := errorProgram.entry.blocks[0]!

def FlatLocation : Location → Prop
  | .block bid => bid = 0
  | .stmts ss => ss = [.constImm 1 7] ∨ ss = []

theorem error_reach {x f fc d saved loc ir env}
    (h : Reach errorProgram errorCert [] x f fc d saved loc ir env) :
    f = errorProgram.entry ∧ fc = errorCert ∧ d = 0 ∧ saved = [] ∧
      ir.stackPtr = x.initStackSp ∧ FlatLocation loc := by
  induction h with
  | entry => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | body hr hb ih =>
    obtain ⟨rfl, rfl, rfl, rfl, hsp, hloc⟩ := ih
    change _ = 0 at hloc
    subst hloc
    change some errorBlock = _ at hb
    cases hb
    exact ⟨rfl, rfl, rfl, rfl, hsp, Or.inl rfl⟩
  | plain hr he ih =>
    obtain ⟨rfl, rfl, rfl, rfl, hsp, hloc⟩ := ih
    rcases hloc with hloc | hloc
    · cases hloc
      cases he
      exact ⟨rfl, rfl, rfl, rfl, hsp, Or.inr rfl⟩
    · cases hloc
  | syscall hr he ih =>
    rcases ih.2.2.2.2.2 with hloc | hloc
    all_goals cases hloc
  | callee hr hf ha hc hn ih => cases hc
  | resume hr hf ha he ih =>
    rcases ih.2.2.2.2.2 with hloc | hloc
    all_goals cases hloc
  | jump hr hb he hj ht ha ih =>
    obtain ⟨rfl, rfl, rfl, rfl, hsp, hloc⟩ := ih
    change _ = 0 at hloc
    subst hloc
    change some errorBlock = _ at hb
    cases hb
    cases hj

/-- Runtime frame geometry discharges the static allocation theorem's frame condition.
The caller supplies the checked relationship between source allocation and backend size.
-/
theorem RuntimeAdmissibility.allocation_frame {p ec hs x}
    (h : RuntimeAdmissibility p ec hs x) {f fc d saved loc ir env}
    (hr : Reach p ec hs x f fc d saved loc ir env) (hsize : f.stackAllocBytes ≤ fcTotal fc) :
    LowerStackAlloc.Frame f ir.stackPtr := by
  have hf := h.frame f fc d saved loc ir env hr
  constructor
  · have hi := hf.2.2.2.2.1
    change ir.stackPtr.toNat ≤ 0x300000000 at hi
    change ir.stackPtr.toNat ≤ 0x400000000
    omega
  · have hl := hf.2.2.2.1
    omega

/-- The log contract is discharged by the exact host semantics in `LowerSyscallFraming`.
Other host handlers require their read agreement and protected-write contracts as well.
-/
theorem log64_runtime_contract (x : Input) (ir : IRState) (env : Host)
    (a b c d e : UInt64) (mem : UInt64 → UInt8) (rv : UInt64)
    (mem' : UInt64 → UInt8) (env' : Host) (hm : MemAgreeOutside x.privateRegion ir.mem mem) :
    SpillFrame x.privateRegion x.privateRegion
      (fun m => solanaSyscallSem.call "sol_log_64_" (a, b, c, d, e) m env) ir.mem mem rv mem' env' := by
  simp only [SpillFrame, HostNonInterfering, SpillMemFrame, LowerSyscallFraming.log64_exact]
  constructor
  · intro he
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
    exact ⟨mem, rfl⟩
  · intro he mem2 ht
    obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Option.some.inj he)
    obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Option.some.inj ht)
    exact ⟨hm, fun _ _ => rfl⟩

def errorInput : Input where
  ptr := ACC_MEM_LO + 1
  initMem := fun _ => 42
  initStackSp := 0x200001000
  hostState := {}

theorem error_rodata_base :
    errorInput.rodataBase = 0 ∧ errorInput.rodataBase = elfRodataBase ByteArray.empty :=
  ⟨rfl, rfl⟩

def errorState : SvmState := SvmState.ofMemMeta errorInput.initMem errorInput.hostState

/-- Inhabited runtime obligations, proved over the actual reachability relation. -/
theorem error_runtime : RuntimeAdmissibility errorProgram errorCert [] errorInput := by
  constructor
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro a _ hp
    exact hp
  · intro i hi
    change i < 0 at hi
    omega
  · intro f fc d saved loc ir env hr
    obtain ⟨rfl, rfl, rfl, rfl, hsp, _⟩ := error_reach hr
    refine ⟨?_, by decide, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hsp
    · decide
    · rw [hsp]
      decide
    · rw [hsp]
      decide
    · intro a ha
      exact False.elim (empty_spill ir.stackPtr a ha)
    · intro fr hf
      cases hf
  · intro f fc d saved stmt ss ir env hr
    obtain ⟨_, _, _, _, _, hloc⟩ := error_reach hr
    rcases hloc with hloc | hloc
    · cases hloc
      trivial
    · cases hloc
  · intro f fc d saved dst sym args ss ir env hr
    rcases (error_reach hr).2.2.2.2.2 with hloc | hloc
    all_goals cases hloc

def errorEntry : Entrypoint := fun _ => SolanaM.fail 7

theorem error_correspondence : SourceCorrespondence errorEntry (LowerEndToEnd.pairSource 7) [] := by
  apply sourceCorrespondence_of_runEntry (fun _ s => (7, s))
  · intro ptr s
    rfl
  · intro x
    exact LowerEndToEnd.pair_halts 7 x

theorem error_optimizer_checked :
    OptimizeProofs.validateOptProgram errorProgram errorProgram
      { entryTrace := [], optHelpers := #[], helperTraces := [] } = true := by
  cbv

/-- The admissible input really halts with nonzero code seven, preserves every account byte
and host effect, and cannot trap at any prefix. All initial account bytes are nonzero.
-/
theorem error_outcome :
    ∃ z, MachineHalts (certifiedInsns errorProgram errorCert []) errorProgram.rodata errorInput z ∧
      z.retCode = 7 ∧ z.finalHost = errorState.toMeta ∧
      (∀ a, ACC_MEM_LO.toNat ≤ a.toNat → z.finalMem a = errorState.mem a) ∧
      (∀ n, (machineRun (certifiedInsns errorProgram errorCert []) errorProgram.rodata n
        (initState errorInput)).status ≠ .trapped) := by
  obtain ⟨z, hz, hc, hh, hm, _⟩ := validated_fault_free_outcome error_correspondence
    LowerEndToEnd.pair_error_checked error_optimizer_checked error_machine_checked error_runtime
    (show InputRep errorInput errorState from ⟨rfl, rfl, rfl⟩) (show
      SolanaM.runEntry (errorEntry errorInput.ptr) errorState = (7, errorState) from rfl)
  exact ⟨z, hz, hc, hh, hm, machineHalts_fault_free hz⟩

theorem misaligned_rejected :
    ¬ RuntimeAdmissibility errorProgram errorCert [] { errorInput with initStackSp := 0x200001001 } := by
  intro h
  have ha := h.aligned
  change 1 = 0 at ha
  cases ha

theorem underflow_rejected :
    ¬ RuntimeAdmissibility errorProgram errorCert [] { errorInput with initStackSp := 0 } := by
  intro h
  have ha := h.stack_lo
  change 8589934592 ≤ 0 at ha
  omega

def errorInsns : Array SBPF.Insn :=
  #[.label "entrypoint", .alu64Imm .mov .r0 7, .exit]

theorem error_emission : certifiedInsns errorProgram errorCert [] = errorInsns := by
  cbv

def errorElf : ByteArray :=
  match SBPF.emitElf errorInsns errorProgram.rodata with
  | .ok (elf, _) => elf
  | .error _ => ByteArray.empty

theorem error_image_checked :
    checkElfImage errorElf (certifiedInsns errorProgram errorCert []) errorProgram.rodata = true := by
  rw [error_emission]
  decide +kernel

theorem error_loaded_artifact :
    ∃ a : LoadedArtifact, a.elfBytes = errorElf ∧
      ArtifactBinding a (certifiedInsns errorProgram errorCert []) errorProgram.rodata :=
  artifact_of_certifiedImage (checkElfImage_sound _ _ _ error_image_checked)

/-- Concrete composition all the way to the loaded image, with the external TCB
named in the hypothesis. Code seven and all nonzero account bytes are preserved.
-/
theorem error_loaded_outcome {exec : ByteArray → Input → Output → Prop}
    (htcb : LoaderAgreement exec) :
    ∃ a z, a.elfBytes = errorElf ∧
      ArtifactBinding a (certifiedInsns errorProgram errorCert []) errorProgram.rodata ∧
      exec errorElf errorInput z ∧ a.sha256Hex = sha256Hex errorElf ∧ z.retCode = 7 ∧
      z.finalHost = errorState.toMeta ∧
      (∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat → z.finalMem addr = 42) := by
  obtain ⟨a, hab, hb⟩ := error_loaded_artifact
  obtain ⟨z, hz, hc, hh, hm, _⟩ := error_outcome
  have hlabels : labelsUnique (certifiedInsns errorProgram errorCert []) := by
    rw [error_emission]
    unfold labelsUnique
    decide
  obtain ⟨he, hd, _⟩ := loadedElf_execution htcb hab hb hlabels error_rodata_base.2 hz
  exact ⟨a, z, hab, hb, he, hd, hc, hh, hm⟩

/-- Strict acceptance certifies source-bound lowering ABI validation, optimizer validation,
machine refinement, and complete ELF bytes bound to their SHA-256 identifier.
Equality of bytes is required independently of the digest. Full runtime refinement via
`strict_runtime_outcome` additionally requires source correspondence, the explicit semantic
`LowerEvidence.RefinementConditions`, and `RuntimeAdmissibility`. Strict mode replaces conservative
static spill pointer analysis with semantic runtime spill admissibility. -/
theorem strict_certification_evidence
    (env : Lean.Environment) (entry : Lean.Name) (opts : CompileOptions) (r : CertifiedCompileResult)
    (hc : compileEntrypointCertifiedStrict env entry opts = .ok r) :
    ∃ t a, r.lowerEvidence? = some t ∧
      LowerABIEndToEnd.validateLowerProgramABI t.monoProg t.rodata r.rawProg t.lowerCert = true ∧
      validateMachineProgram r.optProg r.entryCert r.helperCerts = true ∧
      checkElfImage r.elfBytes r.insns r.optProg.rodata = true ∧
      a.elfBytes = r.elfBytes ∧ a.sha256Hex = sha256Hex r.elfBytes ∧
      ArtifactBinding a r.insns r.optProg.rodata := by
  obtain ⟨t, ht, _, _, hl, _⟩ := compileEntrypointCertified_certifies_lower env entry opts r hc
  obtain ⟨hm, hi⟩ := CertifiedEndToEnd.strict_checks env entry opts r hc
  obtain ⟨a, he, hb⟩ := artifact_of_certifiedImage (checkCertifiedImage_sound r hi)
  exact ⟨t, a, ht, hl, hm, hi, he, hb.1.trans (congrArg sha256Hex he), hb⟩

/-- Output privacy covers lowering stack scratch and backend spills independently.
Every byte at or above the account-memory base remains observable. -/
def abiObservationInput (x : Input) : Input :=
  { x with privateRegion := fun addr => addr.toNat < STACK_MEM_HI.toNat ∨ x.privateRegion addr }

theorem abiObservationInput_account_visible {p ec hs x}
    (ha : RuntimeAdmissibility p ec hs x) (addr : Ptr) (haddr : ACC_MEM_LO.toNat ≤ addr.toNat) :
    ¬ (abiObservationInput x).privateRegion addr := by
  intro hp
  rcases hp with hlo | hprivate
  · have hgap : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    omega
  · exact ha.account_visible addr haddr hprivate

/-- Checked compiler data suffices for exact loaded-image execution and fault freedom.
The source and runtime obligations are independent of any compiler environment equation. -/
theorem strict_runtime_outcome_of_checked
    {r : CertifiedCompileResult} {t : LowerEvidence} {f : Entrypoint}
    (hv : LowerABIEndToEnd.validateLowerProgramABI t.monoProg t.rodata r.rawProg t.lowerCert = true)
    (ho : OptimizeProofs.validateOptProgram r.rawProg r.optProg r.optCert = true)
    (hm : validateMachineProgram r.optProg r.entryCert r.helperCerts = true)
    (hg : CertifiedElf.checkCertifiedImage r = true)
    (he : r.insns = certifiedInsns r.optProg r.entryCert r.helperCerts)
    (hs : SourceCorrespondence f t.monoProg t.rodata)
    {x : Input} {s post : SvmState} {rc : UInt64}
    (hlower : CertifiedEndToEnd.LowerEvidence.RefinementConditions t r.rawProg (abiObservationInput x))
    (ha : RuntimeAdmissibility r.optProg r.entryCert r.helperCerts x)
    (hi : InputRep x s) (hr : SolanaM.runEntry (f x.ptr) s = (rc, post)) :
    ∃ a z, a.elfBytes = r.elfBytes ∧ ArtifactBinding a r.insns r.optProg.rodata ∧
      MachineHalts r.insns r.optProg.rodata x z ∧ z.retCode = rc ∧ z.finalHost = post.toMeta ∧
      (∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat → z.finalMem addr = post.mem addr) ∧
      (∀ n, (machineRun r.insns r.optProg.rodata n (initState x)).status ≠ .trapped) ∧
      (∀ other, MachineHalts r.insns r.optProg.rodata x other → other = z) := by
  let xa := abiObservationInput x
  obtain ⟨priv, hl, hprivate⟩ : ∃ priv : Input → Ptr → Prop,
      LowerRefinesOutsideAt priv t.monoProg t.rodata r.rawProg xa ∧
      (∀ addr, priv xa addr → xa.privateRegion addr) := by
    rcases hlower with hlegacy | ⟨priv, hscratch, haccess, hprivate⟩
    · exact ⟨EmptyPrivate,
        lowerRefines_weaken (LowerEndToEnd.validateLowerProgram_sound _ _ _ _ hlegacy) _ xa,
        fun _ h => False.elim h⟩
    · exact ⟨priv, LowerABIEndToEnd.validateLowerProgramABI_sound_at _ _ _ _ priv xa hv hscratch haccess,
        hprivate⟩
  obtain ⟨y, hy, hrep⟩ := hs xa s hi rc post hr
  have hsep : ∀ addr, ¬ xa.privateRegion addr →
      ¬ CombinedPrivate priv (fun _ => x.privateRegion) xa addr := by
    intro addr hvisible hp
    exact hp.elim (fun h => hvisible (hprivate addr h)) (fun h => hvisible (Or.inr h))
  obtain ⟨z, hz, hobs, _, _⟩ := compose_validated_lower_and_machine_obs
    (visible := fun _ addr => ¬ xa.privateRegion addr) hsep hl ho hm
    (machineAdmissible_of_runtime ha) hy
  have hz' : MachineHalts r.insns r.optProg.rodata x z := by
    rwa [he]
  have hout := hrep.transport
    ⟨hobs.1, hobs.2.1, fun addr hv => hobs.2.2 addr (hsep addr hv)⟩
  obtain ⟨a, hab, hb⟩ := artifact_of_certifiedImage (checkCertifiedImage_sound r hg)
  exact ⟨a, z, hab, hb, hz', hout.1, hout.2.1,
    fun addr had => hout.mem_eq addr (abiObservationInput_account_visible ha addr had),
    machineHalts_fault_free hz', fun other ho => machineHalts_deterministic _ _ _ _ _ ho hz'⟩

/-- Public strict compiler bridge. The reusable operational model discharges source correspondence.
Beyond strict certification of lowering ABI validation, optimizer validation, machine refinement,
and exact ELF bytes/SHA-256, full runtime refinement requires the explicit semantic
`LowerEvidence.RefinementConditions` and `RuntimeAdmissibility` premises. Strict mode replaces
conservative static spill pointer analysis with semantic runtime spill admissibility.
This theorem returns exact loaded-image identity, deterministic observations, and fault freedom.
-/
theorem strict_runtime_outcome
    (env : Lean.Environment) (entry : Lean.Name) (opts : CompileOptions) (r : CertifiedCompileResult)
    {t : LowerEvidence} {f : Entrypoint}
    (hc : compileEntrypointCertifiedStrict env entry opts = .ok r) (ht : r.lowerEvidence? = some t)
    (model : Ptr → SvmState → UInt64 × SvmState)
    (hlean : ∀ ptr s, SolanaM.runEntry (f ptr) s = model ptr s)
    (hmono : ∀ x, let result := model x.ptr (SvmState.ofMemMeta x.initMem x.hostState)
      ∃ y, MonoHalts t.monoProg t.rodata x y ∧
        ObsEq x ⟨result.1, result.2.mem, result.2.toMeta⟩ y)
    {x : Input} {s post : SvmState} {rc : UInt64}
    (hlower : CertifiedEndToEnd.LowerEvidence.RefinementConditions t r.rawProg (abiObservationInput x))
    (ha : RuntimeAdmissibility r.optProg r.entryCert r.helperCerts x)
    (hi : InputRep x s) (hr : SolanaM.runEntry (f x.ptr) s = (rc, post)) :
    ∃ a z, a.elfBytes = r.elfBytes ∧ ArtifactBinding a r.insns r.optProg.rodata ∧
      MachineHalts r.insns r.optProg.rodata x z ∧ z.retCode = rc ∧ z.finalHost = post.toMeta ∧
      (∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat → z.finalMem addr = post.mem addr) ∧
      (∀ n, (machineRun r.insns r.optProg.rodata n (initState x)).status ≠ .trapped) ∧
      (∀ other, MachineHalts r.insns r.optProg.rodata x other → other = z) := by
  obtain ⟨ev, hev, _, _, hv, _⟩ := compileEntrypointCertified_certifies_lower env entry opts r hc
  have hevt : ev = t := Option.some.inj (hev.symm.trans ht)
  subst ev
  have ho := (compileEntrypointCertifiedWith_certifies_all .strict env entry opts r hc).2.1
  obtain ⟨hm, hg⟩ := CertifiedEndToEnd.strict_checks env entry opts r hc
  obtain ⟨c, hcore, _, hp, _, hec, hhs, hi', _, _, _, _, _, _⟩ :=
    compileEntrypointCertifiedWith_facts .strict env entry opts r hc
  have he : r.insns = certifiedInsns r.optProg r.entryCert r.helperCerts := by
    rw [hi', hp, hec, hhs]
    exact (compileEntrypointCertifiedCore_facts env entry c hcore).2.2.2.2.2.2.2
  exact strict_runtime_outcome_of_checked hv ho hm hg he
    (sourceCorrespondence_of_runEntry_refines model hlean hmono) hlower ha hi hr

end LeanSVM.Compiler.CertifiedAdmissibility

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.CertifiedAdmissibility."


#print axioms LeanSVM.Compiler.CertifiedAdmissibility.validated_stackAlloc_runtime_observations
