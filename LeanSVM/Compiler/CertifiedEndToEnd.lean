import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Compiler.LowerScratchObs
import LeanSVM.Compiler.LowerTraceSelfTest

namespace LeanSVM.Compiler.CertifiedEndToEnd

open LeanSVM
open LowerObservation ProgramRefinement ProgramMachine EntrypointSemantics
open ProgramEndToEnd CertifiedElf CertifiedEmission

/-- Strict compilation enforces both the machine validator and the exact image checker. -/
theorem strict_checks (env : Lean.Environment) (entry : Lean.Name)
    (opts : CompileOptions) (r : CertifiedCompileResult)
    (h : compileEntrypointCertifiedStrict env entry opts = .ok r) :
    validateMachineProgram r.optProg r.entryCert r.helperCerts = true ∧
      checkCertifiedImage r = true := by
  unfold compileEntrypointCertifiedStrict compileEntrypointCertifiedWith at h
  simp only [CertificationMode.checkStaticSpills] at h
  cases hc : compileEntrypointCertifiedCore env entry false with
  | error msg => simp [hc, bind, Except.bind] at h
  | ok c =>
    simp only [hc, bind, Except.bind] at h
    cases hev : LowerTrace.emit env entry (c.withOptions opts).rawProg with
    | error msg => simp [hev, Except.mapError] at h
    | ok ev =>
      simp only [hev, Except.mapError] at h
      split at h
      · cases h
      · rename_i hm
        split at h
        · cases h
        · rename_i hg
          cases h
          exact ⟨by simpa using hm, by simpa [CertifiedElf.checkCertifiedImage] using hg⟩

/-- ABI execution conditions are source reachability and memory geometry obligations.
Legacy certificates need no scratch obligations. The containment preserves the public observation policy. -/
def LowerEvidence.RefinementConditions (t : LowerEvidence) (raw : Program) (x : Input) : Prop :=
  LowerEndToEnd.validateLowerProgram t.monoProg t.rodata raw t.lowerCert = true ∨
    ∃ priv : Input → Ptr → Prop,
      LowerABIEndToEnd.ReachableScratchAt priv ⟨t.monoProg, t.rodata, raw, t.lowerCert⟩ x ∧
      (∀ state, LowerSemantics.MonoStepStar t.monoProg t.rodata
        (LowerSemantics.MonoState.init t.monoProg x) state →
        LowerMemory.LoadsOutsidePrivate { x with privateRegion := priv x } state) ∧
      (∀ addr, priv x addr → x.privateRegion addr)

/-- Every strict-certified ELF refines its extracted source, under source correspondence
    and the explicit runtime representation and machine admissibility obligations. -/
theorem compileEntrypointCertified_refines
    (env : Lean.Environment) (entry : Lean.Name)
    (opts : CompileOptions) (r : CertifiedCompileResult)
    {t : LowerEvidence} {f : Entrypoint}
    (hc : compileEntrypointCertifiedStrict env entry opts = .ok r)
    (ht : r.lowerEvidence? = some t)
    (hs : SourceCorrespondence f t.monoProg t.rodata)
    {x : Input} {s : SvmState} {code : UInt64} {s' : SvmState}
    (hlower : LowerEvidence.RefinementConditions t r.rawProg x)
    {spillPriv : Ptr → Prop}
    (ha : MachineAdmissible r.optProg r.entryCert r.helperCerts { x with privateRegion := spillPriv })
    (hspill : ∀ addr, spillPriv addr → x.privateRegion addr)
    (hi : InputRep x s)
    (hr : SolanaM.runEntry (f x.ptr) s = (code, s')) :
    CertifiedImage r.elfBytes r.insns r.optProg.rodata ∧
      ∃ z, MachineHalts r.insns r.optProg.rodata x z ∧ OutputRep x z code s' := by
  obtain ⟨ev, hev, _, _, hv, _⟩ :=
    Proofs.compileEntrypointCertified_certifies_lower env entry opts r hc
  have hevt : ev = t := Option.some.inj (hev.symm.trans ht)
  subst ev
  have ho := (Proofs.compileEntrypointCertifiedWith_certifies_all .strict env entry opts r hc).2.1
  obtain ⟨hm, hg⟩ := strict_checks env entry opts r hc
  obtain ⟨c, hcore, _, hp, _, hec, hhs, hi', _, _, _, _, _, _⟩ :=
    Proofs.compileEntrypointCertifiedWith_facts .strict env entry opts r hc
  have he : r.insns = certifiedInsns r.optProg r.entryCert r.helperCerts := by
    rw [hi', hp, hec, hhs]
    exact (Proofs.compileEntrypointCertifiedCore_facts env entry c hcore).2.2.2.2.2.2.2
  have hlow : ∃ priv : Input → Ptr → Prop,
      LowerScratchObs.LowerRefinesOutsideAt priv t.monoProg t.rodata r.rawProg x ∧
      (∀ addr, priv x addr → x.privateRegion addr) := by
    rcases hlower with hlegacy | ⟨priv, hscratch, haccess, hprivate⟩
    · exact ⟨LowerScratchObs.EmptyPrivate,
        LowerScratchObs.lowerRefines_weaken
          (LowerEndToEnd.validateLowerProgram_sound _ _ _ _ hlegacy) _ x, fun _ h => False.elim h⟩
    · exact ⟨priv, LowerABIEndToEnd.validateLowerProgramABI_sound_at _ _ _ _ priv x hv hscratch haccess,
        hprivate⟩
  obtain ⟨priv, hl, hprivate⟩ := hlow
  obtain ⟨y, hy, hrep⟩ := hs x s hi code s' hr
  have hsep : ∀ addr, (¬ x.privateRegion addr) →
      ¬ LowerScratchObs.CombinedPrivate priv (fun _ => spillPriv) x addr := by
    intro addr hv hp
    exact hp.elim (fun h => hv (hprivate addr h)) (fun h => hv (hspill addr h))
  obtain ⟨z, hz, hobs, _, _⟩ := LowerScratchObs.compose_validated_lower_and_machine_obs
    (visible := fun _ addr => ¬ x.privateRegion addr) hsep hl ho hm ha hy
  refine ⟨checkCertifiedImage_sound r hg, z, ?_, ?_⟩
  · rwa [he]
  · apply hrep.transport
    exact ⟨hobs.1, hobs.2.1, fun addr hv => hobs.2.2 addr (hsep addr hv)⟩

/-- Cursor-aware evidence has a checked program and an operational allocation-frontier obligation. -/
def LowerEvidence.CursorRefinementConditions (t : LowerEvidence) (raw : Program) (x : Input) : Prop :=
  LowerABIEndToEnd.validateLowerProgramABI t.monoProg t.rodata raw t.lowerCert .allocationCursor = true ∧
    LowerABIEndToEnd.Cursor.ReachableFrontierAt ⟨t.monoProg, t.rodata, raw, t.lowerCert⟩ x

/-- Compose checked allocation-aware lowering, optimization and machine certificates.
The IR observes its allocation buffers, while machine spills alone are private to machine execution. -/
theorem validated_stackAlloc_refines_machine
    {t : LowerEvidence} {raw opt : Program} {oc : OptimizeProofs.OptProgramCert}
    {ec : FuncCert} {hs : List FuncCert} {x : Input} {source : Output}
    {spillPriv : Input → Ptr → Prop}
    (hlower : LowerEvidence.CursorRefinementConditions t raw x)
    (hopt : OptimizeProofs.validateOptProgram raw opt oc = true)
    (hmac : validateMachineProgram opt ec hs = true)
    (hadm : MachineAdmissible opt ec hs { x with privateRegion := spillPriv x })
    (hsource : LowerSemantics.MonoHalts t.monoProg t.rodata x source) :
    ∃ machine, MachineHalts (certifiedInsns opt ec hs) opt.rodata x machine ∧
      LowerScratchObs.CursorObsEqOutside
        (LowerScratchObs.CombinedPrivate LowerScratchObs.EmptyPrivate spillPriv) x source machine := by
  have hl := LowerABIEndToEnd.validateLowerProgramABI_stackAlloc_sound_at
    t.monoProg t.rodata raw t.lowerCert x hlower.1 hlower.2
  exact LowerScratchObs.compose_validated_lower_and_machine_cursor_obs hl hopt hmac hadm hsource

/-! Data reification runs the production compiler. Only checker acceptance enters proofs. -/
private instance : Lean.ToExpr ByteArray where
  toTypeExpr := .const ``ByteArray []
  toExpr bytes := Lean.mkApp (.const ``ByteArray.mk []) (Lean.toExpr bytes.data)

deriving instance Lean.ToExpr for SBPF.Reg
deriving instance Lean.ToExpr for SBPF.AluOp
deriving instance Lean.ToExpr for SBPF.JmpCond
deriving instance Lean.ToExpr for SBPF.Insn
deriving instance Lean.ToExpr for Loc
deriving instance Lean.ToExpr for VRange
deriving instance Lean.ToExpr for OptimizeProofs.SymFact
deriving instance Lean.ToExpr for OptPassKind
deriving instance Lean.ToExpr for OptStep
deriving instance Lean.ToExpr for OptimizeProofs.OptStepCert
deriving instance Lean.ToExpr for OptimizeProofs.OptProgramCert

private def reifyLocs (ls : List (VReg × Loc)) : Std.HashMap VReg Loc :=
  ls.foldl (fun m (v, l) => m.insert v l) {}

private instance : Lean.ToExpr AllocResult where
  toTypeExpr := .const ``AllocResult []
  toExpr a := Lean.mkAppN (.const ``AllocResult.mk []) #[
    Lean.mkApp (.const ``reifyLocs []) (Lean.toExpr a.locs.toList),
    Lean.toExpr a.orderedBlocks, Lean.toExpr a.totalStackBytes,
    Lean.toExpr a.spillCount, Lean.toExpr a.usesScratch]

deriving instance Lean.ToExpr for FuncCert
deriving instance Lean.ToExpr for CompileResult
deriving instance Lean.ToExpr for CertifiedCompileResult

/-- A unary scalar entrypoint whose return code is success. -/
def constantSuccess (_ : UInt64) : UInt64 := 0

open Lean Elab Term in
elab "strict_fixture" n:ident : term => do
  let env ← getEnv
  let name ← realizeGlobalConstNoOverloadWithInfo n
  let r ← match compileEntrypointCertifiedStrict env name {} with
    | .error msg => throwError "strict fixture: {msg}"
    | .ok r => pure r
  return toExpr r

/-- The real 408-byte checked counter, including the overflow branch. -/
def checkedResult : CertifiedCompileResult := strict_fixture LowerTrace.checkedCounter

/-- Actual output of the unary constant-success entrypoint. -/
def constantResult : CertifiedCompileResult := strict_fixture constantSuccess

open ProgramEdgeRefinement

def checkedB0 : Block := checkedResult.optProg.entry.blocks[0]!
def checkedB1 : Block := checkedResult.optProg.entry.blocks[1]!
def checkedB2 : Block := checkedResult.optProg.entry.blocks[2]!

theorem checked_target_one : TargetChecks checkedResult.entryCert checkedB0 checkedB1 #[] := by
  have hp : checkedB1.params = #[] := rfl
  have hi : lookupLive checkedResult.entryCert.inCert checkedB1.id = [0, 1] := rfl
  have ho : liveAtTerm checkedResult.entryCert checkedB0 = [0, 1, 1] := rfl
  have he : edgeCode checkedResult.entryCert #[] #[] = [] := by cbv
  simp only [TargetChecks, hp, hi, ho, he]
  simp
  all_goals repeat' constructor
  all_goals cbv

theorem checked_target_two : TargetChecks checkedResult.entryCert checkedB0 checkedB2 #[] := by
  have hp : checkedB2.params = #[] := rfl
  have hi : lookupLive checkedResult.entryCert.inCert checkedB2.id = [] := rfl
  have ho : liveAtTerm checkedResult.entryCert checkedB0 = [0, 1, 1] := rfl
  have he : edgeCode checkedResult.entryCert #[] #[] = [] := by cbv
  simp only [TargetChecks, hp, hi, ho, he]
  simp
  all_goals repeat' constructor
  all_goals cbv

theorem checked_branch : checkEdgeRefinement checkedResult.entryCert checkedB0 = true := by
  have ht : checkTarget checkedResult.entryCert checkedB0 (1, #[]) = true := by
    change (decide (TargetChecks checkedResult.entryCert checkedB0 checkedB1 #[]) && _) = true
    rw [decide_eq_true checked_target_one]
    cbv
  have he : checkTarget checkedResult.entryCert checkedB0 (2, #[]) = true := by
    change (decide (TargetChecks checkedResult.entryCert checkedB0 checkedB2 #[]) && _) = true
    rw [decide_eq_true checked_target_two]
    cbv
  apply Bool.and_eq_true_iff.mpr
  constructor
  · change (_ && _ && (checkTarget checkedResult.entryCert checkedB0 (1, #[]) &&
      (checkTarget checkedResult.entryCert checkedB0 (2, #[]) && true)) && _ && _) = true
    rw [ht, he]
    cbv
  · cbv

theorem checked_function : checkFunction checkedResult.optProg checkedResult.entryCert = true := by
  have hb : checkedResult.entryCert.func.blocks.toList ++
      checkedResult.entryCert.alloc.orderedBlocks.toList =
      [checkedB0, checkedB1, checkedB2, checkedB0, checkedB1, checkedB2] := rfl
  simp only [checkFunction, hb, List.all_cons, List.all_nil, checked_branch]
  cbv

open LowerSemantics LowerSource CompileProofs in
/-- Kernel-checked acceptance of the emitted counter, including its exact image. -/
theorem checked_accepts :
    checkedResult.elfBytes.size = 408 ∧
    validateMachineProgram checkedResult.optProg checkedResult.entryCert checkedResult.helperCerts = true ∧
    checkCertifiedImage checkedResult = true := by
  constructor
  · decide +kernel
  · constructor
    · simp only [validateMachineProgram, checked_function]
      cbv
    · decide +kernel

/-- Kernel-checked acceptance of the constant-success machine program and image. -/
theorem constant_accepts :
    validateMachineProgram constantResult.optProg constantResult.entryCert constantResult.helperCerts = true ∧
    checkCertifiedImage constantResult = true := by
  constructor
  · cbv
  · decide +kernel

/-- A header mutation of the production counter is rejected. -/
theorem checked_bad_image :
    checkCertifiedImage { checkedResult with elfBytes := checkedResult.elfBytes.set! 0 0 } = false := by
  decide +kernel

/-- Dropping the production program's entry blocks is rejected against its machine certificate. -/
theorem checked_bad_machine :
    validateMachineProgram
      { checkedResult.optProg with entry := { checkedResult.optProg.entry with blocks := #[] } }
      checkedResult.entryCert checkedResult.helperCerts = false := by
  decide +kernel

/-- Extracted source evidence, regenerated by the production strict compiler. -/
def checkedEvidence : LowerEvidence := checkedResult.lowerEvidence?.getD LowerTrace.checkedCounterEvidence

open LowerSemantics LowerSource CompileProofs Proofs

/-- The actual extracted counter's increment branch, proved by symbolic Mono steps. -/
theorem checked_mono_increment (x : Input)
    (h : loadBytes x.initMem x.ptr .b8 ≠ 0xFFFFFFFFFFFFFFFF) :
    MonoHalts checkedEvidence.monoProg checkedEvidence.rodata x
      ⟨0, storeBytes x.initMem x.ptr .b8
        ((loadBytes x.initMem x.ptr .b8 + 1) &&& 0xFFFFFFFFFFFFFFFF), x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.casesTake rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  simp only [CertifiedIR.and_mask64, beq_iff_eq, h, boolW, ↓reduceIte]
  refine .step (.casesTake rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.retTop rfl) ?_
  simp only [CertifiedIR.and_mask64]
  exact .refl _

/-- The same extracted program rejects overflow without a memory write. -/
theorem checked_mono_overflow (x : Input)
    (h : loadBytes x.initMem x.ptr .b8 = 0xFFFFFFFFFFFFFFFF) :
    MonoHalts checkedEvidence.monoProg checkedEvidence.rodata x
      ⟨Err.arithmeticOverflow, x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.casesTake rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  simp only [CertifiedIR.and_mask64, h, beq_self_eq_true, boolW, ↓reduceIte]
  refine .step (.casesTake rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  exact .step (.retTop rfl) (.refl _)

/-- Runtime behavior of the real checked handler over arbitrary memory. -/
theorem checked_run (ptr : Ptr) (s : SvmState) :
    SolanaM.runEntry (LowerTrace.checkedCounter ptr) s =
      if s.readU64 ptr = 0xFFFFFFFFFFFFFFFF then (Err.arithmeticOverflow, s)
      else (0, s.writeU64 ptr (s.readU64 ptr + 1)) := by
  by_cases h : s.readU64 ptr = 0xFFFFFFFFFFFFFFFF
  all_goals simp [LowerTrace.checkedCounter, rawLoadU64, rawStoreU64, SolanaM.runEntry, h,
    Err.arithmeticOverflow]

/-- Source correspondence for the extracted production counter, including both branches. -/
theorem checked_correspondence :
    SourceCorrespondence LowerTrace.checkedCounter checkedEvidence.monoProg checkedEvidence.rodata := by
  intro x s hi code s' hr
  rw [checked_run] at hr
  have hv : loadBytes x.initMem x.ptr .b8 = s.readU64 x.ptr := by
    rw [hi.1]
    exact (svmState_readU64_eq_loadBytes s x.ptr).symm
  split at hr
  · rename_i h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr.symm
    refine ⟨⟨Err.arithmeticOverflow, x.initMem, x.hostState⟩, checked_mono_overflow x (hv.trans h), ?_⟩
    exact OutputRep.of_exact rfl hi.2.2 hi.1
  · rename_i h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr.symm
    refine ⟨⟨0, storeBytes x.initMem x.ptr .b8 (s.readU64 x.ptr + 1), x.hostState⟩, ?_, ?_⟩
    · have hm := checked_mono_increment x (by simpa [hv] using h)
      simpa only [CertifiedIR.and_mask64, hv] using hm
    · apply OutputRep.of_exact rfl hi.2.2
      rw [svmState_writeU64_eq_storeBytes, hi.1]

/-- Extracted unary scalar success source. -/
def constantEvidence : LowerEvidence := constantResult.lowerEvidence?.getD checkedEvidence

/-- The extracted scalar program halts with return code zero. -/
theorem constant_mono_halts (x : Input) :
    MonoHalts constantEvidence.monoProg constantEvidence.rodata x ⟨0, x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  exact .step (.retTop rfl) (.refl _)

/-- Scalar success corresponds to the executable constant-success Solana handler. -/
theorem constant_correspondence :
    SourceCorrespondence constOkEntry constantEvidence.monoProg constantEvidence.rodata := by
  intro x s hi code s' hr
  rw [constOkEntry_run] at hr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr.symm
  exact ⟨⟨0, x.initMem, x.hostState⟩, constant_mono_halts x, OutputRep.of_exact rfl hi.2.2 hi.1⟩

/-- Kernel checks for the source replay and optimizer chain of the real checked counter. -/
theorem checked_frontend :
    LowerEndToEnd.validateLowerProgram checkedEvidence.monoProg checkedEvidence.rodata
      checkedResult.rawProg checkedEvidence.lowerCert = true ∧
    OptimizeProofs.validateOptProgram checkedResult.rawProg checkedResult.optProg checkedResult.optCert = true := by
  decide +kernel

/-- Kernel checks for the unary success source replay and optimizer chain. -/
theorem constant_frontend :
    LowerEndToEnd.validateLowerProgram constantEvidence.monoProg constantEvidence.rodata
      constantResult.rawProg constantEvidence.lowerCert = true ∧
    OptimizeProofs.validateOptProgram constantResult.rawProg constantResult.optProg constantResult.optCert = true := by
  decide +kernel

theorem checked_emits :
    checkedResult.insns = certifiedInsns checkedResult.optProg checkedResult.entryCert checkedResult.helperCerts := by
  cbv

theorem constant_emits :
    constantResult.insns =
      certifiedInsns constantResult.optProg constantResult.entryCert constantResult.helperCerts := by
  cbv

/-- Counter source-to-image refinement for the reified production compiler output. -/
theorem checked_refines {x : Input} {s : SvmState} {code : UInt64} {s' : SvmState}
    (ha : MachineAdmissible checkedResult.optProg checkedResult.entryCert checkedResult.helperCerts x)
    (hi : InputRep x s)
    (hr : SolanaM.runEntry (LowerTrace.checkedCounter x.ptr) s = (code, s')) :
    CertifiedImage checkedResult.elfBytes checkedResult.insns checkedResult.optProg.rodata ∧
      ∃ z, MachineHalts checkedResult.insns checkedResult.optProg.rodata x z ∧ OutputRep x z code s' := by
  rw [checked_emits]
  exact CertifiedIR.entrypoint_to_certifiedImage_refines checked_correspondence
    (LowerEndToEnd.validateLowerProgram_sound _ _ _ _ checked_frontend.1)
    checked_frontend.2 checked_accepts.2.1 checked_accepts.2.2 rfl checked_emits rfl ha hi hr

/-- Constant-success source-to-image refinement for the real emitted image. -/
theorem constant_refines {x : Input} {s : SvmState}
    (ha : MachineAdmissible constantResult.optProg constantResult.entryCert constantResult.helperCerts x)
    (hi : InputRep x s) :
    CertifiedImage constantResult.elfBytes constantResult.insns constantResult.optProg.rodata ∧
      ∃ z, MachineHalts constantResult.insns constantResult.optProg.rodata x z ∧ OutputRep x z 0 s := by
  rw [constant_emits]
  exact CertifiedIR.entrypoint_to_certifiedImage_refines constant_correspondence
    (LowerEndToEnd.validateLowerProgram_sound _ _ _ _ constant_frontend.1)
    constant_frontend.2 constant_accepts.1 constant_accepts.2 rfl constant_emits rfl ha hi
    (constOkEntry_run x.ptr s)

/-- Instantiation of the public compiler theorem on the production checked counter. -/
theorem checked_compile_refines (env : Lean.Environment) (opts : CompileOptions)
    (hc : compileEntrypointCertifiedStrict env ``LowerTrace.checkedCounter opts = .ok checkedResult)
    {x : Input} {s : SvmState} {code : UInt64} {s' : SvmState}
    (ha : MachineAdmissible checkedResult.optProg checkedResult.entryCert checkedResult.helperCerts x)
    (hi : InputRep x s)
    (hr : SolanaM.runEntry (LowerTrace.checkedCounter x.ptr) s = (code, s')) :
    CertifiedImage checkedResult.elfBytes checkedResult.insns checkedResult.optProg.rodata ∧
      ∃ z, MachineHalts checkedResult.insns checkedResult.optProg.rodata x z ∧ OutputRep x z code s' :=
  compileEntrypointCertified_refines env _ opts checkedResult hc rfl checked_correspondence
    (Or.inl checked_frontend.1) ha (fun _ h => h) hi hr

/-- Instantiation of the public compiler theorem on scalar constant success. -/
theorem constant_compile_refines (env : Lean.Environment) (opts : CompileOptions)
    (hc : compileEntrypointCertifiedStrict env ``constantSuccess opts = .ok constantResult)
    {x : Input} {s : SvmState}
    (ha : MachineAdmissible constantResult.optProg constantResult.entryCert constantResult.helperCerts x)
    (hi : InputRep x s) :
    CertifiedImage constantResult.elfBytes constantResult.insns constantResult.optProg.rodata ∧
      ∃ z, MachineHalts constantResult.insns constantResult.optProg.rodata x z ∧ OutputRep x z 0 s :=
  compileEntrypointCertified_refines env _ opts constantResult hc rfl constant_correspondence
    (Or.inl constant_frontend.1) ha (fun _ h => h) hi
    (constOkEntry_run x.ptr s)

/-! Non-vacuity of the explicit machine-admissibility premises for the two fixtures. -/
open ProgramBlockRefinement LowerProofs

private def ordinary : Stmt → Bool
  | .call .. | .syscall .. | .rodataLoad .. => false
  | _ => true

private theorem ordinary_call (s : Stmt) (h : ordinary s = true) : callLike s = false := by
  cases s
  all_goals simp_all [ordinary, callLike]

private theorem ordinary_disjoint (s : Stmt) (h : ordinary s = true)
    (ir : IRState) : stmtMemDisjointFromSpills (fun _ => False) ir s := by
  cases s
  all_goals simp_all [ordinary, stmtMemDisjointFromSpills]

private theorem ordinary_statements (p : Program) (hs : List FuncCert) (x : Input)
    (hx : x.privateRegion = fun _ => False) (fuel : Nat)
    (safe : Func → FuncCert → IRState → Host → Prop) (ss : List Stmt)
    (h : ss.all ordinary = true) (ir : IRState) (env : Host) :
    StatementsAdmissible p hs x fuel safe ss ir env := by
  induction ss generalizing ir with
  | nil => trivial
  | cons s rest ih =>
    obtain ⟨hh, ht⟩ := Bool.and_eq_true_iff.mp (by simpa only [List.all_cons] using h)
    rw [statements_plain p hs x fuel safe s rest ir env (ordinary_call s hh)]
    constructor
    · rw [hx]
      exact ordinary_disjoint s hh ir
    · intro ir' _
      exact ih ht ir'

private theorem ordinary_eval_cons (p : Program) (fuel : Nat) (s : Stmt) (ss : List Stmt)
    (h : ordinary s = true) (ir : IRState) (env : Host) :
    evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem fuel (s :: ss) ir env =
      (evalIRStmt s ir).bind
        (fun ir' => evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem fuel ss ir' env) := by
  have hp : LowerIRBridge.isPlainStmt s = true := by
    cases s
    all_goals simp_all [ordinary, LowerIRBridge.isPlainStmt]
  rw [LowerIRBridge.stmts_plain_eq p fuel s ss ir env hp]
  cases evalIRStmt s ir
  all_goals simp only [Option.bind_none, Option.bind_some]
  all_goals rfl

private theorem ordinary_eval_sp (p : Program) (fuel : Nat) (ss : List Stmt)
    (h : ss.all ordinary = true) (ir ir' : IRState) (env env' : Host)
    (he : evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem fuel ss ir env = some (ir', env')) :
    ir'.stackPtr = ir.stackPtr := by
  induction ss generalizing ir with
  | nil =>
    simp only [evalIRProgStmts_nil, Option.some.injEq, Prod.mk.injEq] at he
    rw [← he.1]
  | cons s rest ih =>
    obtain ⟨hh, ht⟩ := Bool.and_eq_true_iff.mp (by simpa only [List.all_cons] using h)
    rw [ordinary_eval_cons p fuel s rest hh] at he
    cases hr : evalIRStmt s ir with
    | none => simp [hr] at he
    | some t =>
      simp only [hr, Option.bind_some] at he
      exact (ih ht t he).trans (evalIRStmt_sp s ir t hr)

/-- Zero-spill, call-free programs have admissible frames and accesses with no private bytes. -/
private theorem ordinary_admissible (p : Program) (ec : FuncCert) (hs : List FuncCert) (x : Input)
    (hx : x.privateRegion = fun _ => False) (hsp : 4096 ≤ x.initStackSp.toNat)
    (hb : fcBase ec = 0) (ht : fcTotal ec = 0)
    (ho : ∀ b ∈ p.entry.blocks.toList, b.stmts.toList.all ordinary = true)
    (hm : RodataMirror x.initMem x.rodataBase p.rodata) : MachineAdmissible p ec hs x := by
  refine ⟨hm, ?_⟩
  have blocks (fuel : Nat) (bid : BlockId) (ir : IRState) (env : Host)
      (hptr : ir.stackPtr = x.initStackSp) :
      BlocksAdmissible p hs x fuel p.entry ec 0 [] bid ir env := by
    induction fuel generalizing bid ir env with
    | zero => trivial
    | succ fuel ih =>
      constructor
      · refine ⟨?_, by decide, hsp, ?_, ?_, ?_⟩
        · simpa using hptr
        · simpa using x.initStackSp.toNat_lt
        · intro a ha
          exact False.elim (empty_spill _ a (by simpa [hb, ht] using ha))
        · intro frame hf
          simp at hf
      · intro b hfind
        have hmem : b ∈ p.entry.blocks.toList := List.mem_of_find?_eq_some hfind
        have hplain := ho b hmem
        constructor
        · exact ordinary_statements p hs x hx fuel _ _ hplain ir env
        · intro ir' env' he tgt args _ tb _ _
          apply ih
          simpa only [LowerProofs.bindBlockParams, bindParallelVals_stackPtr] using
            (ordinary_eval_sp p fuel _ hplain ir ir' env env' he).trans hptr
  intro fuel
  apply blocks
  simp only [initFuncIRState, bindParallelVals_stackPtr]

/-- Every runtime snapshot with a valid stack base is admissible for the checked counter. -/
theorem checked_admissible (ptr : Ptr) (s : SvmState) (hsp : 4096 ≤ s.stackSp.toNat) :
    MachineAdmissible checkedResult.optProg checkedResult.entryCert checkedResult.helperCerts
      (Input.ofSvmState ptr s) := by
  apply ordinary_admissible _ _ _ _ rfl hsp rfl rfl
  · intro b hb
    have hbs : checkedResult.optProg.entry.blocks.toList = [checkedB0, checkedB1, checkedB2] := rfl
    rw [hbs] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    all_goals decide +kernel
  · intro i hi
    change i < 0 at hi
    omega

/-- Every runtime snapshot with a valid stack base is admissible for scalar success. -/
theorem constant_admissible (ptr : Ptr) (s : SvmState) (hsp : 4096 ≤ s.stackSp.toNat) :
    MachineAdmissible constantResult.optProg constantResult.entryCert constantResult.helperCerts
      (Input.ofSvmState ptr s) := by
  apply ordinary_admissible _ _ _ _ rfl hsp rfl rfl
  · intro b hb
    have hbs : constantResult.optProg.entry.blocks.toList = [constantResult.optProg.entry.blocks[0]!] := rfl
    rw [hbs] at hb
    simp only [List.mem_singleton] at hb
    subst b
    decide +kernel
  · intro i hi
    change i < 0 at hi
    omega

/-- The actual counter image halts and increments, with no private-memory exclusions. -/
theorem checked_increment_image (ptr : Ptr) (s : SvmState) (hsp : 4096 ≤ s.stackSp.toNat)
    (h : s.readU64 ptr ≠ 0xFFFFFFFFFFFFFFFF) :
    ∃ z, MachineHalts checkedResult.insns checkedResult.optProg.rodata (Input.ofSvmState ptr s) z ∧
      OutputRep (Input.ofSvmState ptr s) z 0 (s.writeU64 ptr (s.readU64 ptr + 1)) := by
  apply (checked_refines (checked_admissible ptr s hsp)
    (InputRep.ofSvmState ptr s 0 (fun _ => False)) ?_).2
  simp only [checked_run, Input.ofSvmState, h, ↓reduceIte]

/-- The same counter image halts on overflow, leaving the complete observable state unchanged. -/
theorem checked_overflow_image (ptr : Ptr) (s : SvmState) (hsp : 4096 ≤ s.stackSp.toNat)
    (h : s.readU64 ptr = 0xFFFFFFFFFFFFFFFF) :
    ∃ z, MachineHalts checkedResult.insns checkedResult.optProg.rodata (Input.ofSvmState ptr s) z ∧
      OutputRep (Input.ofSvmState ptr s) z Err.arithmeticOverflow s := by
  apply (checked_refines (checked_admissible ptr s hsp)
    (InputRep.ofSvmState ptr s 0 (fun _ => False)) ?_).2
  simp only [checked_run, Input.ofSvmState, h, ↓reduceIte]

/-- Unary success halts and preserves the runtime snapshot at the machine boundary. -/
theorem constant_success_image (ptr : Ptr) (s : SvmState) (hsp : 4096 ≤ s.stackSp.toNat) :
    ∃ z, MachineHalts constantResult.insns constantResult.optProg.rodata (Input.ofSvmState ptr s) z ∧
      OutputRep (Input.ofSvmState ptr s) z 0 s :=
  (constant_refines (constant_admissible ptr s hsp)
    (InputRep.ofSvmState ptr s 0 (fun _ => False))).2

end LeanSVM.Compiler.CertifiedEndToEnd

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.CertifiedEndToEnd."

#print axioms LeanSVM.Compiler.CertifiedEndToEnd.validated_stackAlloc_refines_machine
