/-
  LeanSVM.Compiler.LowerEndToEnd
  Step 20 of the compiler-verification chain (`aeyakovenko/lean-svm#69`): the per-node
  rule dispatcher `validateLowerNode` over all twelve already-landed rule validators, the
  root-binding checker `checkRootBinding` proving `EntryRel`, the whole-program validator
  `validateLowerProgram`, and its soundness theorem `validateLowerProgram_sound` concluding
  `LowerRefines` via `simulation_compose_for` instantiated at an input whose private region
  is empty (both source halting and IR halting are insensitive to the private region, and
  observational equality only weakens when the region grows back). A concrete
  load-increment-store witness is accepted by kernel `decide`, mutating the scalar increment
  to a subtraction is rejected while its CFG stays valid, and unsupported rules are rejected.
-/
import LeanSVM.Compiler.LowerArithmetic
import LeanSVM.Compiler.LowerEffects
import LeanSVM.Compiler.LowerFold
import LeanSVM.Compiler.LowerFoldedBoolArm
import LeanSVM.Compiler.LowerInline
import LeanSVM.Compiler.LowerMemory
import LeanSVM.Compiler.LowerRodata
import LeanSVM.Compiler.OptimizeProofs
import LeanSVM.Compiler.Validate
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler.LowerEndToEnd

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerValue LeanSVM.Compiler.ProgramRefinement

/-! ## 1. Per-node rule dispatcher -/

/-- Dispatch a certificate node to the validator for its declared rule. Unsupported rules
    (`.arith`, `.argPack`, `.fallibleRet`) are rejected outright, never defaulted. Memory
    loads dispatch to `LowerMemory.checkMemory`, whose soundness is conditional on loads
    reading outside the private region. Syscalls dispatch to the general checker
    `LowerEffects.checkSyscall`, simulated when the private region is empty. -/
def validateLowerNode (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.rule with
  | .val => LowerValue.checkValue ctx n
  | .layout => LowerBoolMaterialize.checkBoolCtorMaterialize ctx n || LowerLayout.checkLayout ctx n
  | .scalar => LowerScalar.checkScalar ctx n
  | .arith => false
  | .mem => LowerMemory.checkMemory ctx n
  | .syscall => LowerEffects.checkSyscall ctx n
  | .rodata => LowerRodata.checkRodataGet ctx n
  | .control => LowerControl.checkControl ctx n
  | .ret => LowerReturn.checkReturn ctx n
  | .zeroFold => LowerFold.checkZeroFold ctx n
  | .inline =>
    LowerInline.checkInline ctx n || LowerInline.checkTailCall ctx n ||
      LowerInline.checkInlineRet ctx n || LowerFoldedBoolArm.checkBoolJoinedStepReturn ctx n
  | .helperCall => LowerHelpers.checkHelperCall ctx n
  | .helperRet => LowerHelpers.checkHelperReturn ctx n
  | .argPack => false
  | .fallibleRet => false
  | .arithDiamond => LowerArithmetic.checkArithmeticDiamond ctx n

/-- No input byte is private. This invariant also covers every modeled syscall. -/
def EmptyPrivate (x : Input) (_ : MonoState) : Prop :=
  ∀ a, ¬ x.privateRegion a

/-- Every accepted node is simulated when the input private region is empty. Memory loads
    then read observable bytes, and every modeled syscall respects memory agreement. -/
theorem validateLowerNode_sound (ctx : LowerCtx) (n : LowerNode)
    (h : validateLowerNode ctx n = true) :
    NodeSimulationFor EmptyPrivate ctx n := by
  cases hr : n.rule with
  | val =>
    have h' : LowerValue.checkValue ctx n = true := by
      simpa [validateLowerNode, hr] using h
    exact (LowerValue.checkValue_sound ctx n h').toFor _
  | layout =>
    have h' : LowerBoolMaterialize.checkBoolCtorMaterialize ctx n || LowerLayout.checkLayout ctx n = true := by
      simpa [validateLowerNode, hr] using h
    obtain hb | hl := Bool.or_eq_true_iff.mp h'
    · exact (LowerBoolMaterialize.checkBoolCtorMaterialize_sound ctx n hb).toFor _
    · exact (LowerLayout.checkLayout_sound ctx n hl).toFor _
  | scalar =>
    have h' : LowerScalar.checkScalar ctx n = true := by
      simpa [validateLowerNode, hr] using h
    exact (LowerScalar.checkScalar_sound ctx n h').toFor _
  | arith =>
    simp [validateLowerNode, hr] at h
  | mem =>
    have h' : LowerMemory.checkMemory ctx n = true := by
      simpa [validateLowerNode, hr] using h
    intro ks x ms ic cs hr he
    exact LowerMemory.checkMemory_sound_for ctx n h' ks x ms ic cs hr
      (LowerMemory.loadsOutsidePrivate_no_private x he ms)
  | syscall =>
    have h' : LowerEffects.checkSyscall ctx n = true := by
      simpa [validateLowerNode, hr] using h
    intro ks x ms ic cs hr he
    exact LowerEffects.checkSyscall_sound_observable h' x
      (fun _ sym _ _ _ => LowerEffects.respects_empty he sym) ks ms ic cs hr
  | rodata =>
    have h' : LowerRodata.checkRodataGet ctx n = true := by
      simpa [validateLowerNode, hr] using h
    exact (LowerRodata.checkRodataGet_sound ctx n h').toFor _
  | control =>
    have h' : LowerControl.checkControl ctx n = true := by
      simpa [validateLowerNode, hr] using h
    exact (LowerControl.checkControl_sound ctx n h').toFor _
  | ret =>
    have h' : LowerReturn.checkReturn ctx n = true := by
      simpa [validateLowerNode, hr] using h
    exact (LowerReturn.checkReturn_sound ctx n h').toFor _
  | zeroFold =>
    have h' : LowerFold.checkZeroFold ctx n = true := by
      simpa [validateLowerNode, hr] using h
    exact (LowerFold.checkZeroFold_sound ctx n h').toFor _
  | inline =>
    have h'' := h
    simp only [validateLowerNode, hr, Bool.or_eq_true] at h''
    rcases h'' with ((h'' | h'') | h'') | h''
    · exact (LowerInline.checkInline_sound ctx n h'').toFor _
    · exact (LowerInline.checkTailCall_sound ctx n h'').toFor _
    · exact (LowerInline.checkInlineRet_sound ctx n h'').toFor _
    · exact (LowerFoldedBoolArm.checkBoolJoinedStepReturn_sound ctx n h'').toFor _
  | helperCall =>
    have h' : LowerHelpers.checkHelperCall ctx n = true := by
      simpa [validateLowerNode, hr] using h
    exact (LowerHelpers.checkHelperCall_sound ctx n h').toFor _
  | helperRet =>
    have h' : LowerHelpers.checkHelperReturn ctx n = true := by
      simpa [validateLowerNode, hr] using h
    exact (LowerHelpers.checkHelperReturn_sound ctx n h').toFor _
  | argPack =>
    simp [validateLowerNode, hr] at h
  | fallibleRet =>
    simp [validateLowerNode, hr] at h
  | arithDiamond =>
    have h' : LowerArithmetic.checkArithmeticDiamond ctx n = true := by
      simpa [validateLowerNode, hr] using h
    exact (LowerArithmetic.checkArithmeticDiamond_sound ctx n h').toFor _

/-! ## 2. Root and helper bindings -/

/-- Executable entry correspondence: the entry declaration has the single parameter bound at
    the initial state, the entry node sits at block 0 statement 0 of the entry function with
    no active join points, a continuation that starts empty, depth zero or unpinned, a
    resolvable block 0, and every entry variable represented by register 0. -/
def checkRootBinding (m : MonoProgram) (_ro : MonoRodata) (p : Program)
    (c : LowerCert) : Bool :=
  match findDecl m m.entry with
  | none => false
  | some d =>
    match d.params, c.nodes[c.entry]? with
    | [q], some n =>
      decide (p.entry.params = #[0]) && decide (n.srcCode = d.body) &&
      decide (n.irLoc = ⟨none, 0, 0⟩) && decide (n.jpMap = []) &&
      decide (n.kont.site = none) &&
      (match n.callDepth? with
       | none => true
       | some 0 => true
       | some (_ + 1) => false) &&
      (findBlock? p.entry.blocks.toList 0).isSome &&
      n.varMap.all (fun e => decide (e.1 = q ∧ e.2 = .reg 0))
    | _, _ => false

/-- The root binding relates the initial source state to the initial IR cursor. -/
theorem checkRootBinding_sound (m : MonoProgram) (ro : MonoRodata) (p : Program)
    (c : LowerCert) (h : checkRootBinding m ro p c = true) :
    EntryRel ⟨m, ro, p, c⟩ := by
  unfold checkRootBinding at h
  cases hd : findDecl m m.entry with
  | none => simp [hd] at h
  | some d =>
    cases hp : d.params with
    | nil => simp [hd, hp] at h
    | cons q rest =>
      cases rest with
      | nil =>
        cases hn : c.nodes[c.entry]? with
        | none => simp [hd, hp, hn] at h
        | some n =>
          simp only [hd, hp, hn, Bool.and_eq_true, decide_eq_true_eq,
            Option.isSome_iff_exists, List.all_eq_true] at h
          obtain ⟨⟨⟨⟨⟨⟨⟨hparams, hsrc⟩, hir⟩, hjp⟩, hsite⟩, hdepth⟩, hblk⟩, hvars⟩ := h
          intro x code env k mc hinit
          have hinit' : MonoState.init m x =
              .running d.body (MonoEnv.empty.bind q (.scalar x.ptr)) []
                ⟨x.initMem, x.hostState, x.initStackSp⟩ := by
            simp [MonoState.init, hd, hp, bindAll]
          rw [hinit'] at hinit
          cases hinit
          obtain ⟨blk, hblk'⟩ := hblk
          refine ⟨blk, hblk', n, hn, ?_⟩
          refine ⟨d.body, MonoEnv.empty.bind q (.scalar x.ptr), [],
            ⟨x.initMem, x.hostState, x.initStackSp⟩, rfl, hsrc.symm, ?_, ?_, ?_, ?_,
            ⟨blk, hblk', ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · exact KontRel.start hsite KontRel.nil
          · intro dd hdd
            cases hdepth' : n.callDepth? with
            | none => simp [hdepth'] at hdd
            | some dd' =>
              cases dd' with
              | zero =>
                have hdd'' : dd = 0 := by
                  have he := Option.some.inj (hdepth'.symm.trans hdd)
                  exact he.symm
                rw [hdd'']
                rfl
              | succ dd'' =>
                simp [hdepth'] at hdepth
          · simp [hir, IRLoc.func?, initCursor]
          · simp [hir, initCursor]
          · simp [hir, initCursor]
          · intro a _
            simp [initCursor, initFuncIRState]
          · rfl
          · simp [initCursor, initFuncIRState]
          · simp [initCursor, initFuncIRState]
          · intro e he
            obtain ⟨he1, he2⟩ := hvars e he
            refine ⟨.scalar x.ptr, ?_, ?_⟩
            · simp [MonoEnv.bind, he1]
            · rw [he2]
              simp [VarRep.Matches, initCursor, initFuncIRState, bindParallelVals,
                hparams]
          · rw [hjp]
            exact JpEnvRel.nil _ _ _
      | cons q' rest' => simp [hd, hp] at h

/-- Executable helper-binding check, delegating to the certificate link checker per helper. -/
def checkHelperBindings (m : MonoProgram) (ro : MonoRodata) (p : Program)
    (c : LowerCert) : Bool :=
  c.helpers.toList.all (checkHelper ⟨m, ro, p, c⟩)

theorem checkHelperBindings_sound (m : MonoProgram) (ro : MonoRodata) (p : Program)
    (c : LowerCert) (h : checkHelperBindings m ro p c = true) :
    ∀ b ∈ c.helpers.toList,
      (∃ d, findDecl (⟨m, ro, p, c⟩ : LowerCtx).source b.declName = some d) ∧
      (∃ f, findHelper? (⟨m, ro, p, c⟩ : LowerCtx).target.helpers.toList
          b.helperLabel = some f ∧
        (∃ blk, findBlock? f.blocks.toList 0 = some blk) ∧
        ∃ n, (⟨m, ro, p, c⟩ : LowerCtx).cert.nodes[b.entryNode]? = some n ∧
          n.irLoc = ⟨some b.helperLabel, 0, 0⟩) := by
  intro b hb
  exact checkHelper_sound ⟨m, ro, p, c⟩ b (List.all_eq_true.mp h b hb)

/-! ## 3. Whole-program validator -/

/-- Fact-aware per-node check extending `validateLowerNode` with Bool joined-step returns. -/
def validateLowerNodeFacts (ctx : LowerCtx) (n : LowerNode) : Bool :=
  validateLowerNode ctx n ||
    (n.rule == .inline &&
      LowerFoldedBoolArm.checkBoolJoinedStepReturn ctx n
        (LowerRegFacts.atLoc ctx.target (LowerRegFacts.computeRegFacts ctx.target) n.irLoc))

theorem validateLowerNodeFacts_sound (ctx : LowerCtx) (n : LowerNode)
    (h : validateLowerNodeFacts ctx n = true) :
    NodeSimulationWith (LowerRegFacts.withFacts PlainK) EmptyPrivate ctx n := by
  obtain hv | hb := Bool.or_eq_true_iff.mp h
  · exact LowerRegFacts.lift_simulation (LowerRegFacts.compute_checked ctx.target)
      (validateLowerNode_sound ctx n hv)
  · exact LowerFoldedBoolArm.checkBoolJoinedStepReturnFacts_sound ctx n
      (Bool.and_eq_true_iff.mp hb).2

/-- The whole-program validator conjoins source well-formedness, post-lowering IR
    certification, CFG validity, rodata certification, root and helper bindings, node
    links, and per-node rule validation over the assembled context. -/
def validateLowerProgram (m : MonoProgram) (ro : MonoRodata) (p : Program)
    (c : LowerCert) : Bool :=
  checkMonoProgram m &&
  LeanSVM.Compiler.OptimizeProofs.certifyLoweredProg p &&
  checkProgramCFG p &&
  checkRodataCert p p.rodataTables &&
  checkRootBinding m ro p c &&
  checkHelperBindings m ro p c &&
  checkNodeLinks ⟨m, ro, p, c⟩ &&
  c.nodes.toList.all (validateLowerNodeFacts ⟨m, ro, p, c⟩)

/-- Soundness of the whole-program validator: every node is simulated for the
    empty-private-region invariant, the root binding gives the entry correspondence, and the
    links are valid, so `simulation_compose_with` yields the refinement. The private region
    is cleared for the composition and grown back afterwards, which is sound because source
    and IR halting do not depend on it and observational equality weakens with inclusion. -/
theorem validateLowerProgram_sound (m : MonoProgram) (ro : MonoRodata) (p : Program)
    (c : LowerCert) (h : validateLowerProgram m ro p c = true) :
    LowerRefines m ro p := by
  simp only [validateLowerProgram, Bool.and_eq_true] at h
  have hroot : checkRootBinding m ro p c = true := h.1.1.1.2
  have hnodes := h.2
  have hEntry : EntryRelWith (LowerRegFacts.withFacts PlainK) ⟨m, ro, p, c⟩ :=
    LowerRegFacts.lift_entry (LowerRegFacts.compute_checked p) (checkRootBinding_sound m ro p c hroot)
  have hSim : ∀ n ∈ c.nodes.toList,
      NodeSimulationWith (LowerRegFacts.withFacts PlainK) EmptyPrivate ⟨m, ro, p, c⟩ n := by
    intro n hn
    exact validateLowerNodeFacts_sound ⟨m, ro, p, c⟩ n (List.all_eq_true.mp hnodes n hn)
  intro x y hHalts
  let x' : Input := { x with privateRegion := fun _ => False }
  have hHalts' : MonoHalts m ro x' y := hHalts
  obtain ⟨z, hzIR, hzObs⟩ := simulation_compose_with (LowerRegFacts.withFacts_empty plain_empty)
    EmptyPrivate ⟨m, ro, p, c⟩ hEntry hSim x' y hHalts' (fun _ _ _ ha => ha)
  have hzIR' : IRHalts p x z := hzIR
  refine ⟨z, hzIR', ?_⟩
  exact ⟨hzObs.1, hzObs.2.1, MemAgreeOutside.mono hzObs.2.2 (fun _ ha => ha.elim)⟩

/-! ## 4. Concrete load-increment-store witness -/

/-- Source body: load a byte, project it, materialize one, add, store the sum back, return it. -/
def witBody4 : MonoCode := .ret 4
def witBody3 : MonoCode :=
  .letBind 5 (.app `LeanSVM.rawStoreU8 [.var 0, .var 4, .erased]) witBody4
def witBody2 : MonoCode :=
  .letBind 4 (.app (wn "UInt64" "add") [.var 2, .var 3]) witBody3
def witBody1 : MonoCode :=
  .letBind 3 (.atom (.lit (.uint64 1))) witBody2
def witBody0 : MonoCode := .letBind 2 (.proj 0 1) witBody1
def witBody : MonoCode :=
  .letBind 1 (.app `LeanSVM.rawLoadU8 [.var 0, .erased]) witBody0

/-- Hand-built source program for the witness. -/
def witSource : MonoProgram :=
  ⟨`entry, [{ name := `entry, params := [0], body := witBody }]⟩

/-- IR block: load, constant one, add64, store, return the sum register. -/
def witBlock : Block :=
  { id := 0
    stmts := #[.load .b1 2 0 0, .constImm 4 1, .binOp .add64 5 2 4,
      .store .b1 0 0 5]
    term := .ret 5 }

/-- Hand-built lowered IR program for the witness. -/
def witTarget : Program :=
  { entry := { name := "wit", params := #[0], blocks := #[witBlock] }
    rodata := ByteArray.empty }

/-- Entry and load node at statement 0. -/
def witNode0 : LowerNode :=
  { id := 0, srcCode := witBody, irLoc := ⟨none, 0, 0⟩, varMap := [(0, .reg 0)]
    jpMap := [], callDepth? := some 0, rule := .mem, succs := [1] }

/-- Projection node, sharing statement 1 with the following constant node. -/
def witNode1 : LowerNode :=
  { id := 1, srcCode := witBody0, irLoc := ⟨none, 0, 1⟩
    varMap := [(0, .reg 0), (1, .ctorTag 0 [.reg 2, .erased])]
    jpMap := [], callDepth? := some 0, rule := .layout, succs := [2] }

/-- Constant materialization node at statement 1. -/
def witNode2 : LowerNode :=
  { id := 2, srcCode := witBody1, irLoc := ⟨none, 0, 1⟩
    varMap := [(0, .reg 0), (1, .ctorTag 0 [.reg 2, .erased]), (2, .reg 2)]
    jpMap := [], callDepth? := some 0, rule := .val, succs := [3] }

/-- Scalar increment node at statement 2. -/
def witNode3 : LowerNode :=
  { id := 3, srcCode := witBody2, irLoc := ⟨none, 0, 2⟩
    varMap := [(0, .reg 0), (2, .reg 2), (3, .reg 4)]
    jpMap := [], callDepth? := some 0, rule := .scalar, succs := [4] }

/-- Store node at statement 3. -/
def witNode4 : LowerNode :=
  { id := 4, srcCode := witBody3, irLoc := ⟨none, 0, 3⟩
    varMap := [(0, .reg 0), (4, .reg 5)]
    jpMap := [], callDepth? := some 0, rule := .mem, succs := [5] }

/-- Entry return node at statement 4. -/
def witNode5 : LowerNode :=
  { id := 5, srcCode := witBody4, irLoc := ⟨none, 0, 4⟩
    varMap := [(4, .reg 5), (0, .reg 0), (5, .ctorTag 0 [.erased, .erased])]
    jpMap := [], callDepth? := some 0, rule := .ret, succs := [] }

/-- Hand-built certificate for the witness. -/
def witCert : LowerCert :=
  ⟨#[witNode0, witNode1, witNode2, witNode3, witNode4, witNode5], 0, #[]⟩

/-- The assembled witness context. -/
def witCtx : LowerCtx := ⟨witSource, [], witTarget, witCert⟩

/-- The positive witness passes the whole-program validator in the kernel. -/
theorem wit_accepted : validateLowerProgram witSource [] witTarget witCert = true := by
  decide

/-- The positive witness refines, deduced directly from the validator soundness theorem. -/
theorem wit_refines : LowerRefines witSource [] witTarget :=
  validateLowerProgram_sound witSource [] witTarget witCert wit_accepted

/-- Target with the increment mutated from `add64` to `sub64`. -/
def witTargetSub : Program :=
  { witTarget with entry := { witTarget.entry with blocks := #[
      { witBlock with stmts := #[.load .b1 2 0 0, .constImm 4 1,
        .binOp .sub64 5 2 4, .store .b1 0 0 5] }] } }

/-- The mutated target is still a structurally valid CFG. -/
theorem wit_sub_cfg_ok : checkProgramCFG witTargetSub = true := by decide

/-- The mutated target is rejected by the whole-program validator. -/
theorem wit_sub_rejected :
    validateLowerProgram witSource [] witTargetSub witCert = false := by
  decide

/-- A node whose rule is the unsupported `argPack` is rejected by the dispatcher. -/
theorem wit_argpack_rejected :
    validateLowerNode witCtx { witNode0 with rule := .argPack } = false := by
  decide

/-- A node whose rule is the unsupported `fallibleRet` is rejected by the dispatcher. -/
theorem wit_fallible_rejected :
    validateLowerNode witCtx { witNode0 with rule := .fallibleRet } = false := by
  decide

/-- The plain `arith` rule has no integrated validator and is rejected as well. -/
theorem wit_arith_rejected :
    validateLowerNode witCtx { witNode0 with rule := .arith } = false := by
  decide

/-- A `runEntry` pair carries an already-normalized exit code and an erased runtime state. -/
def pairBody (code : UInt64) : MonoCode :=
  .letBind 2 (.atom (.lit (.uint64 code)))
    (.letBind 1 (.ctor pairTag [.var 2, .erased]) (.ret 1))

def pairSource (code : UInt64) : MonoProgram := mkProg (pairBody code)

def pairTarget (code : UInt64) : Program :=
  { entry := { name := "pair_entry", params := #[0]
               blocks := #[{ id := 0, stmts := #[.constImm 1 code], term := .ret 1 }] }
    rodata := ByteArray.empty }

def pairCert (code : UInt64) : LowerCert :=
  { entry := 0, helpers := #[], nodes := #[
    { id := 0, srcCode := pairBody code, irLoc := ⟨none, 0, 0⟩, varMap := [(0, .reg 0)]
      jpMap := [], callDepth? := some 0, rule := .val, succs := [1] },
    { id := 1, srcCode := .letBind 1 (.ctor pairTag [.var 2, .erased]) (.ret 1)
      irLoc := ⟨none, 0, 1⟩, varMap := [(2, .reg 1)]
      jpMap := [], callDepth? := some 0, rule := .layout, succs := [2] },
    { id := 2, srcCode := .ret 1, irLoc := ⟨none, 0, 1⟩
      varMap := [(1, .ctorTag pairTag [.reg 1, .erased])]
      jpMap := [], callDepth? := some 0, rule := .ret, succs := [] }] }

/-- Success, nonzero error, and normalized error zero all pass the whole-program validator. -/
theorem pair_success_checked : validateLowerProgram (pairSource 0) [] (pairTarget 0) (pairCert 0) = true := by
  decide

theorem pair_error_checked : validateLowerProgram (pairSource 7) [] (pairTarget 7) (pairCert 7) = true := by
  decide

theorem pair_normalized_zero_checked : validateLowerProgram (pairSource Err.customBase) []
    (pairTarget Err.customBase) (pairCert Err.customBase) = true := by
  decide

theorem pair_success_refines : LowerRefines (pairSource 0) [] (pairTarget 0) :=
  validateLowerProgram_sound _ _ _ _ pair_success_checked

theorem pair_error_refines : LowerRefines (pairSource 7) [] (pairTarget 7) :=
  validateLowerProgram_sound _ _ _ _ pair_error_checked

theorem pair_normalized_zero_refines :
    LowerRefines (pairSource Err.customBase) [] (pairTarget Err.customBase) :=
  validateLowerProgram_sound _ _ _ _ pair_normalized_zero_checked

/-- Symbolic halting witnesses preserve arbitrary input memory and host state. -/
theorem pair_halts (code : UInt64) (x : Input) :
    MonoHalts (pairSource code) [] x ⟨code, x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  exact .step (.retTop rfl) (.refl _)

/-- A corrupted return register is rejected despite a valid target CFG. -/
def pairWrongTarget : Program :=
  { (pairTarget 7) with entry := { (pairTarget 7).entry with blocks := #[
    { id := 0, stmts := #[.constImm 1 7], term := .ret 0 }] } }

theorem pair_wrong_return_cfg : checkProgramCFG pairWrongTarget = true := by decide

theorem pair_wrong_return_rejected :
    validateLowerProgram (pairSource 7) [] pairWrongTarget (pairCert 7) = false := by decide

/-- Replacing the pair representation with `SvmStep.ok` fails at its constructor link. -/
def pairWrongTagCert : LowerCert :=
  let n := { (pairCert 7).nodes[2] with varMap := [(1, .ctorTag 0 [.reg 1, .erased])] }
  { (pairCert 7) with nodes := (pairCert 7).nodes.set! 2 n }

theorem pair_wrong_tag_rejected :
    validateLowerProgram (pairSource 7) [] (pairTarget 7) pairWrongTagCert = false := by decide

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerEndToEnd."

end LeanSVM.Compiler.LowerEndToEnd
