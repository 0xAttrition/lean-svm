import LeanSVM.Compiler.LowerTraceSelfTest
import LeanSVM.Compiler.LowerABISelfTest
import LeanSVM.Compiler.LowerSyscallFraming

/-!
Step 91 freezes the original production-prefix failures. Step 92 certifies helper zero stores.
The suffixes are small, closed stand-ins for the remaining logic. No production lowering runs here.
The frozen error predicates contain literal messages, independently of future replay changes.
-/
namespace LeanSVM.Compiler.LowerTraceRegression

open LeanSVM LowerSource LowerCertificate LowerIRBridge

def skipDone : MonoCode := .letBind 8 (.ctor 0 [.var 0, .var 2]) (.ret 8)

def skipAgain : MonoCode :=
  .letBind 5 (.atom (.lit (.uint64 8)))
    (.letBind 6 (.app `UInt64.add [.var 0, .var 5])
      (.letBind 7 (.atom (.lit (.uint64 1)))
        (.letBind 8 (.app `UInt64.sub [.var 1, .var 7])
          (.letBind 9 (.app `LeanSVM.Input.skipAccounts [.var 6, .var 8, .var 2]) (.ret 9)))))

def skipCases : MonoCode := .cases 4 [(0, [], skipAgain), (1, [], skipDone)] none

def skipCompare : MonoCode :=
  .letBind 4 (.app `UInt64.decEq [.var 1, .var 3]) skipCases

def skipCode : MonoCode := .letBind 3 (.atom (.lit (.uint64 0))) skipCompare

/-- The result is consumed by cases, so the loop entry call is not a tail call. -/
def evilLoaded : MonoCode :=
  .letBind 5 (.atom (.lit (.uint64 8)))
    (.letBind 6 (.app `UInt64.add [.var 0, .var 5])
      (.letBind 7 (.app `LeanSVM.Input.skipAccounts [.var 6, .var 3, .var 4])
        (.cases 7 [(0, [8, 9], .ret 8), (1, [10, 11], .ret 10)] none)))

def evilCode : MonoCode :=
  .letBind 2 (.app `LeanSVM.rawLoadU64 [.var 0, .var 1])
    (.cases 2 [(0, [3, 4], evilLoaded)] none)

def evilSource : MonoProgram :=
  ⟨`evilEntry, [
    ⟨`evilEntry, [0], .letBind 1
      (.app `Percolator.EvilMatcher.handleEvil [.var 0, .erased]) (.ret 1)⟩,
    ⟨`Percolator.EvilMatcher.handleEvil, [0, 1], evilCode⟩,
    ⟨`LeanSVM.Input.skipAccounts, [0, 1, 2], skipCode⟩]⟩

/-- Exact observed bb0, bb1, bb2, bb4 and bb8 shapes, including the dynamic result join. -/
def evilTarget : Program :=
  { entry := { name := "evilEntry", params := #[0], isEntry := true, blocks := #[
      { id := 0, stmts := #[.call (some 1) "fn_0_" #[0]], term := .ret 1 }] }
    helpers := #[{ name := "handleEvil", labelPrefix := "fn_0_", isEntry := false, params := #[0], blocks := #[
      { id := 0, stmts := #[.load .b8 2 0 0, .constImm 3 8, .binOp .add64 4 0 3],
        term := .jmp 1 #[4, 2] },
      { id := 1, params := #[5, 6], stmts := #[.constImm 9 0, .cmp .eq 10 6 9],
        term := .brCmpImm .eq 10 0 3 #[] 4 #[] },
      { id := 2, params := #[7, 8], term := .brCmpImm .eq 7 0 10 #[] 11 #[] },
      { id := 3, stmts := #[.constImm 11 8, .binOp .add64 12 5 11], term := .jmp 8 #[] },
      { id := 4, stmts := #[.constImm 30 0], term := .jmp 2 #[30, 5] },
      { id := 8, stmts := #[.constImm 28 1, .binOp .sub64 29 6 28], term := .jmp 1 #[12, 29] },
      { id := 10, term := .ret 8 },
      { id := 11, term := .ret 8 }] }]
    rodata := ByteArray.empty }

def governanceCode : MonoCode :=
  .letBind 2 (.app `LeanSVM.rawLoadU64 [.var 0, .var 1])
    (.cases 2 [(0, [3, 4],
      .letBind 5 (.atom (.lit (.uint64 8)))
        (.letBind 6 (.app `UInt64.add [.var 0, .var 5])
          (.letBind 7 (.app `LeanSVM.Input.skipAccounts [.var 6, .var 3, .var 4])
            (.cases 7 [(0, [8, 9], .ret 8), (1, [10, 11], .ret 10)] none))))] none)

def governanceSource : MonoProgram :=
  ⟨`governanceEntry, [
    ⟨`governanceEntry, [0], .letBind 1
      (.app `Percolator.GovernanceModule.dispatch [.var 0, .erased]) (.ret 1)⟩,
    ⟨`Percolator.GovernanceModule.dispatch, [0, 1], governanceCode⟩,
    ⟨`LeanSVM.Input.skipAccounts, [0, 1, 2], skipCode⟩]⟩

/-- The dispatch helper begins with the exact two stores and production load/call prefix. -/
def governanceTarget : Program :=
  { entry := { name := "governanceEntry", params := #[0], isEntry := true, blocks := #[
      { id := 0, stmts := #[.call (some 1) "fn_0_" #[0]], term := .ret 1 }] }
    helpers := #[
      { name := "dispatch", labelPrefix := "fn_0_", isEntry := false,
        stackAllocBytes := 16, params := #[0], blocks := #[
        { id := 0, stmts := #[
            .storeStackImm .b8 (-16) 0, .storeStackImm .b8 (-8) 0,
            .load .b8 2 0 0, .constImm 3 8, .binOp .add64 4 0 3,
            .call (some 5) "fn_1_" #[4, 2], .load .b8 6 5 0, .constImm 7 1, .cmp .ule 8 7 6],
          term := .brCmpImm .eq 8 0 1 #[] 2 #[] },
        { id := 1, term := .ret 5 }, { id := 2, term := .ret 5 }] },
      { name := "skipAccounts", labelPrefix := "fn_1_", isEntry := false, params := #[0, 1], blocks := #[
        { id := 0, term := .jmp 1 #[0, 1] },
        { id := 1, params := #[2, 3], stmts := #[.constImm 4 0, .cmp .eq 5 3 4],
          term := .brCmpImm .eq 5 0 2 #[] 3 #[] },
        { id := 2, stmts := #[.call (some 6) "fn_2_" #[2], .constImm 7 1, .binOp .sub64 8 3 7],
          term := .jmp 1 #[6, 8] },
        { id := 3, term := .ret 2 }] },
      { name := "advance", labelPrefix := "fn_2_", isEntry := false, params := #[0], blocks := #[
        { id := 0, stmts := #[.constImm 1 8, .binOp .add64 2 0 1], term := .ret 2 }] }]
    rodata := ByteArray.empty }

/-- Both source fixtures are closed and have a valid unary entry declaration. -/
theorem sources_closed :
    checkMonoProgram evilSource = true ∧ checkMonoProgram governanceSource = true := by
  decide

/-- Rejection is not caused by a missing CFG target or a jump-argument arity mismatch. -/
theorem targets_cfg :
    checkProgramCFG evilTarget = true ∧ checkProgramCFG governanceTarget = true := by
  decide

/-- Frozen diagnostics retain the exact formatting expression used by the old binding rule. -/
def evilErrorBefore : String :=
  let fn : Lean.Name := `UInt64.decEq
  let args : List MonoAtom := [.var 1, .var 3]
  s!"unsupported replay application: {fn} {repr args}"

def governanceErrorBefore : String :=
  let fn : Lean.Name := `LeanSVM.rawLoadU64
  let args : List MonoAtom := [.var 0, .var 1]
  s!"unsupported replay application: {fn} {repr args}"

/-- These baseline predicates have no dependency on replay's implementation. -/
def EvilRejectedBefore (result : Except String LowerEvidence) : Prop :=
  result = .error evilErrorBefore

def GovernanceRejectedBefore (result : Except String LowerEvidence) : Prop :=
  result = .error governanceErrorBefore

/-- Frozen observations remain available after a future replay fix changes the live checks below. -/
def evilResultBefore : Except String LowerEvidence := .error evilErrorBefore

def governanceResultBefore : Except String LowerEvidence := .error governanceErrorBefore

theorem frozen_rejections :
    EvilRejectedBefore evilResultBefore ∧ GovernanceRejectedBefore governanceResultBefore := by
  constructor
  · rfl
  · rfl

-- Submit reflexivity directly to the kernel, avoiding elaborator reduction of the replay budget.
open Lean Meta Elab Tactic in
elab "kernel_refl_before" : tactic => do
  let goal ← getMainGoal
  let type ← instantiateMVars (← goal.getType)
  let some (_, _, rhs) := type.eq? | throwError "expected equality"
  goal.assign (← mkEqRefl rhs)
  replaceMainGoal []

/- Capture actual replay output, rather than constructing the loop nodes by hand. -/
open Lean Elab Term in
elab "evil_replay_evidence" : term => do
  match LowerTrace.emitRaw evilSource.entry evilTarget evilSource [] with
  | .error msg => throwError "EvilMatcher replay: {msg}"
  | .ok ev => return toExpr ev

def evilReplayEvidence : LowerEvidence := evil_replay_evidence

theorem evil_header_reaches_recursive_subtraction :
    LowerTrace.emitRaw evilSource.entry evilTarget evilSource [] = .ok evilReplayEvidence := by
  kernel_refl_before

def scalarVars : VarMap := [(0, .reg 5), (1, .reg 6), (2, .erased), (3, .reg 9)]

def scalarNode : LowerNode :=
  ⟨0, skipCompare, ⟨some "fn_0_", 1, 1⟩, scalarVars, [], some 1, .scalar, [1], .direct none⟩

def scalarNext : LowerNode :=
  { scalarNode with
    id := 1
    srcCode := skipCases
    irLoc := ⟨some "fn_0_", 1, 2⟩
    varMap := (4, .reg 10) :: scalarVars, rule := .control, succs := [] }

def scalarContext : LowerCtx :=
  ⟨evilSource, [], evilTarget, ⟨#[scalarNode, scalarNext], 0, #[]⟩⟩

theorem decEq_register_operands_legacy_accepted :
    LowerScalar.plan false scalarVars `UInt64.decEq [.var 1, .var 3] =
      some (.cmp64 .eq, 6, 9) ∧
    LowerScalar.checkScalarWith false scalarContext scalarNode = true := by
  constructor
  · rfl
  · decide

/-- The requested production-mode acceptance is false in the unchanged scalar checker. -/
theorem decEq_register_operands_production_rejected :
    LowerScalar.plan true scalarVars `UInt64.decEq [.var 1, .var 3] = none ∧
    LowerScalar.checkScalarWith true scalarContext scalarNode = false := by
  constructor
  · rfl
  · decide

def memoryNode : LowerNode :=
  ⟨0, governanceCode, ⟨some "fn_0_", 0, 2⟩, [(0, .reg 0), (1, .erased)],
    [], some 1, .mem, [1], .direct none⟩

def memoryNext : LowerNode :=
  { memoryNode with
    id := 1
    srcCode := .cases 2 [(0, [3, 4],
      .letBind 5 (.atom (.lit (.uint64 8)))
        (.letBind 6 (.app `UInt64.add [.var 0, .var 5])
          (.letBind 7 (.app `LeanSVM.Input.skipAccounts [.var 6, .var 3, .var 4])
            (.cases 7 [(0, [8, 9], .ret 8), (1, [10, 11], .ret 10)] none))))] none,
    irLoc := ⟨some "fn_0_", 0, 3⟩,
    varMap := (2, .ctorTag 0 [.reg 2, .erased]) :: memoryNode.varMap,
    rule := .control, succs := [] }

def memoryContext : LowerCtx :=
  ⟨governanceSource, [], governanceTarget, ⟨#[memoryNode, memoryNext], 0, #[]⟩⟩

theorem rawLoadU64_erased_state_accepted :
    LowerMemory.checkMemory memoryContext memoryNode = true := by
  decide

/-- Independent binding and call checks use the body cursor after both zero stores. -/
def governancePrefixContext : LowerCtx :=
  ⟨governanceSource, [], governanceTarget,
    ⟨#[⟨0, governanceSource.decls[0]!.body, ⟨none, 0, 0⟩, [(0, .reg 0)], [], some 0,
          .helperCall, [1, 3], .direct none⟩,
       { memoryNode with id := 1, succs := [2] },
       { memoryNext with id := 2 },
       ⟨3, .ret 1, ⟨none, 0, 1⟩, [(1, .reg 1), (0, .reg 0)], [], some 0, .ret, [], .direct none⟩],
      0, #[⟨`Percolator.GovernanceModule.dispatch, "fn_0_", 1⟩]⟩⟩

theorem governance_prefix_and_load_checked :
    LowerHelperABI.checkPackedHelper governancePrefixContext
      ⟨`Percolator.GovernanceModule.dispatch, "fn_0_", 1⟩ = true ∧
    LowerABIEndToEnd.checkScalarHelperCallABI governancePrefixContext
      (governancePrefixContext.cert.nodes[0]'(by decide)) = true ∧
    LowerMemory.checkMemory governancePrefixContext (governancePrefixContext.cert.nodes[1]'(by decide)) = true := by
  decide

/-- The initial header and comparison now replay. The next unsupported shape is the outlined
    advance call, represented by scalar addition in this intentionally shortened source fixture. -/
def governanceErrorAfterHeader : String :=
  let fn : Lean.Name := `UInt64.add
  let args : List MonoAtom := [.var 0, .var 5]
  s!"unsupported replay application: {fn} {repr args}"

theorem governance_header_reaches_outlined_advance :
    (LowerTrace.emitRaw governanceSource.entry governanceTarget governanceSource [] =
      .error governanceErrorAfterHeader) ∧
    zeroPrefix? governanceTarget.helpers[0]!
      governanceTarget.helpers[0]!.blocks[0]!.stmts.toList = some [-16, -8] ∧
    LowerMemory.checkMemory governancePrefixContext (governancePrefixContext.cert.nodes[1]'(by decide)) = true := by
  constructor
  · kernel_refl_before
  · decide

/-- The two private stores execute before the accepted rawLoadU64 statement. -/
theorem governance_zero_prefix_runs (ic : IRCursor)
    (hf : ic.func = governanceTarget.helpers[0]!)
    (hs : ic.stmts = (governanceTarget.helpers[0]!.blocks[0]!).stmts.toList) :
    LowerIRBridge.IRSegs governanceTarget ic (LowerHelperABI.zeroCursor ic [-16, -8]) := by
  apply LowerHelperABI.zeroPrefix_run
  rw [hf, hs]
  rfl

/-- Mutations retain the rest of the production prefix and its allocated sixteen-byte frame. -/
def governanceMutation (stmt : Stmt) : LowerCtx :=
  { governancePrefixContext with target :=
      { governanceTarget with helpers := governanceTarget.helpers.modify 0 fun f =>
          { f with blocks := f.blocks.modify 0 fun b => { b with stmts := b.stmts.set! 0 stmt } } } }

def rejectedPrefix (ctx : LowerCtx) : Bool :=
  !(LowerHelperABI.checkPackedHelper ctx ⟨`Percolator.GovernanceModule.dispatch, "fn_0_", 1⟩) &&
    (match ctx.cert.nodes[0]? with
    | some n => !(LowerABIEndToEnd.checkScalarHelperCallABI ctx n)
    | none => true)

theorem nonzero_init_rejected :
    rejectedPrefix (governanceMutation (.storeStackImm .b8 (-16) 1)) = true := by decide

theorem wrong_zero_width_rejected :
    rejectedPrefix (governanceMutation (.storeStackImm .b4 (-16) 0)) = true := by decide

theorem unaligned_zero_rejected :
    rejectedPrefix (governanceMutation (.storeStackImm .b8 (-12) 0)) = true := by decide

theorem out_of_frame_zero_rejected :
    rejectedPrefix (governanceMutation (.storeStackImm .b8 (-24) 0)) = true := by decide

def governanceWrongLength (idx : Nat) : LowerCtx :=
  { governancePrefixContext with cert :=
      { governancePrefixContext.cert with nodes := governancePrefixContext.cert.nodes.modify 1 fun n =>
          { n with irLoc := { n.irLoc with stmtIdx := idx } } } }

theorem wrong_prefix_length_rejected :
    rejectedPrefix (governanceWrongLength 0) = true ∧
    rejectedPrefix (governanceWrongLength 1) = true ∧
    rejectedPrefix (governanceWrongLength 3) = true := by decide

/-- Zero initialization also precedes packed and tagged helper entry loads. -/
def prependZero (f : Func) : Func :=
  { f with stackAllocBytes := 16
           blocks := f.blocks.modify 0 fun b =>
             { b with stmts := #[.storeStackImm .b8 (-16) 0, .storeStackImm .b8 (-8) 0] ++ b.stmts } }

def packedZeroContext : LowerCtx :=
  let ctx := LowerHelperABI.Examples.sixCtx (-8)
  { ctx with
    target := { ctx.target with helpers := ctx.target.helpers.map prependZero }
    cert := { ctx.cert with nodes := ctx.cert.nodes.modify 6 fun n =>
      { n with irLoc := { n.irLoc with stmtIdx := 4 } } } }

def fallibleZeroContext (tag : Nat) : LowerCtx :=
  let ctx := LowerHelperABI.Examples.fallCtx tag (-8)
  { ctx with
    target := { ctx.target with helpers := ctx.target.helpers.map prependZero }
    cert := { ctx.cert with nodes := ctx.cert.nodes.map fun n =>
      if n.irLoc.helperLabel? = some "fall" then
        { n with irLoc := { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 2 } } else n } }

theorem packed_zero_prefix_checked :
    LowerHelperABI.checkArgPack packedZeroContext (packedZeroContext.cert.nodes[5]'(by decide)) = true ∧
    LowerHelperABI.checkNodeLinksABI packedZeroContext = true := by decide +kernel

theorem fallible_zero_prefix_checked :
    LowerHelperABI.checkFallibleCall (fallibleZeroContext 0)
      ((fallibleZeroContext 0).cert.nodes[0]'(by decide +kernel)) = true ∧
    LowerHelperABI.checkFallibleCall (fallibleZeroContext 1)
      ((fallibleZeroContext 1).cert.nodes[0]'(by decide +kernel)) = true ∧
    LowerHelperABI.checkNodeLinksABI (fallibleZeroContext 0) = true ∧
    LowerHelperABI.checkNodeLinksABI (fallibleZeroContext 1) = true := by decide +kernel

/-- The outlined helper enters with two machine arguments and one erased state token. -/
def recursiveVars : VarMap := [(0, .reg 2), (1, .reg 3), (2, .erased)]

def recursiveHeader : LowerNode :=
  ⟨0, skipCode, ⟨some "fn_1_", 0, 0⟩, [(0, .reg 0), (1, .reg 1), (2, .erased)],
    [], some 2, .inline, [1], .direct none⟩

def recursiveCompare : LowerNode :=
  ⟨1, skipCompare, ⟨some "fn_1_", 1, 1⟩, (3, .reg 4) :: recursiveVars,
    [], some 2, .scalar, [2], .loop none [9]⟩

def recursiveCases : LowerNode :=
  { recursiveCompare with
    id := 2
    srcCode := skipCases
    irLoc := ⟨some "fn_1_", 1, 2⟩
    varMap := (4, .reg 5) :: recursiveCompare.varMap
    rule := .control
    succs := [] }

def recursiveBackEdge : LowerNode :=
  ⟨3, .letBind 9 (.app `LeanSVM.Input.skipAccounts [.var 6, .var 8, .var 2]) (.ret 9),
    ⟨some "fn_1_", 2, 3⟩, [(6, .reg 6), (8, .reg 8), (2, .erased)],
    [], some 2, .inline, [4], .loop none [9]⟩

def recursiveBody : LowerNode :=
  ⟨4, skipCode, ⟨some "fn_1_", 1, 0⟩, recursiveVars, [], some 2, .val, [1], .loop none [9]⟩

def recursiveContext : LowerCtx :=
  ⟨governanceSource, [], governanceTarget,
    ⟨#[recursiveHeader, recursiveCompare, recursiveCases, recursiveBackEdge, recursiveBody], 0, #[]⟩⟩

theorem governance_erased_header_binding :
    LowerInline.loopParams? recursiveHeader.varMap [0, 1, 2]
      [.var 0, .var 1, .var 2] [2, 3] [0, 1] = some recursiveVars ∧
    LowerInline.loopParams? recursiveBackEdge.varMap [0, 1, 2]
      [.var 6, .var 8, .var 2] [2, 3] [6, 8] = some recursiveVars := by decide

/-- The initial jump executes the zero binding in bb1 and reaches the real comparison.
    Production scalar-table acceptance remains the independent, frozen Step 91 observation. -/
theorem governance_recursive_header_reaches_comparison :
    LowerInline.checkRecursiveHeader recursiveContext recursiveHeader = true ∧
    LowerInline.checkInline recursiveContext recursiveHeader = true ∧
    LowerABIEndToEnd.InlineLift.checkRecursiveHeader recursiveContext recursiveHeader = true ∧
    LowerABIEndToEnd.checkABICore recursiveContext recursiveHeader = true ∧
    recursiveCompare.irLoc = ⟨some "fn_1_", 1, 1⟩ ∧
    governanceTarget.helpers[1]!.blocks[1]!.stmts[1]? = some (.cmp .eq 5 3 4) ∧
    LowerScalar.checkScalarWith false recursiveContext recursiveCompare = true := by decide

theorem governance_recursive_back_edge_checked :
    LowerInline.checkTailCall recursiveContext recursiveBackEdge = true ∧
    LowerABIEndToEnd.InlineLift.checkTailCall recursiveContext recursiveBackEdge = true ∧
    LowerABIEndToEnd.checkABICore recursiveContext recursiveBackEdge = true := by decide

/-- Mutate the actual jump while retaining the expected source bindings and successor. -/
def recursiveJumpMutation (block : Nat) (term : Term) : LowerCtx :=
  { recursiveContext with target :=
    { governanceTarget with helpers := governanceTarget.helpers.modify 1 fun f =>
      { f with blocks := f.blocks.modify block fun b => { b with term } } } }

def headerRejected (ctx : LowerCtx) : Bool :=
  !LowerInline.checkInline ctx recursiveHeader &&
    !LowerABIEndToEnd.checkABICore ctx recursiveHeader

def backEdgeRejected (ctx : LowerCtx) : Bool :=
  !LowerInline.checkTailCall ctx recursiveBackEdge &&
    !LowerABIEndToEnd.checkABICore ctx recursiveBackEdge

theorem swapped_recursive_arguments_rejected :
    headerRejected (recursiveJumpMutation 0 (.jmp 1 #[1, 0])) = true ∧
    backEdgeRejected (recursiveJumpMutation 2 (.jmp 1 #[8, 6])) = true := by decide

theorem discarded_recursive_live_argument_rejected :
    headerRejected (recursiveJumpMutation 0 (.jmp 1 #[0])) = true ∧
    backEdgeRejected (recursiveJumpMutation 2 (.jmp 1 #[6])) = true := by decide

theorem wrong_recursive_header_target_rejected :
    headerRejected (recursiveJumpMutation 0 (.jmp 3 #[0, 1])) = true ∧
    backEdgeRejected (recursiveJumpMutation 2 (.jmp 3 #[6, 8])) = true := by decide

/-- Dropping a live binding from the certificate also fails, even with the original IR jump. -/
def missingLiveHeader : LowerCtx :=
  { recursiveContext with cert := { recursiveContext.cert with
      nodes := recursiveContext.cert.nodes.modify 1 fun n =>
        { n with varMap := n.varMap.filter (fun q => q.1 != 1) } } }

theorem discarded_recursive_live_binding_rejected :
    headerRejected missingLiveHeader = true := by decide

/-- An unused recursive declaration must not change ordinary hardware-call conventions. -/
def ordinaryModeSource : MonoProgram :=
  ⟨`ordinaryEntry, [
    ⟨`ordinaryEntry, [0], .letBind 1 (.app `ordinaryId [.var 0]) (.ret 1)⟩,
    ⟨`ordinaryId, [10], .ret 10⟩,
    ⟨`LeanSVM.Input.skipAccounts, [0, 1, 2], skipCode⟩]⟩

def ordinaryModeTarget : Program :=
  { entry := { name := "ordinaryEntry", params := #[0], isEntry := true, blocks := #[
      { id := 0, stmts := #[.call (some 1) "ordinaryId" #[0]], term := .ret 1 }] }
    helpers := #[{
      name := "ordinaryId"
      labelPrefix := "ordinaryId"
      params := #[3]
      isEntry := false
      blocks := #[{ id := 0, term := .ret 3 }] }]
    rodata := ByteArray.empty }

open Lean Elab Term in
elab "ordinary_mode_evidence" : term => do
  match LowerTrace.emitRaw ordinaryModeSource.entry ordinaryModeTarget ordinaryModeSource [] with
  | .error msg => throwError "ordinary mode replay: {msg}"
  | .ok ev => return toExpr ev

def ordinaryModeEvidence : LowerEvidence := ordinary_mode_evidence

theorem ordinary_hardware_replay_stays_direct :
    LowerTrace.emitRaw ordinaryModeSource.entry ordinaryModeTarget ordinaryModeSource [] =
      .ok ordinaryModeEvidence := by
  kernel_refl_before

theorem ordinary_hardware_call_with_recursive_neighbor_checked :
    ordinaryModeEvidence.lowerCert.nodes.toList.all (fun n => decide (n.kont = .direct none)) = true ∧
    LowerABIEndToEnd.validateLowerProgramABI ordinaryModeSource [] ordinaryModeTarget
      ordinaryModeEvidence.lowerCert = true := by decide


/-- A nonzero input enters the loop body, calls fn_2_, then takes the recursive back-edge. -/
def recursiveHardwareBody : MonoCode :=
  .letBind 1 (.atom (.lit (.uint64 0)))
    (.cases 0 [(0, [], .ret 0)] (some
      (.letBind 2 (.app `recursiveAdvance [.var 0])
        (.letBind 3 (.app `recursiveHardware [.var 2]) (.ret 3)))))

def recursiveHardwareSource : MonoProgram :=
  ⟨`recursiveHardwareEntry, [
    ⟨`recursiveHardwareEntry, [0],
      .letBind 1 (.app `recursiveHardware [.var 0]) (.ret 1)⟩,
    ⟨`recursiveHardware, [0], recursiveHardwareBody⟩,
    ⟨`recursiveAdvance, [10], .letBind 11 (.atom (.lit (.uint64 0))) (.ret 11)⟩]⟩

/-- fn_1_ suspends its loop continuation across the hardware call to fn_2_. -/
def recursiveHardwareTarget : Program :=
  { entry := { name := "recursiveHardwareEntry", params := #[0], isEntry := true, blocks := #[
      { id := 0, stmts := #[.call (some 1) "fn_1_" #[0]], term := .ret 1 }] }
    helpers := #[
      { name := "recursiveHardware", labelPrefix := "fn_1_", params := #[0], isEntry := false,
        blocks := #[
          { id := 0, term := .jmp 1 #[0] },
          { id := 1, params := #[1], stmts := #[.constImm 2 0],
            term := .brCmpImm .eq 1 0 3 #[] 2 #[] },
          { id := 2, stmts := #[.call (some 3) "fn_2_" #[1]], term := .jmp 1 #[3] },
          { id := 3, term := .ret 1 }] },
      { name := "recursiveAdvance", labelPrefix := "fn_2_", params := #[0], isEntry := false,
        blocks := #[{ id := 0, stmts := #[.constImm 1 0], term := .ret 1 }] }]
    rodata := ByteArray.empty }

open Lean Elab Term in
elab "recursive_hardware_evidence" : term => do
  match LowerTrace.emitRaw recursiveHardwareSource.entry recursiveHardwareTarget recursiveHardwareSource [] with
  | .error msg => throwError "recursive hardware replay: {msg}"
  | .ok ev => return toExpr ev

def recursiveHardwareEvidence : LowerEvidence := recursive_hardware_evidence

/-- The checked hardware call really suspends a loop, enters directly, then resumes the loop. -/
theorem recursive_hardware_call_frame_modes :
    (recursiveHardwareEvidence.lowerCert.nodes[5]?.map (·.kont)) = some (.loop none [3]) ∧
    (recursiveHardwareEvidence.lowerCert.nodes[6]?.map (·.kont)) = some (.direct none) ∧
    (recursiveHardwareEvidence.lowerCert.nodes[8]?.map (·.kont)) = some (.loop none [3]) := by
  decide

/-- Replay and whole-program ABI validation accept the call from an active recursive region. -/
theorem recursive_hardware_call_abi_checked :
    LowerTrace.emitRaw recursiveHardwareSource.entry recursiveHardwareTarget recursiveHardwareSource [] =
      .ok recursiveHardwareEvidence ∧
    LowerABIEndToEnd.validateLowerProgramABI recursiveHardwareSource [] recursiveHardwareTarget
      recursiveHardwareEvidence.lowerCert = true := by
  constructor
  · kernel_refl_before
  · decide

/-- The production non-tail call enters bb1 with two live parameters and an erased state. -/
def evilLoopHeader : LowerNode :=
  ⟨0, skipCode, ⟨some "fn_0_", 1, 0⟩, [(0, .reg 5), (1, .reg 6), (2, .erased)],
    [], some 1, .val, [1], .loop (some (4, 7)) [9]⟩

def evilLoopEntry : LowerNode :=
  ⟨3, .letBind 7 (.app `LeanSVM.Input.skipAccounts [.var 6, .var 3, .var 4])
      (.cases 7 [(0, [8, 9], .ret 8), (1, [10, 11], .ret 10)] none),
    ⟨some "fn_0_", 0, 3⟩, [(0, .reg 0), (6, .reg 4), (3, .reg 2), (4, .erased)],
    [], some 1, .inline, [0], .direct none⟩

def evilLoopContext : LowerCtx :=
  ⟨evilSource, [], evilTarget, ⟨#[evilLoopHeader,
    { scalarNode with kont := evilLoopHeader.kont, succs := [2] },
    { scalarNext with id := 2, kont := evilLoopHeader.kont }, evilLoopEntry,
    { evilLoopEntry with
      id := 4
      srcCode := .cases 7 [(0, [8, 9], .ret 8), (1, [10, 11], .ret 10)] none
      irLoc := ⟨some "fn_0_", 4, 0⟩
      varMap := [(7, .ctorTag 0 [.reg 5, .erased]), (0, .reg 0), (6, .reg 4)] },
    { recursiveBackEdge with
      id := 5
      irLoc := ⟨some "fn_0_", 8, 2⟩
      varMap := [(6, .reg 12), (8, .reg 29), (2, .erased)]
      callDepth? := some 1, succs := [0], kont := evilLoopHeader.kont }], 3, #[]⟩⟩

theorem evil_non_tail_loop_entry_checked :
    LowerInline.loopParams? evilLoopEntry.varMap [0, 1, 2] [.var 6, .var 3, .var 4]
      [5, 6] [4, 2] = some evilLoopHeader.varMap ∧
    LowerInline.checkInlineLoopEntry evilLoopContext evilLoopEntry = true ∧
    LowerABIEndToEnd.checkABICore evilLoopContext evilLoopEntry = true ∧
    LowerValue.checkValue evilLoopContext evilLoopHeader = true ∧
    LowerScalar.checkScalarWith false evilLoopContext (evilLoopContext.cert.nodes[1]'(by decide)) = true ∧
    LowerInline.checkTailCall evilLoopContext (evilLoopContext.cert.nodes[5]'(by decide)) = true ∧
    LowerABIEndToEnd.checkABICore evilLoopContext (evilLoopContext.cert.nodes[5]'(by decide)) = true := by
  decide +kernel

/-- A closed recursive region returns to code that still needs the original input register. -/
def inlineLoopResume : MonoCode :=
  .letBind 2 (.app `UInt64.add [.var 0, .var 1]) (.ret 2)

def inlineLoopBody : MonoCode :=
  .letBind 12 (.atom (.lit (.uint64 0)))
    (.cases 10 [(0, [], .ret 10)] (some
      (.letBind 13 (.app `inlineLoop [.var 12, .var 11]) (.ret 13))))

def inlineLoopSource : MonoProgram :=
  ⟨`inlineLoopEntry, [
    ⟨`inlineLoopEntry, [0], .letBind 1 (.app `inlineLoop [.var 0, .erased]) inlineLoopResume⟩,
    ⟨`inlineLoop, [10, 11], inlineLoopBody⟩]⟩

def inlineLoopTarget : Program :=
  { entry := { name := "inlineLoopEntry", params := #[0], isEntry := true, blocks := #[
      { id := 0, term := .jmp 1 #[0] },
      { id := 1, params := #[5], stmts := #[.constImm 9 0],
        term := .brCmpImm .eq 5 0 2 #[] 3 #[] },
      { id := 2, stmts := #[.binOp .add64 8 0 5], term := .ret 8 },
      { id := 3, term := .jmp 1 #[9] }] }
    rodata := ByteArray.empty }

open Lean Elab Term in
elab "inline_loop_evidence" : term => do
  match LowerTrace.emitRaw inlineLoopSource.entry inlineLoopTarget inlineLoopSource [] with
  | .error msg => throwError "inline loop replay: {msg}"
  | .ok ev => return toExpr ev

def inlineLoopEvidence : LowerEvidence := inline_loop_evidence

theorem inline_loop_replay_and_abi_checked :
    LowerTrace.emitRaw inlineLoopSource.entry inlineLoopTarget inlineLoopSource [] =
      .ok inlineLoopEvidence ∧
    LowerABIEndToEnd.validateLowerProgramABI inlineLoopSource [] inlineLoopTarget
      inlineLoopEvidence.lowerCert = true := by
  constructor
  · kernel_refl_before
  · decide

/-- Exercise the ABI core even when the legacy whole-program validator also accepts. -/
theorem inline_loop_both_validator_cores_checked :
    LowerEndToEnd.validateLowerProgram inlineLoopSource [] inlineLoopTarget
      inlineLoopEvidence.lowerCert = true ∧
    inlineLoopEvidence.lowerCert.nodes.toList.all (fun n =>
      LowerABIEndToEnd.checkABICore
        ⟨inlineLoopSource, [], inlineLoopTarget, inlineLoopEvidence.lowerCert⟩ n) = true := by
  decide +kernel

/-- The header reservation closes the recursive edge without changing site or hardware depth. -/
theorem inline_loop_reserved_back_edge :
    inlineLoopEvidence.lowerCert.nodes.toList.any (fun n =>
      decide (n.irLoc = ⟨none, 3, 0⟩) && n.succs.any (fun j =>
        inlineLoopEvidence.lowerCert.nodes[j]?.toList.any (fun h =>
          decide (h.irLoc = ⟨none, 1, 0⟩ ∧ h.kont = n.kont ∧ h.callDepth? = some 0)))) = true := by
  decide

def wrongLoopResume : LowerCert :=
  { inlineLoopEvidence.lowerCert with nodes := inlineLoopEvidence.lowerCert.nodes.modify 1 fun n =>
      { n with srcCode := .ret 0 } }

theorem inline_loop_wrong_resume_rejected :
    LowerABIEndToEnd.validateLowerProgramABI inlineLoopSource [] inlineLoopTarget wrongLoopResume = false := by
  decide

def wrongLoopResumeSite : LowerCert :=
  { inlineLoopEvidence.lowerCert with nodes := inlineLoopEvidence.lowerCert.nodes.modify 2 fun n =>
      { n with kont := .loop (some (0, 1)) [13] } }

theorem inline_loop_wrong_resume_target_rejected :
    LowerABIEndToEnd.validateLowerProgramABI inlineLoopSource [] inlineLoopTarget
      wrongLoopResumeSite = false := by
  decide

def changedLoopCapture : LowerCert :=
  { inlineLoopEvidence.lowerCert with nodes := inlineLoopEvidence.lowerCert.nodes.modify 1 fun n =>
      { n with varMap := n.varMap.map fun p => if p.1 == 0 then (0, .reg 9) else p } }

theorem inline_loop_changed_live_capture_rejected :
    LowerABIEndToEnd.validateLowerProgramABI inlineLoopSource [] inlineLoopTarget
      changedLoopCapture = false := by
  decide

/-- A write in the loop would overwrite the live entry register used after the inline return. -/
def clobberedLoopCapture : Program :=
  { inlineLoopTarget with entry.blocks := inlineLoopTarget.entry.blocks.modify 3 fun b =>
      { b with stmts := #[.constImm 0 0] } }

theorem inline_loop_live_capture_clobber_rejected :
    LowerABIEndToEnd.validateLowerProgramABI inlineLoopSource [] clobberedLoopCapture
      inlineLoopEvidence.lowerCert = false := by
  decide

/-- Keep the EvilMatcher loop blocks verbatim and return directly on its exit arm. -/
def evilClosedTarget : Program :=
  { evilTarget with helpers := evilTarget.helpers.map fun f =>
    { f with blocks := f.blocks.filterMap fun b =>
      if b.id == 4 then some { b with stmts := #[], term := .ret 5 }
      else if b.id == 2 || b.id == 10 || b.id == 11 then none
      else some b } }

open Lean Elab Term in
elab "evil_closed_evidence" : term => do
  match LowerTrace.emitRaw evilSource.entry evilClosedTarget evilSource [] with
  | .error msg => throwError "closed EvilMatcher replay: {msg}"
  | .ok ev => return toExpr ev

def evilClosedEvidence : LowerEvidence := evil_closed_evidence

/-- Follow actual certificate links from the fused literal binding through sub64 to bb1. -/
def evilReplayLoop (p : Program) (cert : LowerCert) : Bool :=
  let ctx : LowerCtx := ⟨evilSource, [], p, cert⟩
  cert.nodes.toList.any fun h =>
    decide (h.irLoc = ⟨some "fn_0_", 1, 0⟩ ∧
      h.varMap = [(0, .reg 5), (1, .reg 6), (2, .erased)]) &&
    LowerValue.checkValue ctx h && h.succs.any fun j =>
      cert.nodes[j]?.toList.any fun cmp =>
        decide (cmp.irLoc = ⟨some "fn_0_", 1, 1⟩) && LowerScalar.checkScalar ctx cmp &&
        cert.nodes.toList.any fun jump =>
          decide (jump.irLoc = ⟨some "fn_0_", 3, 2⟩ ∧
            jump.srcCode = .letBind 7 (.atom (.lit (.uint64 1)))
              (.letBind 8 (.app `UInt64.sub [.var 1, .var 7])
                (.letBind 9 (.app `LeanSVM.Input.skipAccounts [.var 6, .var 8, .var 2]) (.ret 9)))) &&
          LowerInline.checkJumpValue ctx jump &&
          LowerABIEndToEnd.InlineLift.checkJumpValue ctx jump && jump.succs.any fun k =>
            cert.nodes[k]?.toList.any fun sub =>
              decide (sub.irLoc = ⟨some "fn_0_", 8, 1⟩ ∧ sub.varMap.lookup? 7 = some (.reg 28)) &&
              LowerScalar.checkScalar ctx sub && sub.succs.any fun l =>
                cert.nodes[l]?.toList.any fun back =>
                  decide (back.irLoc = ⟨some "fn_0_", 8, 2⟩ ∧
                    back.varMap.lookup? 8 = some (.reg 29) ∧ back.kont = h.kont ∧
                    back.callDepth? = h.callDepth?) &&
                  LowerInline.checkTailCall ctx back && LowerABIEndToEnd.checkABICore ctx back &&
                  back.succs.contains h.id

theorem evil_actual_replay_closes_bb8_bb1 :
    evilReplayLoop evilTarget evilReplayEvidence.lowerCert = true := by decide

theorem evil_closed_actual_replay_and_abi :
    LowerTrace.emitRaw evilSource.entry evilClosedTarget evilSource [] = .ok evilClosedEvidence ∧
    evilReplayLoop evilClosedTarget evilClosedEvidence.lowerCert = true ∧
    LowerABIEndToEnd.validateLowerProgramABI evilSource [] evilClosedTarget
      evilClosedEvidence.lowerCert = true := by
  constructor
  · kernel_refl_before
  · decide +kernel

/-- Preserve the pre-95b mistake: resume with a static constructor at the exit cursor. -/
def evilStaticJoinCert : LowerCert :=
  { evilReplayEvidence.lowerCert with nodes := evilReplayEvidence.lowerCert.nodes.map fun n =>
    if n.irLoc == ⟨some "fn_0_", 2, 0⟩ then
      { n with
        irLoc := ⟨some "fn_0_", 4, 0⟩
        varMap := n.varMap.map fun (v, rep) =>
          (v, match rep with
            | .joinedStep _ _ => .ctorTag 0 [.reg 5, .erased]
            | other => other) }
    else n }

/-- A static constructor at bb4 still cannot certify the dynamic join. -/
theorem evil_dynamic_join_remains_unchecked :
    LowerABIEndToEnd.validateLowerProgramABI evilSource [] evilTarget evilStaticJoinCert = false := by
  decide +kernel

/-- The full production-shaped fixture now checks its dynamic tag/payload join. -/
theorem evil_dynamic_join_now_checked :
    LowerTrace.emitRaw evilSource.entry evilTarget evilSource [] = .ok evilReplayEvidence ∧
    LowerABIEndToEnd.validateLowerProgramABI evilSource [] evilTarget evilReplayEvidence.lowerCert = true := by
  constructor
  · kernel_refl_before
  · decide +kernel

/-- Change only the split edge or its first materialized value. -/
def evilSplitMutation (term : Term) (params : Array VReg) (literal : UInt64) : Program :=
  { evilClosedTarget with helpers := evilClosedTarget.helpers.map fun f =>
    { f with blocks := f.blocks.map fun b =>
      if b.id == 3 then { b with term }
      else if b.id == 8 then { b with params, stmts := b.stmts.set! 0 (.constImm 28 literal) }
      else b } }

def evilSplitRejected (p : Program) : Bool :=
  let ctx : LowerCtx := ⟨evilSource, [], p, evilClosedEvidence.lowerCert⟩
  evilClosedEvidence.lowerCert.nodes.toList.all fun n =>
    if n.irLoc == ⟨some "fn_0_", 3, 2⟩ then
      !LowerInline.checkJumpValue ctx n && !LowerABIEndToEnd.InlineLift.checkJumpValue ctx n
    else true

theorem evil_split_nonempty_args_rejected :
    evilSplitRejected (evilSplitMutation (.jmp 8 #[12]) #[] 1) = true := by decide +kernel

theorem evil_split_nonempty_params_rejected :
    evilSplitRejected (evilSplitMutation (.jmp 8 #[]) #[28] 1) = true := by decide +kernel

theorem evil_split_wrong_target_rejected :
    evilSplitRejected (evilSplitMutation (.jmp 1 #[]) #[] 1) = true := by decide +kernel

theorem evil_split_wrong_literal_rejected :
    evilSplitRejected (evilSplitMutation (.jmp 8 #[]) #[] 2) = true := by decide +kernel

namespace Step95

/-- The outlined cursor helper returns an actual successful step with erased state. -/
def advanceCode : MonoCode :=
  .letBind 2 (.atom (.lit (.uint64 8)))
    (.letBind 3 (.app `UInt64.add [.var 0, .var 2])
      (.letBind 4 (.ctor 0 [.var 3, .var 1]) (.ret 4)))

def skipAgain : MonoCode :=
  .letBind 5 (.app `advance [.var 0, .var 2])
    (.cases 5 [(0, [6, 7],
      .letBind 10 (.atom (.lit (.uint64 1)))
        (.letBind 11 (.app `UInt64.sub [.var 1, .var 10])
          (.letBind 9 (.app `LeanSVM.Input.skipAccounts [.var 6, .var 11, .var 7]) (.ret 9))))] none)

def skipCode : MonoCode :=
  .letBind 3 (.atom (.lit (.uint64 0)))
    (.letBind 4 (.app `UInt64.decEq [.var 1, .var 3])
      (.cases 4 [(0, [], skipAgain), (1, [], skipDone)] none))

/-- Include the production load and comparison following fn_1_'s scalarized result. -/
def dispatchResume : MonoCode :=
  .letBind 12 (.app `LeanSVM.rawLoadU64 [.var 8, .var 9])
    (.cases 12 [(0, [13, 14],
      .letBind 15 (.atom (.lit (.uint64 1)))
        (.letBind 16 (.app `UInt64.decLe [.var 15, .var 13])
          (.cases 16 [(0, [], .ret 8), (1, [], .ret 8)] none)))] none)

def governanceCode : MonoCode :=
  .letBind 2 (.app `LeanSVM.rawLoadU64 [.var 0, .var 1])
    (.cases 2 [(0, [3, 4],
      .letBind 5 (.atom (.lit (.uint64 8)))
        (.letBind 6 (.app `UInt64.add [.var 0, .var 5])
          (.letBind 7 (.app `LeanSVM.Input.skipAccounts [.var 6, .var 3, .var 4])
            (.cases 7 [(0, [8, 9], dispatchResume), (1, [10, 11], .ret 10)] none))))] none)

def governanceSource : MonoProgram :=
  ⟨`governanceEntry, [
    ⟨`governanceEntry, [0], .letBind 1
      (.app `Percolator.GovernanceModule.dispatch [.var 0, .erased]) (.ret 1)⟩,
    ⟨`Percolator.GovernanceModule.dispatch, [0, 1], governanceCode⟩,
    ⟨`LeanSVM.Input.skipAccounts, [0, 1, 2], skipCode⟩,
    ⟨`advance, [0, 1], advanceCode⟩]⟩

def governanceTarget : Program := LowerTraceRegression.governanceTarget

open Lean Elab Term in
elab "governance_step95_evidence" : term => do
  match LowerTrace.emitRaw governanceSource.entry governanceTarget governanceSource [] with
  | .error msg => throwError "Governance Step 95 replay: {msg}"
  | .ok ev => return toExpr ev

def governanceEvidence : LowerEvidence := governance_step95_evidence

theorem governance_replay :
    LowerTrace.emitRaw governanceSource.entry governanceTarget governanceSource [] =
      .ok governanceEvidence := by
  kernel_refl_before

theorem governance_abi :
    LowerABIEndToEnd.validateLowerProgramABI governanceSource [] governanceTarget
      governanceEvidence.lowerCert = true := by
  decide +kernel

/-- Change the actual constructed return to an error while retaining the caller's ok resume. -/
def failingAdvanceCode : MonoCode :=
  .letBind 2 (.atom (.lit (.uint64 8)))
    (.letBind 3 (.app `UInt64.add [.var 0, .var 2])
      (.letBind 4 (.ctor 1 [.var 3, .var 1]) (.ret 4)))

def failingSource : MonoProgram :=
  { governanceSource with decls := governanceSource.decls.map fun d =>
      if d.name == `advance then { d with body := failingAdvanceCode } else d }

def errorCode : MonoCode → MonoCode
  | .letBind dst rhs body =>
    let rhs := match rhs with
      | .ctor 0 args => MonoRhs.ctor 1 args
      | other => other
    .letBind dst rhs (errorCode body)
  | other => other

def errorReturn (n : LowerNode) : LowerNode :=
  if n.irLoc.helperLabel? == some "fn_2_" then
    { n with
      srcCode := errorCode n.srcCode
      varMap := n.varMap.map fun q =>
        if q.1 == 4 then (4, .ctorTag 1 [.reg 2, .erased]) else q }
  else n

def failingCertificate : LowerCert :=
  { governanceEvidence.lowerCert with nodes := governanceEvidence.lowerCert.nodes.map errorReturn }

theorem error_return_cannot_be_scalarized :
    failingCertificate.nodes.toList.any (fun n =>
      n.irLoc.helperLabel? == some "fn_2_" && n.srcCode == .ret 4 &&
        !LowerABIEndToEnd.checkScalarizedOkReturn
          ⟨failingSource, [], governanceTarget, failingCertificate⟩ n) = true ∧
    LowerABIEndToEnd.validateLowerProgramABI failingSource [] governanceTarget failingCertificate = false := by
  decide +kernel

end Step95

namespace Step95b

/-- Mutate only the join's argument order or its zero-tag branch destinations. -/
def mutateTarget (swapArgs swapBranches : Bool) : Program :=
  { evilTarget with helpers := evilTarget.helpers.map fun f =>
    { f with blocks := f.blocks.map fun b =>
      if b.id == 4 && swapArgs then { b with term := .jmp 2 #[5, 30] }
      else if b.id == 2 && swapBranches then { b with term := .brCmpImm .eq 7 0 11 #[] 10 #[] }
      else b } }

def swappedRepCert : LowerCert :=
  { evilReplayEvidence.lowerCert with nodes := evilReplayEvidence.lowerCert.nodes.map fun n =>
    { n with varMap := n.varMap.map fun (v, rep) =>
      (v, match rep with
        | .joinedStep tag payload => .joinedStep payload tag
        | other => other) } }

/-- The actual replay includes both independently checked dynamic rules. -/
theorem joined_rules_present :
    let ctx : LowerCtx := ⟨evilSource, [], evilTarget, evilReplayEvidence.lowerCert⟩
    ctx.cert.nodes.toList.any (fun n =>
      LowerInline.checkJoinedStepReturn ctx {n with kont := .direct n.kont.site} &&
      LowerABIEndToEnd.InlineLift.checkJoinedStepReturn ctx {n with kont := .direct n.kont.site}) = true ∧
    ctx.cert.nodes.toList.any (fun n => LowerControl.checkJoinedStepCases ctx n) = true := by
  decide +kernel

/-- Exercise the error constructor at the same two-register loop exit. -/
def errorJoinTarget : Program :=
  { evilTarget with helpers := evilTarget.helpers.map fun f =>
    { f with blocks := f.blocks.map fun b =>
      if b.id == 4 then { b with stmts := #[.constImm 30 1] } else b } }

def errorJoinNode (n : LowerNode) : LowerNode :=
  { n with
    kont := .direct n.kont.site
    varMap := n.varMap.map fun (v, rep) =>
      (v, match rep with
        | .ctorTag 0 [.reg payload, .erased] => .ctorTag 1 [.reg payload, .erased]
        | other => other) }

theorem joined_error_return_checked :
    let ctx : LowerCtx := ⟨evilSource, [], errorJoinTarget, evilReplayEvidence.lowerCert⟩
    ctx.cert.nodes.toList.any (fun n =>
      LowerInline.checkJoinedStepReturn ctx (errorJoinNode n) &&
      LowerABIEndToEnd.InlineLift.checkJoinedStepReturn ctx (errorJoinNode n)) = true := by
  decide +kernel

theorem swapped_join_arguments_rejected :
    LowerABIEndToEnd.validateLowerProgramABI evilSource [] (mutateTarget true false)
      evilReplayEvidence.lowerCert = false := by
  decide +kernel

theorem swapped_join_representation_rejected :
    LowerABIEndToEnd.validateLowerProgramABI evilSource [] evilTarget swappedRepCert = false := by
  decide +kernel

theorem swapped_ok_err_branches_rejected :
    LowerABIEndToEnd.validateLowerProgramABI evilSource [] (mutateTarget false true)
      evilReplayEvidence.lowerCert = false := by
  decide +kernel

/-- Distinct ok/err arm results distinguish valid and swapped targets even after fresh replay. -/
def distinctLoaded : MonoCode :=
  .letBind 5 (.atom (.lit (.uint64 8)))
    (.letBind 6 (.app `UInt64.add [.var 0, .var 5])
      (.letBind 7 (.app `LeanSVM.Input.skipAccounts [.var 6, .var 3, .var 4])
        (.cases 7 [
          (0, [8, 9], .ret 8),
          (1, [10, 11], .letBind 12 (.atom (.lit (.uint64 1))) (.ret 12))] none)))

def distinctBranchSource : MonoProgram :=
  ⟨`evilEntry, [
    ⟨`evilEntry, [0], .letBind 1
      (.app `Percolator.EvilMatcher.handleEvil [.var 0, .erased]) (.ret 1)⟩,
    ⟨`Percolator.EvilMatcher.handleEvil, [0, 1],
      .letBind 2 (.app `LeanSVM.rawLoadU64 [.var 0, .var 1])
        (.cases 2 [(0, [3, 4], distinctLoaded)] none)⟩,
    ⟨`LeanSVM.Input.skipAccounts, [0, 1, 2], skipCode⟩]⟩

def distinctBranchTarget (swapBranches : Bool) : Program :=
  let base := if swapBranches then mutateTarget false true else evilTarget
  { base with helpers := base.helpers.map fun f =>
    { f with blocks := f.blocks.map fun b =>
      if b.id == 11 then { b with stmts := #[.constImm 31 1], term := .ret 31 } else b } }

open Lean Meta Elab Term in
elab "distinct_ok_evidence" : term => do
  match LowerTrace.emitRaw distinctBranchSource.entry (distinctBranchTarget false)
      distinctBranchSource [] with
  | .error msg => throwError "distinct ok replay: {msg}"
  | .ok ev => return toExpr ev

open Lean Meta Elab Term in
elab "distinct_swapped_evidence" : term => do
  match LowerTrace.emitRaw distinctBranchSource.entry (distinctBranchTarget true)
      distinctBranchSource [] with
  | .error msg => throwError "distinct swapped replay: {msg}"
  | .ok ev => return toExpr ev

def distinctOkEvidence : LowerEvidence := distinct_ok_evidence
def distinctSwappedEvidence : LowerEvidence := distinct_swapped_evidence

theorem distinct_branches_fresh_replay_discriminates :
    LowerTrace.emitRaw distinctBranchSource.entry (distinctBranchTarget false)
      distinctBranchSource [] = .ok distinctOkEvidence ∧
    LowerABIEndToEnd.validateLowerProgramABI distinctBranchSource [] (distinctBranchTarget false)
      distinctOkEvidence.lowerCert = true ∧
    LowerTrace.emitRaw distinctBranchSource.entry (distinctBranchTarget true)
      distinctBranchSource [] = .ok distinctSwappedEvidence ∧
    LowerABIEndToEnd.validateLowerProgramABI distinctBranchSource [] (distinctBranchTarget true)
      distinctSwappedEvidence.lowerCert = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · kernel_refl_before
  · decide +kernel
  · kernel_refl_before
  · decide +kernel

end Step95b

namespace Step96

open LowerStackAlloc

/-- Isolate the allocation prefix of the existing clock example, retaining its projection. -/
def allocationSource : MonoProgram :=
  ⟨`clock, [⟨`clock, [0], .letBind 1
    (.app `LeanSVM.rawStackAlloc [.lit (.uint64 40), .erased])
      (.letBind 2 (.proj 0 1) (.ret 2))⟩]⟩

def allocationTarget : Program :=
  { witnessProgram with entry := { witnessFunc with
      params := #[0]
      blocks := #[{ id := 0, stmts := #[.stackAddr 1 (-40)], term := .ret 1 }] } }

open Lean Meta Elab Term in
elab "allocation_prefix_evidence" : term => do
  match LowerTrace.emitRaw allocationSource.entry allocationTarget allocationSource witnessRodata with
  | .error msg => throwError "allocation prefix replay: {msg}"
  | .ok ev => return toExpr ev

def allocationEvidence : LowerEvidence := allocation_prefix_evidence

theorem allocation_emitRaw :
    LowerTrace.emitRaw allocationSource.entry allocationTarget allocationSource witnessRodata =
      .ok allocationEvidence := by
  kernel_refl_before

theorem clock_allocation_syntax_accepted :
    LowerABIEndToEnd.validateLowerNodeABI clockAllocCtx clockAllocNode = true := by
  decide

/-- The exact-host composition remains closed until a cursor-aware composition is provided. -/
theorem clock_allocation_needs_cursor_composition :
    LowerABIEndToEnd.checkABICore clockAllocCtx clockAllocNode = false := by
  decide

theorem allocation_wrong_address_replay_rejected :
    LowerTrace.emitRaw allocationSource.entry (clockAllocMutate #[.stackAddr 1 (-48)]).target
      allocationSource witnessRodata = .error "replay stack allocation rejected" := by
  kernel_refl_before

theorem allocation_overlapping_replay_rejected :
    LowerTrace.emitRaw allocationSource.entry
      (clockAllocMutate #[.stackAddr 1 (-40), .storeStackImm .b8 (-8) 0]).target
      allocationSource witnessRodata = .error "replay stack allocation rejected" := by
  kernel_refl_before

theorem allocation_repeated_replay_rejected :
    LowerTrace.emitRaw allocationSource.entry
      (clockAllocMutate #[.stackAddr 1 (-40), .stackAddr 1 (-40)]).target
      allocationSource witnessRodata = .error "replay stack allocation rejected" := by
  kernel_refl_before

def wrongSizeSource : MonoProgram :=
  { allocationSource with decls := allocationSource.decls.map fun d =>
    { d with body := match d.body with
      | .letBind dst _ body =>
        .letBind dst (.app `LeanSVM.rawStackAlloc [.lit (.uint64 32), .erased]) body
      | code => code } }

theorem allocation_wrong_size_replay_rejected :
    LowerTrace.emitRaw wrongSizeSource.entry allocationTarget wrongSizeSource witnessRodata =
      .error "replay stack allocation rejected" := by
  kernel_refl_before

end Step96

namespace Step96b

open LowerStackAlloc

/-- The complete 40-byte clock fixture uses the production unary entry ABI. -/
def clockTarget : Program :=
  { witnessProgram with entry := { witnessFunc with params := #[0] } }

open Lean Elab Term in
elab "clock_cursor_evidence" : term => do
  match LowerTrace.emitRaw witnessMonoProgram.entry clockTarget witnessMonoProgram witnessRodata with
  | .error msg => throwError "clock cursor replay: {msg}"
  | .ok ev => return toExpr ev

def clockEvidence : LowerEvidence := clock_cursor_evidence

theorem clock_emitRaw :
    LowerTrace.emitRaw witnessMonoProgram.entry clockTarget witnessMonoProgram witnessRodata =
      .ok clockEvidence := by
  kernel_refl_before

/-- Select cursor observations explicitly. The legacy exact-host checker keeps its default. -/
theorem clock_whole_program_accepted :
    LowerABIEndToEnd.validateLowerProgramABI witnessMonoProgram witnessRodata clockTarget
      clockEvidence.lowerCert .allocationCursor = true := by
  kernel_refl_before

theorem clock_allocation_cursor_core_accepted :
    LowerABIEndToEnd.checkABICore clockAllocCtx clockAllocNode .allocationCursor = true := by
  decide

/-- Mutating the allocation instruction invalidates the complete checked certificate. -/
theorem clock_wrong_offset_rejected :
    LowerABIEndToEnd.validateLowerProgramABI witnessMonoProgram witnessRodata
      { clockTarget with entry := { clockTarget.entry with blocks := #[{
        id := 0
        stmts := #[.stackAddr 1 (-48), .syscall (some 2) "sol_get_clock_sysvar" #[1],
          .load .b8 3 1 0, .load .b8 4 1 32]
        term := .ret 4 }] } } clockEvidence.lowerCert .allocationCursor = false := by
  kernel_refl_before

theorem clock_wrong_timestamp_offset_rejected :
    LowerABIEndToEnd.validateLowerProgramABI witnessMonoProgram witnessRodata
      { clockTarget with entry := { clockTarget.entry with blocks := #[{
        id := 0
        stmts := #[.stackAddr 1 (-40), .syscall (some 2) "sol_get_clock_sysvar" #[1],
          .load .b8 3 1 0, .load .b8 4 1 24]
        term := .ret 4 }] } } clockEvidence.lowerCert .allocationCursor = false := by
  kernel_refl_before

/-- Keep the real clock suffix when mutating its allocation prefix. -/
def clockMutate (allocStmts : Array Stmt) : Program :=
  { clockTarget with entry := { clockTarget.entry with blocks := #[{
    id := 0
    stmts := allocStmts ++ #[.syscall (some 2) "sol_get_clock_sysvar" #[1],
      .load .b8 3 1 0, .load .b8 4 1 32]
    term := .ret 4 }] } }

theorem clock_cursor_negative_mutations :
    LowerABIEndToEnd.validateLowerProgramABI witnessMonoProgram witnessRodata
      (clockMutate #[.stackAddr 1 (-40), .storeStackImm .b8 (-8) 0])
      clockEvidence.lowerCert .allocationCursor = false ∧
    LowerABIEndToEnd.validateLowerProgramABI witnessMonoProgram witnessRodata
      (clockMutate #[.stackAddr 1 (-40), .stackAddr 1 (-40)])
      clockEvidence.lowerCert .allocationCursor = false ∧
    LowerABIEndToEnd.validateLowerProgramABI witnessMonoProgram witnessRodata
      (clockMutate #[.stackAddr 0 (-40)]) clockEvidence.lowerCert .allocationCursor = false ∧
    LowerABIEndToEnd.checkABICore clockAllocCtx
      { clockAllocNode with srcCode := match witnessMonoBody with
        | .letBind dst _ body =>
          .letBind dst (.app `LeanSVM.rawStackAlloc [.lit (.uint64 32), .erased]) body
        | code => code } .allocationCursor = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals kernel_refl_before

end Step96b

open LowerSemantics LowerObservation CompileProofs

/-- Real log64 calls preserve the explicit cursor relation. The framing theorem is
applied to each operational host, retaining all five syscall-visible argument words. -/
theorem log64_preserves_allocation_cursor (cursor : AllocationCursor) (mc : MonoMach)
    (ic : IRCursor) (hr : cursor.Rel mc ic) (a b c d e : UInt64) :
    let sourceHost := LowerSyscallFraming.logHost mc.host a b c d e
    let host := LowerSyscallFraming.logHost ic.env a b c d e
    solanaSyscallSem.call "sol_log_64_" (a, b, c, d, e) mc.mem mc.host =
      some (0, mc.mem, sourceHost) ∧
    solanaSyscallSem.call "sol_log_64_" (a, b, c, d, e) ic.st.mem ic.env =
      some (0, ic.st.mem, host) ∧
    cursor.Rel { mc with host := sourceHost } { ic with env := host } := by
  refine ⟨LowerSyscallFraming.log64_exact .., LowerSyscallFraming.log64_exact ..,
    hr.1, hr.2.1, hr.2.2.1, ?_⟩
  have hh := congrArg (fun h => LowerSyscallFraming.logHost h a b c d e) hr.2.2.2
  simpa only [LowerSyscallFraming.logHost] using hh


namespace Step97

/-- Unreferenced arity-compatible decoys precede the shared join, forcing the old search
    to fail on each decoy. Both source branches jump to the same real destination. -/
def sharedJoinTarget (decoys : Nat) : Program :=
  let base := LowerTrace.capturedJoinTarget
  let extras := (List.range decoys).map fun i =>
    ({ id := i + 10, params := #[2 * i + 100, 2 * i + 101], term := .ret 0 } : Block)
  { base with entry.blocks := extras.toArray ++ base.entry.blocks }

open Lean Elab Term in
elab "shared_join_evidence" : term => do
  let source := LowerTrace.capturedJoinSource
  match LowerTrace.emitRaw source.entry (sharedJoinTarget 24) source [] with
  | .error msg => throwError "generated shared join: {msg}"
  | .ok ev => return toExpr ev

def sharedJoinEvidence : LowerEvidence := shared_join_evidence

/-- Check the generated certificate against actual kernel reduction of the indexed replay. -/
theorem sharedJoin_emitRaw :
    LowerTrace.emitRaw LowerTrace.capturedJoinSource.entry (sharedJoinTarget 24)
      LowerTrace.capturedJoinSource [] = .ok sharedJoinEvidence := by
  kernel_refl_before

theorem sharedJoin_validated :
    LowerABIEndToEnd.validateLowerProgramABI LowerTrace.capturedJoinSource []
      (sharedJoinTarget 24) sharedJoinEvidence.lowerCert = true := by
  decide +kernel

open Lean Elab Term in
elab "shared_join_unpruned_evidence" : term => do
  let source := LowerTrace.capturedJoinSource
  match LowerTrace.emitRaw source.entry (sharedJoinTarget 24) source [] false with
  | .error msg => throwError "generated unpruned shared join: {msg}"
  | .ok ev => return toExpr ev

def sharedJoinUnprunedEvidence : LowerEvidence := shared_join_unpruned_evidence

/-- Execute all 24 failed decoys and check that rollback preserves the exact certificate. -/
theorem sharedJoin_rollback :
    LowerTrace.emitRaw LowerTrace.capturedJoinSource.entry (sharedJoinTarget 24)
      LowerTrace.capturedJoinSource [] false = .ok sharedJoinUnprunedEvidence ∧
    sharedJoinUnprunedEvidence.lowerCert = LowerTrace.capturedJoinCert ∧
    sharedJoinUnprunedEvidence.lowerCert = sharedJoinEvidence.lowerCert := by
  refine ⟨?_, ?_, ?_⟩
  all_goals kernel_refl_before

/-- The only jump is discarded by the known constructor, leaving no incoming IR join edge. -/
def deadArmJoinSource : MonoProgram :=
  let done := MonoCode.letBind 3 (.ctor 0 []) (.ret 3)
  ⟨`deadArmJoin, [⟨`deadArmJoin, [0],
    .letBind 1 (.ctor 0 [])
      (.jp 10 [2] done (.cases 1 [(0, [], done), (1, [], .jmp 10 [.var 0])] none))⟩]⟩

def deadArmJoinTarget : Program :=
  { entry := { name := "deadArmJoin", params := #[0], isEntry := true, blocks := #[
      { id := 0, stmts := #[.constImm 3 0], term := .ret 3 },
      { id := 1, params := #[2], stmts := #[.constImm 4 0], term := .ret 4 }] }
    rodata := ByteArray.empty }

open Lean Elab Term in
elab "dead_arm_join_evidence" : term => do
  match LowerTrace.emitRaw deadArmJoinSource.entry deadArmJoinTarget deadArmJoinSource [] with
  | .error msg => throwError "generated dead-arm join: {msg}"
  | .ok ev => return toExpr ev

def deadArmJoinEvidence : LowerEvidence := dead_arm_join_evidence

theorem deadArmJoin_emitRaw :
    LowerTrace.emitRaw deadArmJoinSource.entry deadArmJoinTarget deadArmJoinSource [] =
      .ok deadArmJoinEvidence := by
  kernel_refl_before

theorem deadArmJoin_validated :
    LowerABIEndToEnd.validateLowerProgramABI deadArmJoinSource [] deadArmJoinTarget
      deadArmJoinEvidence.lowerCert = true := by
  decide +kernel

/-- Counts come from executing both search strategies, including their failed speculative replays. -/
theorem sharedJoin_fewer_attempts :
    LowerTrace.joinSearchAttempts LowerTrace.capturedJoinSource.entry (sharedJoinTarget 24)
      LowerTrace.capturedJoinSource true = .ok 1 ∧
    LowerTrace.joinSearchAttempts LowerTrace.capturedJoinSource.entry (sharedJoinTarget 24)
      LowerTrace.capturedJoinSource false = .ok 25 ∧
    1 < 25 := by
  refine ⟨?_, ?_, by decide⟩
  all_goals kernel_refl_before

/-- Noncanonical complete lists retain acceptance, while missing edges still fail. -/
theorem returnCoverage_fallback :
    LowerHelpers.canonicalReturnCoverage 3 [2, 0, 1, 2] = true ∧
    LowerHelpers.canonicalReturnCoverage 3 [0, 2] = false ∧
    LowerHelpers.canonicalReturnCoverage 0 [] = true := by
  decide +kernel

end Step97


namespace Step98a

/-- Both inline paths construct success, carrying distinct scalar payloads and erased state. -/
def returning (dst : MonoVar) (value : UInt64) : MonoCode :=
  .letBind dst (.atom (.lit (.uint64 value)))
    (.letBind (dst + 1) (.ctor 0 [.var dst, .var 1]) (.ret (dst + 1)))

def source : MonoProgram :=
  ⟨`foldedEntry, [
    ⟨`foldedEntry, [0],
      .letBind 2 (.app `foldedHelper [.var 0, .erased])
        (.cases 2 [(0, [3, 4], .ret 3), (1, [5, 6], .ret 5)] none)⟩,
    ⟨`foldedHelper, [0, 1], .cases 0 [(0, [], returning 17 42)] (some (returning 26 43))⟩]⟩

/-- Production bb6/bb7 → bb5 → bb8, with the tag test already folded to an unconditional jump. -/
def target : Program :=
  { entry := { name := "foldedEntry", params := #[0], isEntry := true, blocks := #[
      { id := 0, term := .brCmpImm .eq 0 0 6 #[] 7 #[] },
      { id := 6, stmts := #[.constImm 17 42, .constImm 18 0], term := .jmp 5 #[18, 17] },
      { id := 7, stmts := #[.constImm 26 43, .constImm 27 0], term := .jmp 5 #[27, 26] },
      { id := 5, params := #[11, 12], stmts := #[], term := .jmp 8 #[] },
      { id := 8, term := .ret 12 },
      { id := 9, stmts := #[.constImm 30 99], term := .ret 30 }] }
    rodata := ByteArray.empty }

open Lean Elab Term in
elab "step98a_evidence" : term => do
  match LowerTrace.emitRaw source.entry target source [] with
  | .error msg => throwError "folded joined SvmStep replay: {msg}"
  | .ok ev => return toExpr ev

def evidence : LowerEvidence := step98a_evidence

theorem folded_emitRaw :
    LowerTrace.emitRaw source.entry target source [] = .ok evidence := by
  kernel_refl_before

theorem folded_validated :
    LowerABIEndToEnd.validateLowerProgramABI source [] target evidence.lowerCert = true := by
  decide +kernel

/-- Check that replay used both the new static case rule and both exact constructor-return edges. -/
theorem folded_rules_present :
    let ctx : LowerCtx := ⟨source, [], target, evidence.lowerCert⟩
    ctx.cert.nodes.toList.any (LowerControl.checkFoldedJoinedStepCases ctx) = true ∧
    (ctx.cert.nodes.toList.filter (fun n => LowerInline.checkJoinedStepReturn ctx n &&
      LowerABIEndToEnd.InlineLift.checkJoinedStepReturn ctx n)).length = 2 := by
  decide +kernel

def mismatchedTag : Program :=
  { target with entry.blocks := target.entry.blocks.map fun b =>
    if b.id == 7 then { b with stmts := #[.constImm 26 43, .constImm 27 1] } else b }

def wrongTarget : Program :=
  { target with entry.blocks := target.entry.blocks.map fun b =>
    if b.id == 5 then { b with term := .jmp 9 #[] } else b }

theorem mismatched_tag_rejected :
    LowerABIEndToEnd.validateLowerProgramABI source [] mismatchedTag evidence.lowerCert = false := by
  decide +kernel

theorem wrong_target_rejected :
    LowerABIEndToEnd.validateLowerProgramABI source [] wrongTarget evidence.lowerCert = false := by
  decide +kernel

end Step98a


namespace Step98b

def result (value : UInt64) : MonoCode :=
  .letBind 1 (.atom (.lit (.uint64 value))) (.ret 1)

def neBranchSource : MonoProgram :=
  ⟨`neBranch, [⟨`neBranch, [0], .cases 0 [(0, [], result 10)] (some (result 99))⟩]⟩

def neBranchTarget : Program :=
  { entry := { name := "neBranch", params := #[0], isEntry := true, blocks := #[
      { id := 0, term := .brCmpImm .ne 0 0 2 #[] 1 #[] },
      { id := 1, stmts := #[.constImm 1 10], term := .ret 1 },
      { id := 2, stmts := #[.constImm 2 99], term := .ret 2 } ] }
    rodata := ByteArray.empty }

open Lean Elab Term in
elab "step98b_neBranch_evidence" : term => do
  match LowerTrace.emitRaw neBranchSource.entry neBranchTarget neBranchSource [] with
  | .error msg => throwError "Step98b neBranch: {msg}"
  | .ok ev => return toExpr ev

def neBranchEvidence : LowerEvidence := step98b_neBranch_evidence

theorem neBranch_emitRaw :
    LowerTrace.emitRaw neBranchSource.entry neBranchTarget neBranchSource [] =
      .ok neBranchEvidence := by
  kernel_refl_before

theorem neBranch_validated :
    LowerABIEndToEnd.validateLowerProgramABI neBranchSource [] neBranchTarget
      neBranchEvidence.lowerCert = true := by
  decide +kernel

def switchDefaultSource : MonoProgram :=
  ⟨`switchDefault, [⟨`switchDefault, [0],
    .cases 0 [(0, [], result 10), (2, [], result 20), (7, [], result 30), (9, [], result 40)]
      (some (result 99))⟩]⟩

def switchDefaultTarget : Program :=
  { entry := { name := "switchDefault", params := #[0], isEntry := true, blocks := #[
      { id := 0, term := .brCmpImm .eq 0 0 1 #[] 2 #[] },
      { id := 1, stmts := #[.constImm 1 10], term := .ret 1 },
      { id := 2, term := .brCmpImm .eq 0 2 3 #[] 4 #[] },
      { id := 3, stmts := #[.constImm 3 20], term := .ret 3 },
      { id := 4, term := .brCmpImm .eq 0 7 5 #[] 6 #[] },
      { id := 5, stmts := #[.constImm 5 30], term := .ret 5 },
      { id := 6, term := .brCmpImm .eq 0 9 7 #[] 8 #[] },
      { id := 7, stmts := #[.constImm 7 40], term := .ret 7 },
      { id := 8, stmts := #[.constImm 8 99], term := .ret 8 } ] }
    rodata := ByteArray.empty }

open Lean Elab Term in
elab "step98b_switchDefault_evidence" : term => do
  match LowerTrace.emitRaw switchDefaultSource.entry switchDefaultTarget switchDefaultSource [] with
  | .error msg => throwError "Step98b switchDefault: {msg}"
  | .ok ev => return toExpr ev

def switchDefaultEvidence : LowerEvidence := step98b_switchDefault_evidence

theorem switchDefault_emitRaw :
    LowerTrace.emitRaw switchDefaultSource.entry switchDefaultTarget switchDefaultSource [] =
      .ok switchDefaultEvidence := by
  kernel_refl_before

theorem switchDefault_validated :
    LowerABIEndToEnd.validateLowerProgramABI switchDefaultSource [] switchDefaultTarget
      switchDefaultEvidence.lowerCert = true := by
  decide +kernel

def switchExhaustiveSource : MonoProgram :=
  ⟨`switchExhaustive, [⟨`switchExhaustive, [0],
    .cases 0 [(0, [], result 10), (2, [], result 20), (7, [], result 30)] none⟩]⟩

def switchExhaustiveTarget : Program :=
  { entry := { name := "switchExhaustive", params := #[0], isEntry := true, blocks := #[
      { id := 0, term := .brCmpImm .eq 0 0 1 #[] 2 #[] },
      { id := 1, stmts := #[.constImm 1 10], term := .ret 1 },
      { id := 2, term := .brCmpImm .eq 0 2 3 #[] 4 #[] },
      { id := 3, stmts := #[.constImm 3 20], term := .ret 3 },
      { id := 4, stmts := #[.constImm 4 30], term := .ret 4 } ] }
    rodata := ByteArray.empty }

open Lean Elab Term in
elab "step98b_switchExhaustive_evidence" : term => do
  match LowerTrace.emitRaw switchExhaustiveSource.entry switchExhaustiveTarget switchExhaustiveSource [] with
  | .error msg => throwError "Step98b switchExhaustive: {msg}"
  | .ok ev => return toExpr ev

def switchExhaustiveEvidence : LowerEvidence := step98b_switchExhaustive_evidence

theorem switchExhaustive_emitRaw :
    LowerTrace.emitRaw switchExhaustiveSource.entry switchExhaustiveTarget switchExhaustiveSource [] =
      .ok switchExhaustiveEvidence := by
  kernel_refl_before

theorem switchExhaustive_validated :
    LowerABIEndToEnd.validateLowerProgramABI switchExhaustiveSource [] switchExhaustiveTarget
      switchExhaustiveEvidence.lowerCert = true := by
  decide +kernel

def wrongImmediate : Program :=
  { switchDefaultTarget with entry.blocks := switchDefaultTarget.entry.blocks.map fun b =>
    if b.id == 2 then { b with term := .brCmpImm .eq 0 7 3 #[] 4 #[] } else b }

def nonemptyIntermediate : Program :=
  { switchDefaultTarget with entry.blocks := switchDefaultTarget.entry.blocks.map fun b =>
    if b.id == 2 then { b with stmts := #[.constImm 50 2] } else b }

def wrongDefault : Program :=
  { switchDefaultTarget with entry.blocks := switchDefaultTarget.entry.blocks.map fun b =>
    if b.id == 6 then { b with term := .brCmpImm .eq 0 9 7 #[] 1 #[] } else b }

def wrongNeDestinations : Program :=
  { neBranchTarget with entry.blocks := neBranchTarget.entry.blocks.map fun b =>
    if b.id == 0 then { b with term := .brCmpImm .ne 0 0 1 #[] 2 #[] } else b }

theorem wrongImmediate_rejected :
    LowerABIEndToEnd.validateLowerProgramABI switchDefaultSource [] wrongImmediate
      switchDefaultEvidence.lowerCert = false := by
  decide +kernel

theorem nonemptyIntermediate_rejected :
    LowerABIEndToEnd.validateLowerProgramABI switchDefaultSource [] nonemptyIntermediate
      switchDefaultEvidence.lowerCert = false := by
  decide +kernel

theorem wrongDefault_rejected :
    LowerABIEndToEnd.validateLowerProgramABI switchDefaultSource [] wrongDefault
      switchDefaultEvidence.lowerCert = false := by
  decide +kernel

theorem wrongNeDestinations_rejected :
    LowerABIEndToEnd.validateLowerProgramABI neBranchSource [] wrongNeDestinations
      neBranchEvidence.lowerCert = false := by
  decide +kernel

/-- The same dispatch certificates also pass the cursor observation policy. -/
theorem cursor_validated :
    LowerABIEndToEnd.validateLowerProgramABI neBranchSource [] neBranchTarget
      neBranchEvidence.lowerCert .allocationCursor = true ∧
    LowerABIEndToEnd.validateLowerProgramABI switchDefaultSource [] switchDefaultTarget
      switchDefaultEvidence.lowerCert .allocationCursor = true ∧
    LowerABIEndToEnd.validateLowerProgramABI switchExhaustiveSource [] switchExhaustiveTarget
      switchExhaustiveEvidence.lowerCert .allocationCursor = true := by
  decide +kernel

/-- Each mutation remains a valid CFG, so rejection exercises the lowering certificate. -/
theorem negative_targets_cfg :
    checkProgramCFG wrongImmediate = true ∧ checkProgramCFG nonemptyIntermediate = true ∧
    checkProgramCFG wrongDefault = true ∧ checkProgramCFG wrongNeDestinations = true := by
  decide +kernel

/-- Dispatch replay retains every real arm under one source control node. -/
theorem switch_control_coverage :
    switchDefaultEvidence.lowerCert.nodes.toList.countP (fun n => n.rule == .control) = 1 ∧
    (switchDefaultEvidence.lowerCert.nodes[0]?.map (fun n => n.succs.length)) = some 5 ∧
    switchExhaustiveEvidence.lowerCert.nodes.toList.countP (fun n => n.rule == .control) = 1 ∧
    (switchExhaustiveEvidence.lowerCert.nodes[0]?.map (fun n => n.succs.length)) = some 3 := by
  decide +kernel


end Step98b


namespace Step98c

/-- The middle binder is erased, while the two live binders retain their source order. -/
def jump (bad : Bool := false) : MonoCode :=
  .jmp 10 [.var 0, if bad then .var 0 else .erased, .var 1]

def joinBody : MonoCode :=
  .letBind 4 (.app ``UInt64.add [.var 2, .var 3])
    (.letBind 5 (.app ``UInt64.add [.var 0, .var 4])
      (.letBind 6 (.ctor 0 []) (.ret 6)))

def source (bad : Bool := false) : MonoProgram :=
  ⟨`erasedJoin, [⟨`erasedJoin, [0],
    .letBind 1 (.atom (.lit (.uint64 7)))
      (.jp 10 [2, 9, 3] joinBody
        (.cases 0 [(0, [], jump bad), (1, [], jump bad)] none))⟩]⟩

/-- Two distinct incoming blocks carry only the two live arguments. The body captures register 0. -/
def target : Program :=
  { entry := { name := "erasedJoin", params := #[0], isEntry := true, blocks := #[
      { id := 0, stmts := #[.constImm 1 7], term := .br 0 1 #[] 3 #[] },
      { id := 1, term := .jmp 2 #[0, 1] },
      { id := 2, params := #[2, 3], stmts := #[
          .binOp .add64 4 2 3, .binOp .add64 5 0 4, .constImm 6 0], term := .ret 6 },
      { id := 3, term := .jmp 2 #[0, 1] }] }
    rodata := ByteArray.empty }

open Lean Elab Term in
elab "step98c_erased_evidence" : term => do
  match LowerTrace.emitRaw (source false).entry target (source false) [] with
  | .error msg => throwError "Step98c erased join: {msg}"
  | .ok ev => return toExpr ev

def evidence : LowerEvidence := step98c_erased_evidence

theorem erased_emitRaw :
    LowerTrace.emitRaw (source false).entry target (source false) [] = .ok evidence := by
  kernel_refl_before

theorem erased_validated :
    LowerABIEndToEnd.validateLowerProgramABI (source false) [] target evidence.lowerCert = true := by
  decide +kernel

theorem erased_cursor_validated :
    LowerABIEndToEnd.validateLowerProgramABI (source false) [] target evidence.lowerCert
      .allocationCursor = true := by
  decide +kernel

/-- Freeze the source-order entry map, including the captured entry pointer. -/
theorem erased_entry_order :
    evidence.lowerCert.nodes.toList.any (fun n =>
      n.varMap.take 3 == [(2, .reg 2), (9, .erased), (3, .reg 3)] &&
      n.varMap.lookup? 0 == some (.reg 0)) = true := by
  decide +kernel

/-- Rewrite the source and every certificate suffix together, isolating the erased argument check. -/
def liveErasedArg : Nat → MonoCode → MonoCode
  | 0, code => code
  | fuel + 1, .letBind dst rhs body => .letBind dst rhs (liveErasedArg fuel body)
  | fuel + 1, .jp j ps jb body => .jp j ps (liveErasedArg fuel jb) (liveErasedArg fuel body)
  | fuel + 1, .cases discr alts dflt =>
    .cases discr (alts.map fun (tag, ps, body) => (tag, ps, liveErasedArg fuel body))
      (dflt.map (liveErasedArg fuel))
  | _ + 1, .jmp 10 _ => jump true
  | _ + 1, code => code

def badErasedCert : LowerCert :=
  { evidence.lowerCert with nodes := evidence.lowerCert.nodes.map fun n =>
      { n with srcCode := liveErasedArg 16 n.srcCode } }

theorem live_erased_argument_rejected :
    LowerABIEndToEnd.validateLowerProgramABI (source true) [] target badErasedCert = false := by
  decide +kernel

def swappedTarget : Program :=
  { target with entry.blocks := target.entry.blocks.map fun b =>
      if b.id == 3 then { b with term := .jmp 2 #[1, 0] } else b }

theorem swapped_live_arguments_rejected :
    LowerABIEndToEnd.validateLowerProgramABI (source false) [] swappedTarget evidence.lowerCert = false := by
  decide +kernel

theorem negative_targets_cfg :
    checkProgramCFG target = true ∧ checkProgramCFG swappedTarget = true := by
  decide +kernel

/-- Candidate rejection preserves the actual jump-check failure for diagnostics. -/
theorem swapped_diagnostic :
    LowerTrace.emitRaw (source false).entry swappedTarget (source false) [] =
      .error "replay join block 2: replay jump rejected" := by
  kernel_refl_before

/-- The original diagnostic remains appropriate when no block has a compatible arity. -/
theorem empty_candidates_diagnostic :
    LowerTrace.emitRaw (source false).entry
      { target with entry.blocks := target.entry.blocks.map fun b => { b with params := #[] } }
      (source false) [] = .error "no checked replay join block" := by
  kernel_refl_before

/-- The live-to-erased mutation reaches and fails the generalized jump checker itself. -/
theorem live_erased_jump_check_rejected :
    let ctx : LowerCtx := ⟨source true, [], target, badErasedCert⟩
    badErasedCert.nodes.toList.any (fun n => match n.srcCode with
      | .jmp j args => !LowerControl.checkJmp ctx n j args
      | _ => false) = true := by
  decide +kernel

end Step98c


namespace Step98d1

open LowerRegFacts

def cseBody : MonoCode :=
  .letBind 8 (.atom (.lit (.uint64 1)))
    (.letBind 9 (.app `UInt64.sub [.var 0, .var 8]) (.ret 9))

/-- The first materialization dominates both intervening blocks and the later subtraction. -/
def cseSource : MonoProgram :=
  ⟨`cse, [⟨`cse, [0],
    .jp 10 [] (.jp 11 [] cseBody (.jmp 11 []))
      (.letBind 7 (.atom (.lit (.uint64 1))) (.jmp 10 []))⟩]⟩

def cseTarget (w : UInt64 := 1) : Program :=
  { entry := { name := "cse", params := #[0], blocks := #[
      { id := 0, stmts := #[.constImm 32 w], term := .jmp 49 #[] },
      { id := 49, term := .jmp 52 #[] },
      { id := 52, stmts := #[.binOp .sub64 33 0 32], term := .ret 33 }] }
    rodata := ByteArray.empty }

open Lean Elab Term in
elab "step98d1_cse_evidence" : term => do
  match LowerTrace.emitRaw cseSource.entry (cseTarget 1) cseSource [] with
  | .error msg => throwError "Step98d1 CSE: {msg}"
  | .ok ev => return toExpr ev

def cseEvidence : LowerEvidence := step98d1_cse_evidence

theorem cse_emitRaw :
    LowerTrace.emitRaw cseSource.entry (cseTarget 1) cseSource [] = .ok cseEvidence := by
  kernel_refl_before

theorem cse_validated :
    LowerABIEndToEnd.validateLowerProgramABI cseSource [] (cseTarget 1) cseEvidence.lowerCert = true := by
  decide +kernel

theorem cse_cursor_validated :
    LowerABIEndToEnd.validateLowerProgramABI cseSource [] (cseTarget 1) cseEvidence.lowerCert
      .allocationCursor = true := by
  decide +kernel

theorem cse_reuses_r32 :
    cseEvidence.lowerCert.nodes.toList.any (fun n =>
      n.irLoc.blockId == 52 && n.irLoc.stmtIdx == 0 && n.rule == .scalar &&
        (LowerScalar.planWithFacts false
          (atLoc (cseTarget 1) (computeRegFacts (cseTarget 1)) n.irLoc)
          n.varMap `UInt64.sub [.var 0, .var 8]).any (fun
            | (.bin64 .sub64, a, b) => a == 0 && b == 32
            | _ => false)) = true := by
  decide +kernel

def branchSource : MonoProgram :=
  ⟨`refine, [⟨`refine, [0], .cases 0
    [(0, [], .letBind 1 (.atom (.lit (.uint64 0))) (.ret 1))]
    (some (.letBind 2 (.atom (.lit (.uint64 7))) (.ret 2)))⟩]⟩

def branchTarget : Program :=
  { entry := { name := "refine", params := #[0], blocks := #[
      { id := 0, term := .brCmpImm .eq 0 0 1 #[] 2 #[] },
      { id := 1, term := .ret 0 },
      { id := 2, stmts := #[.constImm 2 7], term := .ret 2 }] }
    rodata := ByteArray.empty }

open Lean Elab Term in
elab "step98d1_branch_evidence" : term => do
  match LowerTrace.emitRaw branchSource.entry branchTarget branchSource [] with
  | .error msg => throwError "Step98d1 branch: {msg}"
  | .ok ev => return toExpr ev

def branchEvidence : LowerEvidence := step98d1_branch_evidence

theorem branch_emitRaw :
    LowerTrace.emitRaw branchSource.entry branchTarget branchSource [] = .ok branchEvidence := by
  kernel_refl_before

theorem branch_validated :
    LowerABIEndToEnd.validateLowerProgramABI branchSource [] branchTarget branchEvidence.lowerCert = true := by
  decide +kernel

theorem branch_cursor_validated :
    LowerABIEndToEnd.validateLowerProgramABI branchSource [] branchTarget branchEvidence.lowerCert
      .allocationCursor = true := by
  decide +kernel

theorem wrong_immediate_rejected :
    LowerABIEndToEnd.validateLowerProgramABI cseSource [] (cseTarget 2) cseEvidence.lowerCert = false := by
  decide +kernel

def clobbered : Program :=
  let p := cseTarget 1
  { p with entry := { p.entry with
      blocks := p.entry.blocks.set! 1
        { id := 49, stmts := #[.constImm 32 2], term := .jmp 52 #[] } } }

theorem clobbered_rejected :
    LowerABIEndToEnd.validateLowerProgramABI cseSource [] clobbered cseEvidence.lowerCert = false := by
  decide +kernel

def oneSidedJoin : Program :=
  { entry := { name := "join", params := #[0], blocks := #[
      { id := 0, term := .br 0 1 #[] 2 #[] },
      { id := 1, stmts := #[.constImm 32 1], term := .jmp 3 #[] },
      { id := 2, term := .jmp 3 #[] },
      { id := 3, term := .ret 32 }] }
    rodata := ByteArray.empty }

theorem one_sided_join_rejected :
    checkRegFacts oneSidedJoin [(("join", 3), [.eqImm 32 1])] = false := by
  decide +kernel

theorem stale_cse_facts_rejected :
    checkRegFacts (cseTarget 2) (computeRegFacts (cseTarget 1)) = false ∧
      checkRegFacts clobbered (computeRegFacts (cseTarget 1)) = false := by
  decide +kernel

/-- A loop backedge must retain the dominating constant. Candidate discovery can cross it. -/
def loopTarget : Program :=
  { entry := { name := "loopFacts", params := #[0], blocks := #[
      { id := 0, stmts := #[.constImm 32 1], term := .jmp 1 #[] },
      { id := 1, term := .br 0 1 #[] 2 #[] },
      { id := 2, term := .ret 32 }] }
    rodata := ByteArray.empty }

theorem loop_facts_validated :
    checkRegFacts loopTarget (computeRegFacts loopTarget) = true ∧
      .eqImm 32 1 ∈ atLoc loopTarget (computeRegFacts loopTarget) ⟨none, 2, 0⟩ := by
  decide +kernel

theorem reversed_branch_rejected :
    checkRegFacts branchTarget [(("refine", 2), [.eqImm 0 0])] = false := by
  decide +kernel

/-- Astra's exact replay sequence must leave b static until d consumes the third constant. -/
def delayedCopySource : MonoProgram :=
  ⟨`delayedCopy, [⟨`delayedCopy, [0],
    .letBind 1 (.atom (.lit (.uint64 1)))
      (.letBind 2 (.atom (.lit (.uint64 1)))
        (.letBind 3 (.atom (.lit (.uint64 2)))
          (.letBind 4 (.atom (.var 2))
            (.letBind 5 (.externCall "sol_set_return_data" [.var 0, .var 4]) (.ret 1)))))⟩]⟩

def delayedCopyTarget : Program :=
  { entry := { name := "delayedCopy", params := #[0], isEntry := true, blocks := #[
      { id := 0, stmts := #[.constImm 1 1, .constImm 2 2, .constImm 3 1,
          .syscall none "sol_set_return_data" #[0, 3]], term := .ret 1 }] }
    rodata := ByteArray.empty }

/-- var 8 is static in bb0, before either register holding 1 exists in bb1. -/
def staticOperandSource : MonoProgram :=
  ⟨`staticOperand, [⟨`staticOperand, [1],
    .letBind 8 (.atom (.lit (.uint64 1)))
      (.jp 10 []
        (.jp 11 [] (.letBind 9 (.app `UInt64.sub [.var 1, .var 8]) (.ret 9))
          (.letBind 7 (.atom (.lit (.uint64 1)))
            (.letBind 12 (.atom (.lit (.uint64 1))) (.jmp 11 []))))
        (.letBind 6 (.atom (.lit (.uint64 2))) (.jmp 10 [])))⟩]⟩

/-- Both r32 and r34 hold 1. Only r32 matches the emitted subtraction in bb2. -/
def staticOperandTarget : Program :=
  { entry := { name := "staticOperand", params := #[0], isEntry := true, blocks := #[
      { id := 0, stmts := #[.constImm 2 2], term := .jmp 1 #[] },
      { id := 1, stmts := #[.constImm 34 1, .constImm 32 1], term := .jmp 2 #[] },
      { id := 2, stmts := #[.binOp .sub64 33 0 32], term := .ret 33 }] }
    rodata := ByteArray.empty }

open Lean Elab Term in
elab "step98d1_round2_evidence" fixture:ident : term => do
  let (source, target) := if fixture.getId == `delayed then
      (delayedCopySource, delayedCopyTarget)
    else (staticOperandSource, staticOperandTarget)
  match LowerTrace.emitRaw source.entry target source [] with
  | .error msg => throwError "Step98d1 Round 2: {msg}"
  | .ok ev => return toExpr ev

def delayedCopyEvidence : LowerEvidence := step98d1_round2_evidence delayed
def staticOperandEvidence : LowerEvidence := step98d1_round2_evidence scalar

theorem delayed_copy_emitRaw :
    LowerTrace.emitRaw delayedCopySource.entry delayedCopyTarget delayedCopySource [] =
      .ok delayedCopyEvidence := by
  kernel_refl_before

theorem delayed_copy_validated :
    LowerABIEndToEnd.validateLowerProgramABI delayedCopySource [] delayedCopyTarget
      delayedCopyEvidence.lowerCert = true := by
  decide +kernel

theorem delayed_copy_keeps_static :
    delayedCopyEvidence.lowerCert.nodes.toList.any (fun n =>
      n.varMap.lookup? 2 == some (.constScalar 1) &&
        n.varMap.lookup? 4 == some (.reg 3)) = true := by
  decide +kernel

theorem static_operand_emitRaw :
    LowerTrace.emitRaw staticOperandSource.entry staticOperandTarget staticOperandSource [] =
      .ok staticOperandEvidence := by
  kernel_refl_before

theorem static_operand_validated :
    LowerABIEndToEnd.validateLowerProgramABI staticOperandSource [] staticOperandTarget
      staticOperandEvidence.lowerCert = true := by
  decide +kernel

theorem static_operand_cursor_validated :
    LowerABIEndToEnd.validateLowerProgramABI staticOperandSource [] staticOperandTarget
      staticOperandEvidence.lowerCert .allocationCursor = true := by
  decide +kernel

theorem static_operand_preserved :
    staticOperandEvidence.lowerCert.nodes.toList.any (fun n =>
      n.irLoc.blockId == 2 && n.rule == .scalar && n.varMap.lookup? 8 == some (.constScalar 1)) = true := by
  decide +kernel

/-- A clobbering backedge cannot establish the initial constant at the loop header. -/
def clobberingLoop : Program :=
  { entry := { name := "clobberingLoop", params := #[0], blocks := #[
      { id := 0, stmts := #[.constImm 32 1], term := .jmp 1 #[] },
      { id := 1, term := .br 0 2 #[] 3 #[] },
      { id := 2, stmts := #[.constImm 32 2], term := .jmp 1 #[] },
      { id := 3, term := .ret 32 }] }
    rodata := ByteArray.empty }

theorem clobbering_loop_rejected :
    checkRegFacts clobberingLoop
      [(("clobberingLoop", 1), [.eqImm 32 1]), (("clobberingLoop", 2), [.eqImm 32 1])] = false := by
  decide +kernel

/-- Equality follows the false branch of ne, never its true branch. -/
def neTarget : Program :=
  { branchTarget with entry := { branchTarget.entry with
      blocks := branchTarget.entry.blocks.modify 0 fun b =>
        { b with term := .brCmpImm .ne 0 0 1 #[] 2 #[] } } }

theorem ne_true_refinement_rejected :
    checkRegFacts neTarget [(("refine", 1), [.eqImm 0 0])] = false ∧
      checkRegFacts neTarget [(("refine", 2), [.eqImm 0 0])] = true := by
  decide +kernel

/-- Parallel parameters overwrite old register facts even when the old value is another argument. -/
def parallelOverwrite : Program :=
  { entry := { name := "parallelOverwrite", params := #[0], blocks := #[
      { id := 0, stmts := #[.constImm 1 1, .constImm 2 2], term := .jmp 1 #[2, 1] },
      { id := 1, params := #[1, 2], term := .ret 1 }] }
    rodata := ByteArray.empty }

theorem parallel_overwrite_rejected :
    checkRegFacts parallelOverwrite [(("parallelOverwrite", 1), [.eqImm 1 1])] = false ∧
      checkRegFacts parallelOverwrite [(("parallelOverwrite", 1), [.eqImm 1 2, .eqImm 2 1])] = true := by
  decide +kernel

/-- A caller's register is not a callee entry invariant. -/
def callerCallee : Program :=
  { entry := { name := "caller", params := #[0], isEntry := true, blocks := #[
      { id := 0, stmts := #[.constImm 32 1, .call (some 1) "callee_" #[0]], term := .ret 1 }] }
    helpers := #[{ name := "callee", labelPrefix := "callee_", params := #[0], blocks := #[
      { id := 0, term := .jmp 1 #[] }, { id := 1, term := .ret 32 }] }]
    rodata := ByteArray.empty }

theorem caller_callee_leak_rejected :
    checkRegFacts callerCallee [(("callee", 0), [.eqImm 32 1])] = false ∧
      checkRegFacts callerCallee [(("callee", 1), [.eqImm 32 1])] = false := by
  decide +kernel

/-- Literal operands use the same certified resolution as statically bound variables. -/
def literalOperandSource : MonoProgram :=
  ⟨`literalOperand, [⟨`literalOperand, [0],
    .letBind 1 (.atom (.lit (.uint64 1)))
      (.letBind 2 (.app `UInt64.sub [.var 0, .lit (.uint64 1)]) (.ret 2))⟩]⟩

def literalOperandTarget : Program :=
  { entry := { name := "literalOperand", params := #[0], isEntry := true, blocks := #[
      { id := 0, stmts := #[.constImm 32 1, .binOp .sub64 33 0 32], term := .ret 33 }] }
    rodata := ByteArray.empty }

open Lean Elab Term in
elab "step98d1_literal_evidence" : term => do
  match LowerTrace.emitRaw literalOperandSource.entry literalOperandTarget literalOperandSource [] with
  | .error msg => throwError "Step98d1 literal: {msg}"
  | .ok ev => return toExpr ev

def literalOperandEvidence : LowerEvidence := step98d1_literal_evidence

theorem literal_operand_emitRaw :
    LowerTrace.emitRaw literalOperandSource.entry literalOperandTarget literalOperandSource [] =
      .ok literalOperandEvidence := by
  kernel_refl_before

theorem literal_operand_validated :
    LowerABIEndToEnd.validateLowerProgramABI literalOperandSource [] literalOperandTarget
      literalOperandEvidence.lowerCert = true ∧
      LowerABIEndToEnd.validateLowerProgramABI literalOperandSource [] literalOperandTarget
        literalOperandEvidence.lowerCert .allocationCursor = true := by
  decide +kernel

def wrongScalarRegister : Program :=
  { staticOperandTarget with entry.blocks := staticOperandTarget.entry.blocks.modify 2 fun b =>
      { b with stmts := #[.binOp .sub64 33 0 2] } }

theorem wrong_scalar_register_rejected :
    LowerABIEndToEnd.validateLowerProgramABI staticOperandSource [] wrongScalarRegister
      staticOperandEvidence.lowerCert = false ∧
      LowerABIEndToEnd.validateLowerProgramABI staticOperandSource [] wrongScalarRegister
        staticOperandEvidence.lowerCert .allocationCursor = false := by
  decide +kernel

/-- The first reuse candidate also fails. Its nodes and memo entries must be rolled back. -/
def reuseBacktrackSource : MonoProgram :=
  ⟨`reuseBacktrack, [⟨`reuseBacktrack, [0],
    .letBind 1 (.atom (.lit (.uint64 1)))
      (.letBind 2 (.atom (.lit (.uint64 1)))
        (.letBind 3 (.atom (.lit (.uint64 1))) (.ret 3)))⟩]⟩

def reuseBacktrackTarget : Program :=
  { entry := { name := "reuseBacktrack", params := #[0], isEntry := true, blocks := #[
      { id := 0, stmts := #[.constImm 34 1, .constImm 32 1], term := .ret 32 }] }
    rodata := ByteArray.empty }

open Lean Elab Term in
elab "step98d1_backtrack_evidence" : term => do
  match LowerTrace.emitRaw reuseBacktrackSource.entry reuseBacktrackTarget reuseBacktrackSource [] with
  | .error msg => throwError "Step98d1 reuse backtrack: {msg}"
  | .ok ev => return toExpr ev

def reuseBacktrackEvidence : LowerEvidence := step98d1_backtrack_evidence

theorem reuse_backtrack_emitRaw :
    LowerTrace.emitRaw reuseBacktrackSource.entry reuseBacktrackTarget reuseBacktrackSource [] =
      .ok reuseBacktrackEvidence := by
  kernel_refl_before

theorem reuse_backtrack_validated :
    LowerABIEndToEnd.validateLowerProgramABI reuseBacktrackSource [] reuseBacktrackTarget
      reuseBacktrackEvidence.lowerCert = true ∧ reuseBacktrackEvidence.lowerCert.nodes.size = 4 := by
  decide +kernel

end Step98d1

namespace Step98d2

/-- A successful Bool result retains the erased Solana state. -/
def okBool (tag : Nat) : MonoCode :=
  .letBind 50 (.ctor tag []) (.letBind 51 (.ctor 0 [.var 50, .erased]) (.ret 51))

def result (w : UInt64) : MonoCode := .letBind 60 (.atom (.lit (.uint64 w))) (.ret 60)

def helperBody : MonoCode :=
  .cases 40 [(0, [], okBool 0)] (some
    (.letBind 41 (.atom (.lit (.uint64 0)))
      (.cases 40 [(1, [], okBool 0)] (some
        (.cases 40 [(2, [], okBool 0)] (some
          (.letBind 42 (.app `UInt64.decEq [.var 40, .var 43])
            (.letBind 51 (.ctor 0 [.var 42, .erased]) (.ret 51)))))))))

/-- The caller projects the successful payload and immediately scrutinizes its Bool value. -/
def source : MonoProgram :=
  ⟨`boolCaller, [⟨`boolCaller, [0],
    .letBind 1 (.app `pubkeyEq [.var 0, .var 0])
      (.cases 1 [(0, [2, 3], .cases 2 [(0, [], result 0), (1, [], result 1)] none)] none)⟩,
    ⟨`pubkeyEq, [40, 43], helperBody⟩]⟩

/-- Four actual return shapes: refined r4, materialized r10, reused r10, and comparison r23. -/
def target : Program :=
  { entry := { name := "boolCaller", params := #[0], blocks := #[
      { id := 0, stmts := #[.call (some 30) "fn_5_" #[0, 0]],
        term := .brCmpImm .eq 30 0 1 #[] 2 #[] },
      { id := 1, stmts := #[.constImm 31 0], term := .ret 31 },
      { id := 2, stmts := #[.constImm 32 1], term := .ret 32 }] }
    helpers := #[
      { name := "pubkeyEq", labelPrefix := "fn_5_", isEntry := false, params := #[4, 5],
        blocks := #[
        { id := 0, term := .brCmpImm .eq 4 0 1 #[] 2 #[] },
        { id := 1, term := .ret 4 },
        { id := 2, stmts := #[.constImm 10 0], term := .brCmpImm .eq 4 1 3 #[] 4 #[] },
        { id := 3, term := .ret 10 },
        { id := 4, term := .brCmpImm .eq 4 2 5 #[] 6 #[] },
        { id := 5, term := .ret 10 },
        { id := 6, stmts := #[.cmp .eq 23 4 5], term := .ret 23 }] }]
    rodata := ByteArray.empty }

open Lean Elab Term in
elab "step98d2_evidence" : term => do
  match LowerTrace.emitRaw source.entry target source [] with
  | .error msg => throwError "Step98d2 Bool helper: {msg}"
  | .ok ev => return toExpr ev

def evidence : LowerEvidence := step98d2_evidence

theorem pubkeyEq_emitRaw : LowerTrace.emitRaw source.entry target source [] = .ok evidence := by
  kernel_refl_before

theorem pubkeyEq_validated :
    LowerABIEndToEnd.validateLowerProgramABI source [] target evidence.lowerCert = true := by
  decide +kernel

theorem pubkeyEq_cursor_validated :
    LowerABIEndToEnd.validateLowerProgramABI source [] target evidence.lowerCert .allocationCursor = true := by
  decide +kernel

/-- Freeze one return mutation while retaining the other three successful return paths. -/
def mutateReturn (rep : VarRep) : LowerCert :=
  { evidence.lowerCert with nodes := evidence.lowerCert.nodes.map fun n =>
      if n.irLoc.helperLabel? == some "fn_5_" && n.irLoc.blockId == 1 && n.rule == .fallibleRet then
        { n with varMap := (51, rep) :: n.varMap.filter (fun p => p.1 != 51) }
      else n }

/-- Reach the return with exactly the tag's matching immediate, without a bit refinement. -/
def tagTwoTarget : Program :=
  { target with helpers := target.helpers.map fun f =>
      { f with blocks := f.blocks.map fun b =>
          if b.id == 0 then { b with stmts := #[.constImm 4 2], term := .jmp 1 #[] } else b } }

/-- r4 remains an unrefined input register at the return. -/
def nonbitTarget : Program :=
  { target with helpers := target.helpers.map fun f =>
      { f with blocks := f.blocks.map fun b =>
          if b.id == 0 then { b with term := .jmp 1 #[] } else b } }

theorem tag_two_rejected :
    LowerABIEndToEnd.validateLowerProgramABI source [] tagTwoTarget
      (mutateReturn (.ctorTag 0 [.ctorTag 2 [], .erased])) = false := by
  decide +kernel

theorem mixed_error_rejected :
    LowerABIEndToEnd.validateLowerProgramABI source [] target
      (mutateReturn (.ctorTag 1 [.ctorTag 0 [], .erased])) = false := by
  decide +kernel

theorem nonbit_return_rejected :
    LowerABIEndToEnd.validateLowerProgramABI source [] nonbitTarget
      (mutateReturn (.ctorTag 0 [.reg 4, .erased])) = false := by
  decide +kernel

/-- Rejection reaches the scalarized return gate itself on an actual mutated return node. -/
def returnGateRejected (p : Program) (cert : LowerCert) : Bool :=
  cert.nodes.toList.any fun n =>
    n.irLoc.helperLabel? == some "fn_5_" && n.irLoc.blockId == 1 && n.rule == .fallibleRet &&
      !LowerABIEndToEnd.checkScalarizedOkReturn ⟨source, [], p, cert⟩ n
        (LowerRegFacts.atLoc p (LowerRegFacts.computeRegFacts p) n.irLoc)

theorem negative_return_guard_facts :
    .eqImm 4 2 ∈ LowerRegFacts.atLoc tagTwoTarget (LowerRegFacts.computeRegFacts tagTwoTarget)
      ⟨some "fn_5_", 1, 0⟩ ∧
    .isBit 4 ∉ LowerRegFacts.atLoc nonbitTarget (LowerRegFacts.computeRegFacts nonbitTarget)
      ⟨some "fn_5_", 1, 0⟩ := by
  decide +kernel

theorem negative_return_gates_rejected :
    returnGateRejected tagTwoTarget (mutateReturn (.ctorTag 0 [.ctorTag 2 [], .erased])) = true ∧
    returnGateRejected target (mutateReturn (.ctorTag 1 [.ctorTag 0 [], .erased])) = true ∧
    returnGateRejected nonbitTarget (mutateReturn (.ctorTag 0 [.reg 4, .erased])) = true := by
  decide +kernel

/-- A nullary Bool binding consumes the literal immediately preceding its scalar return. -/
def literalTarget : Program :=
  { target with helpers := target.helpers.map fun f =>
      { f with blocks := f.blocks.map fun b =>
          if b.id == 3 then { b with stmts := #[.constImm 11 0], term := .ret 11 } else b } }

open Lean Elab Term in
elab "step98d2_literal_evidence" : term => do
  match LowerTrace.emitRaw source.entry literalTarget source [] with
  | .error msg => throwError "Step98d2 literal Bool: {msg}"
  | .ok ev => return toExpr ev

def literalEvidence : LowerEvidence := step98d2_literal_evidence

theorem literal_emitRaw :
    LowerTrace.emitRaw source.entry literalTarget source [] = .ok literalEvidence := by
  kernel_refl_before

theorem literal_validated :
    LowerABIEndToEnd.validateLowerProgramABI source [] literalTarget literalEvidence.lowerCert = true := by
  decide +kernel

theorem literal_return_cursor :
    literalEvidence.lowerCert.nodes.toList.any (fun n =>
      n.irLoc.helperLabel? == some "fn_5_" && n.irLoc.blockId == 3 &&
        n.irLoc.stmtIdx == 1 && n.rule == .fallibleRet) = true := by
  decide +kernel

/-- The unused constructor must leave the scalar literal's instruction for its binding. -/
def scalarAfterCtorSource : MonoProgram :=
  ⟨`scalarCaller, [⟨`scalarCaller, [0],
    .letBind 1 (.app `scalarHelper [.var 0]) (.ret 1)⟩,
    ⟨`scalarHelper, [40], .letBind 50 (.ctor 0 [])
      (.letBind 60 (.atom (.lit (.uint64 0))) (.ret 60))⟩]⟩

def scalarAfterCtorTarget : Program :=
  { entry := { name := "scalarCaller", params := #[0], isEntry := true, blocks := #[
      { id := 0, stmts := #[.call (some 30) "fn_6_" #[0]], term := .ret 30 }] }
    helpers := #[
      { name := "scalarHelper", labelPrefix := "fn_6_", isEntry := false, params := #[4], blocks := #[
        { id := 0, stmts := #[.constImm 10 0], term := .ret 10 }] }]
    rodata := ByteArray.empty }

open Lean Elab Term in
elab "step98d2_scalar_after_ctor_evidence" : term => do
  match LowerTrace.emitRaw scalarAfterCtorSource.entry scalarAfterCtorTarget scalarAfterCtorSource [] with
  | .error msg => throwError "Step98d2 scalar after constructor: {msg}"
  | .ok ev => return toExpr ev

def scalarAfterCtorEvidence : LowerEvidence := step98d2_scalar_after_ctor_evidence

theorem scalar_after_ctor_emitRaw :
    LowerTrace.emitRaw scalarAfterCtorSource.entry scalarAfterCtorTarget scalarAfterCtorSource [] =
      .ok scalarAfterCtorEvidence := by
  kernel_refl_before

theorem scalar_after_ctor_validated :
    LowerABIEndToEnd.validateLowerProgramABI scalarAfterCtorSource [] scalarAfterCtorTarget
      scalarAfterCtorEvidence.lowerCert = true ∧
    LowerABIEndToEnd.validateLowerProgramABI scalarAfterCtorSource [] scalarAfterCtorTarget
      scalarAfterCtorEvidence.lowerCert .allocationCursor = true := by
  decide +kernel

end Step98d2

namespace Step98e1

/-- Observe exact diagnostics without requiring equality on successful evidence records. -/
def replayError : Except String LowerEvidence → Option String
  | .error msg => some msg
  | .ok _ => none

/-- Match the diagnostic expression without reducing the partial pretty-printer. -/
def applicationError (fn : Lean.Name) : String :=
  s!"unsupported replay application: {fn} {repr ([] : List MonoAtom)}"

/-- Every binding after the first is unmaterialized, despite an available equality fact.
    A downstream error used to replay all combinations of static/register bindings. -/
def constantChain : Nat → MonoCode → MonoCode
  | 0, tail => tail
  | n + 1, tail => .letBind (n + 1) (.atom (.lit (.uint64 1))) (constantChain n tail)

def chainSource (tail : MonoCode) : MonoProgram :=
  ⟨`linearReplay, [⟨`linearReplay, [0], constantChain 24 tail⟩]⟩

def chainTarget : Program :=
  { entry := { name := "linearReplay", params := #[0], isEntry := true, blocks := #[
      { id := 0, stmts := #[.constImm 7 1], term := .ret 7 }] }
    rodata := ByteArray.empty }

/-- Twenty-three available register reuses must not multiply this deliberate failure. -/
theorem chain_failure :
    let source := chainSource (.letBind 30 (.app `deliberateFailure []) (.ret 30))
    replayError (LowerTrace.emitRaw source.entry chainTarget source []) =
      some (applicationError `deliberateFailure) := by
  dsimp only
  kernel_refl_before

open Lean Elab Term in
elab "step98e1_chain_evidence" : term => do
  let source := chainSource (.ret 1)
  match LowerTrace.emitRaw source.entry chainTarget source [] with
  | .error msg => throwError "Step98e1 constant chain: {msg}"
  | .ok ev => return toExpr ev

def chainEvidence : LowerEvidence := step98e1_chain_evidence

theorem chain_emitRaw :
    let source := chainSource (.ret 1)
    LowerTrace.emitRaw source.entry chainTarget source [] = .ok chainEvidence := by
  dsimp only
  kernel_refl_before

/-- Exactly one certificate node per binding plus return. The final binding selects r7. -/
theorem chain_validated :
    LowerABIEndToEnd.validateLowerProgramABI (chainSource (.ret 1)) [] chainTarget
      chainEvidence.lowerCert = true ∧ chainEvidence.lowerCert.nodes.size = 25 := by
  decide +kernel

/-- Astra's delayed middle binding must reuse r7 across the final static binding. -/
def delayedSource : MonoProgram :=
  ⟨`linearReplay, [⟨`linearReplay, [0],
    .letBind 1 (.atom (.lit (.uint64 1)))
      (.letBind 2 (.atom (.lit (.uint64 1)))
        (.letBind 3 (.atom (.lit (.uint64 1))) (.ret 2)))⟩]⟩

open Lean Elab Term in
elab "step98e1_delayed_evidence" : term => do
  match LowerTrace.emitRaw delayedSource.entry chainTarget delayedSource [] with
  | .error msg => throwError "Step98e1 delayed constant: {msg}"
  | .ok ev => return toExpr ev

def delayedEvidence : LowerEvidence := step98e1_delayed_evidence

theorem delayed_emitRaw :
    LowerTrace.emitRaw delayedSource.entry chainTarget delayedSource [] = .ok delayedEvidence := by
  kernel_refl_before

theorem delayed_validated :
    LowerABIEndToEnd.validateLowerProgramABI delayedSource [] chainTarget
      delayedEvidence.lowerCert = true := by
  decide +kernel

/-- b stays static across c's materialization. Aliases choose only at the syscall use.
    Two registers hold 1, and the second argument specifically demands r34. -/
def aliasSource : MonoProgram :=
  ⟨`aliasConsumer, [⟨`aliasConsumer, [0],
    .letBind 7 (.atom (.lit (.uint64 1)))
      (.letBind 1 (.atom (.lit (.uint64 1)))
        (.letBind 2 (.atom (.lit (.uint64 1)))
          (.letBind 3 (.atom (.lit (.uint64 2)))
            (.letBind 4 (.atom (.var 2))
              (.letBind 5 (.atom (.var 4))
                (.letBind 6 (.externCall "sol_log_64_" [.var 0, .var 5]) (.ret 1)))))))⟩]⟩

def aliasTarget : Program :=
  { entry := { name := "aliasConsumer", params := #[0], isEntry := true, blocks := #[
      { id := 0, stmts := #[.constImm 35 1, .constImm 34 1, .constImm 32 2,
          .syscall none "sol_log_64_" #[0, 34]], term := .ret 34 }] }
    rodata := ByteArray.empty }

open Lean Elab Term in
elab "step98e1_alias_evidence" : term => do
  match LowerTrace.emitRaw aliasSource.entry aliasTarget aliasSource [] with
  | .error msg => throwError "Step98e1 alias consumer: {msg}"
  | .ok ev => return toExpr ev

def aliasEvidence : LowerEvidence := step98e1_alias_evidence

theorem alias_validated :
    LowerABIEndToEnd.validateLowerProgramABI aliasSource [] aliasTarget
      aliasEvidence.lowerCert = true ∧
    aliasEvidence.lowerCert.nodes.toList.any (fun n =>
      n.varMap.lookup? 2 == some (.constScalar 1) &&
      n.varMap.lookup? 5 == some (.reg 34)) = true := by
  decide +kernel

/-- Positional store operands use the same deterministic demand rule. -/
def storeSource : MonoProgram :=
  chainSource (.letBind 30 (.app `LeanSVM.rawStoreU64 [.var 0, .var 1, .erased]) (.ret 0))

def storeTarget : Program :=
  { chainTarget with entry.blocks := #[
      { id := 0, stmts := #[.constImm 7 1, .store .b8 0 0 7], term := .ret 0 }] }

open Lean Elab Term in
elab "step98e1_store_evidence" : term => do
  match LowerTrace.emitRaw storeSource.entry storeTarget storeSource [] with
  | .error msg => throwError "Step98e1 store operand: {msg}"
  | .ok ev => return toExpr ev

def storeEvidence : LowerEvidence := step98e1_store_evidence

theorem store_validated :
    LowerABIEndToEnd.validateLowerProgramABI storeSource [] storeTarget
      storeEvidence.lowerCert = true := by
  decide +kernel

/-- Calls omit erased arguments before matching the actual live operand positions. -/
def callSource : MonoProgram :=
  ⟨`linearReplay, [⟨`linearReplay, [0], constantChain 24
    (.letBind 30 (.app `constantId [.erased, .var 1]) (.ret 30))⟩,
    ⟨`constantId, [40, 41], .ret 41⟩]⟩

def callTarget : Program :=
  { chainTarget with
    entry.blocks := #[{ id := 0, stmts := #[.constImm 7 1,
      .call (some 8) "constantId" #[7]], term := .ret 8 }]
    helpers := #[{
      name := "constantId"
      labelPrefix := "constantId"
      params := #[9]
      isEntry := false
      blocks := #[{ id := 0, term := .ret 9 }] }] }

open Lean Elab Term in
elab "step98e1_call_evidence" : term => do
  match LowerTrace.emitRaw callSource.entry callTarget callSource [] with
  | .error msg => throwError "Step98e1 call operand: {msg}"
  | .ok ev => return toExpr ev

def callEvidence : LowerEvidence := step98e1_call_evidence

theorem call_validated :
    LowerABIEndToEnd.validateLowerProgramABI callSource [] callTarget
      callEvidence.lowerCert = true := by
  decide +kernel

/-- Failed inline static cases previously replayed their identical continuation twice.
    No empty jump is present here, so a fold fallback is structurally impossible. -/
def staticCases : Nat → MonoCode
  | 0 => .letBind 30 (.app `staticFailure []) (.ret 30)
  | n + 1 => .letBind (n + 1) (.ctor 0 [])
      (.cases (n + 1) [(0, [], staticCases n)] none)

def staticSource : MonoProgram :=
  ⟨`staticReplay, [⟨`staticReplay, [0],
    .letBind 31 (.app `staticHelper []) (.ret 31)⟩,
    ⟨`staticHelper, [], staticCases 16⟩]⟩

def staticTarget : Program :=
  { entry := { name := "staticReplay", params := #[0], isEntry := true, blocks := #[
      { id := 0, term := .ret 0 }] }
    rodata := ByteArray.empty }

theorem static_failure :
    replayError (LowerTrace.emitRaw staticSource.entry staticTarget staticSource []) =
      some (applicationError `staticFailure) := by
  kernel_refl_before

/-- Indexed hints preserve the canonical fact table and its stable ordering. -/
theorem indexed_facts_equivalent :
    LowerTrace.replayRegFacts (Step98d1.cseTarget 1) =
      LowerRegFacts.computeRegFacts (Step98d1.cseTarget 1) ∧
    LowerTrace.replayRegFacts Step98d1.branchTarget =
      LowerRegFacts.computeRegFacts Step98d1.branchTarget ∧
    LowerTrace.replayRegFacts Step98d1.staticOperandTarget =
      LowerRegFacts.computeRegFacts Step98d1.staticOperandTarget ∧
    LowerTrace.replayRegFacts Step98d2.target = LowerRegFacts.computeRegFacts Step98d2.target := by
  decide +kernel

/-- Per-function inference uses the global budget and retains the canonical helper facts. -/
theorem helper_facts_equivalent :
    let p := Step98d2.target
    let f := p.helpers[0]!
    let fuel := (p.entry :: p.helpers.toList).foldl (fun n f => n + f.blocks.size) 1
    LowerTrace.replayRegFacts { p with entry := f, helpers := #[] } (some fuel) =
      (LowerRegFacts.computeRegFacts p).filter (fun q => q.1.1 == f.name) := by
  decide +kernel

end Step98e1

namespace Step98f1

/-- bb1 accepts the incoming jump then fails inside its body. bb2 fails at the jump. -/
def source : MonoProgram :=
  ⟨`deepestJoin, [⟨`deepestJoin, [0],
    .jp 10 [1]
      (.letBind 2 (.atom (.lit (.uint64 1)))
        (.letBind 3 (.app `deepFailure []) (.ret 3)))
      (.jmp 10 [.var 0])⟩]⟩

def target : Program :=
  { entry := { name := "deepestJoin", params := #[0], isEntry := true, blocks := #[
      { id := 0, term := .jmp 1 #[0] },
      { id := 1, params := #[1], stmts := #[.constImm 3 1], term := .ret 3 },
      { id := 2, params := #[2], term := .ret 2 }] }
    rodata := ByteArray.empty }

theorem deepest_failure :
    Step98e1.replayError (LowerTrace.emitRaw source.entry target source []) =
      some s!"replay join block {(1 : Nat)}: {Step98e1.applicationError `deepFailure}" := by
  kernel_refl_before

/-- The body fails immediately after a valid jump into a reserved join slot. -/
def shortSource : MonoProgram :=
  ⟨`deepestJoin, [⟨`deepestJoin, [0],
    .jp 10 [1] (.letBind 3 (.app `deepFailure []) (.ret 3)) (.jmp 10 [.var 0])⟩]⟩

def shortTarget : Program :=
  { entry := { name := "deepestJoin", params := #[0], isEntry := true, blocks := #[
      { id := 0, term := .jmp 2 #[0] },
      { id := 1, params := #[1], term := .ret 1 },
      { id := 2, params := #[1], term := .jmp 1 #[1] }] }
    rodata := ByteArray.empty }

theorem short_deepest_failure :
    Step98e1.replayError (LowerTrace.emitRaw shortSource.entry shortTarget shortSource []) =
      some s!"replay join block {(2 : Nat)}: {Step98e1.applicationError `deepFailure}" := by
  kernel_refl_before

theorem short_reordered_deepest_failure :
    let target := { shortTarget with entry.blocks := #[shortTarget.entry.blocks[0]!,
      shortTarget.entry.blocks[2]!, shortTarget.entry.blocks[1]!] }
    Step98e1.replayError (LowerTrace.emitRaw shortSource.entry target shortSource []) =
      some s!"replay join block {(2 : Nat)}: {Step98e1.applicationError `deepFailure}" := by
  dsimp only
  kernel_refl_before

end Step98f1

namespace Step98e2

/-- Both the Bool and its enclosing constructor are live across the inline identity call. -/
def captureSource : MonoProgram :=
  ⟨`boolCaller, [⟨`boolCaller, [0],
    .letBind 1 (.app `pubkeyEq [.var 0, .var 0])
      (.cases 1 [(0, [2, 3],
        .letBind 4 (.ctor 7 [.var 2])
          (.letBind 5 (.app `captureId [.var 0])
            (.letBind 6 (.proj 0 4)
              (.cases 6 [(0, [], Step98d2.result 0), (1, [], Step98d2.result 1)] none))))] none)⟩,
    ⟨`pubkeyEq, [40, 43], Step98d2.helperBody⟩, ⟨`captureId, [10], .ret 10⟩]⟩

def captureTarget : Program := Step98d2.target

open Lean Elab Term in
elab "step98e2_capture_evidence" : term => do
  match LowerTrace.emitRaw captureSource.entry captureTarget captureSource [] with
  | .error msg => throwError "Step98e2 saved captures: {msg}"
  | .ok ev => return toExpr ev

def captureEvidence : LowerEvidence := step98e2_capture_evidence

theorem capture_emitRaw :
    LowerTrace.emitRaw captureSource.entry captureTarget captureSource [] = .ok captureEvidence := by
  kernel_refl_before

theorem capture_validated :
    LowerABIEndToEnd.validateLowerProgramABI captureSource [] captureTarget captureEvidence.lowerCert = true ∧
    LowerABIEndToEnd.validateLowerProgramABI captureSource [] captureTarget captureEvidence.lowerCert
      .allocationCursor = true := by
  decide +kernel

/-- The actual resume records the recursive constructor and its Bool register capture. -/
theorem capture_resume :
    captureEvidence.lowerCert.nodes.toList.any (fun n =>
      n.varMap.lookup? 4 == some (.ctorTag 7 [.boolReg 30])) = true := by
  decide +kernel

/-- Both registers of a joined result, including beneath constructors, are checked. -/
theorem recursive_saved_registers :
    LowerInline.savedRegs (fun r => r != 6)
      (.ctorTag 0 [.boolReg 2, .joinedStep 3 4, .constNat 9, .erased]) = true ∧
    LowerInline.savedRegs (fun r => r != 6) (.ctorTag 0 [.boolReg 6]) = false ∧
    LowerInline.savedRegs (fun r => r != 6) (.ctorTag 0 [.joinedStep 6 4]) = false ∧
    LowerInline.savedRegs (fun r => r != 6) (.ctorTag 0 [.joinedStep 3 6]) = false := by
  decide

/-- The outer header binds r6, after the callee's bb3 → bb6/7 → bb5 → bb8 region. -/
def scopeTarget : Program :=
  { entry := { name := "scopeLoop", params := #[0], blocks := #[
      { id := 0, term := .jmp 1 #[0] },
      { id := 1, params := #[6], term := .brCmpImm .eq 6 0 9 #[] 3 #[] },
      { id := 3, term := .brCmpImm .eq 0 0 6 #[] 7 #[] },
      { id := 6, stmts := #[.constImm 10 2], term := .jmp 5 #[10] },
      { id := 7, stmts := #[.constImm 11 3], term := .jmp 5 #[11] },
      { id := 5, params := #[12], term := .jmp 8 #[] },
      { id := 8, stmts := #[.constImm 20 1, .binOp .sub64 21 6 20], term := .jmp 1 #[21] },
      { id := 9, term := .ret 6 }] }
    rodata := ByteArray.empty }

def scopeNode (bid idx : Nat) : LowerNode :=
  { id := 0, srcCode := .unreach, irLoc := ⟨none, bid, idx⟩,
    varMap := [], jpMap := [], callDepth? := some 0, rule := .inline, succs := [] }

def scopeCtx (p : Program) : LowerCtx := ⟨captureSource, [], p, ⟨#[], 0, #[]⟩⟩

/-- The independently checked scope excludes the later outer-loop parameter write. -/
theorem scoped_outer_parameter :
    checkProgramCFG scopeTarget = true ∧
    LowerInline.savedTo (scopeCtx scopeTarget) (scopeNode 3 0) (scopeNode 8 0)
      (.ctorTag 0 [.boolReg 6, .joinedStep 6 12]) = false ∧
    LowerInline.savedTo (scopeCtx scopeTarget) (scopeNode 3 0) (scopeNode 8 0) (.reg 6) = true ∧
    LowerInline.saved (scopeCtx scopeTarget) (scopeNode 3 0) (.reg 6) = false := by
  decide +kernel

/-- Clobber r6 along one callee branch before it can reach the resume. -/
def scopeClobber : Program :=
  let changed : Block := { scopeTarget.entry.blocks[3]'(by decide) with stmts := #[.constImm 6 2] }
  { scopeTarget with entry.blocks := scopeTarget.entry.blocks.set! 3 changed }

/-- A callee backedge reaches the outer parameter binding before the matching resume. -/
def scopeBackedge : Program :=
  let changed : Block := { scopeTarget.entry.blocks[3]'(by decide) with term := .jmp 1 #[10] }
  { scopeTarget with entry.blocks := scopeTarget.entry.blocks.set! 3 changed }

theorem scoped_clobbers_rejected :
    checkProgramCFG scopeBackedge = true ∧
    LowerInline.savedTo (scopeCtx scopeClobber) (scopeNode 3 0) (scopeNode 8 0) (.reg 6) = false ∧
    LowerInline.savedTo (scopeCtx scopeBackedge) (scopeNode 3 0) (scopeNode 8 0) (.reg 6) = false := by
  decide +kernel

/-- The resume block's parameter assignment happens before its absorbing cursor. -/
def scopeResumeWrite : Program :=
  let pred : Block := { scopeTarget.entry.blocks[5]'(by decide) with term := .jmp 8 #[12] }
  let resume : Block := { scopeTarget.entry.blocks[6]'(by decide) with params := #[6] }
  { scopeTarget with entry.blocks := (scopeTarget.entry.blocks.set! 5 pred).set! 6 resume }

theorem scoped_resume_parameter_rejected :
    LowerInline.savedTo (scopeCtx scopeResumeWrite) (scopeNode 3 0) (scopeNode 8 0) (.reg 6) = false := by
  decide +kernel

/-- Same-block preservation stops at statement 1, before r6 is overwritten at statement 2. -/
def sliceTarget : Program :=
  { entry := { name := "scopeSlice", params := #[0], blocks := #[
      { id := 0, stmts := #[.constImm 10 0, .constImm 11 1, .constImm 6 2], term := .ret 6 }] }
    rodata := ByteArray.empty }

theorem scoped_slice :
    LowerInline.savedTo (scopeCtx sliceTarget) (scopeNode 0 0) (scopeNode 0 1) (.reg 6) = true ∧
    LowerInline.savedTo (scopeCtx sliceTarget) (scopeNode 0 0) (scopeNode 0 3) (.reg 6) = false := by
  decide +kernel

/-- An outer recursive caller keeps its count live across the branching inline callee. -/
def outerSource : MonoProgram :=
  ⟨`outerEntry, [⟨`outerEntry, [0],
    .letBind 9 (.app `outerLoop [.var 0, .erased]) (.ret 9)⟩,
    ⟨`outerLoop, [1, 5],
      .letBind 6 (.atom (.lit (.uint64 0))) (.cases 1 [(0, [], .ret 1)] (some
        (.letBind 2 (.app `nextCursor [.var 1, .var 5])
          (.letBind 3 (.atom (.lit (.uint64 1)))
            (.letBind 4 (.app `UInt64.sub [.var 1, .var 3])
              (.letBind 9 (.app `outerLoop [.var 4, .var 5]) (.ret 9)))))))⟩,
    ⟨`nextCursor, [0, 1],
      .cases 0 [(1, [], Step98a.returning 17 2)] (some (Step98a.returning 26 3))⟩]⟩

def outerTarget : Program :=
  { scopeTarget with entry := { scopeTarget.entry with
      name := "outerEntry", isEntry := true
      blocks := scopeTarget.entry.blocks.map fun b =>
        if b.id == 1 then { b with stmts := #[.constImm 9 0] }
        else if b.id == 3 then { b with term := .brCmpImm .eq 6 1 6 #[] 7 #[] }
        else if b.id == 6 then
          { b with stmts := #[.constImm 17 2, .constImm 18 0], term := .jmp 5 #[18, 17] }
        else if b.id == 7 then
          { b with stmts := #[.constImm 26 3, .constImm 27 0], term := .jmp 5 #[27, 26] }
        else if b.id == 5 then { b with params := #[13, 12] }
        else b } }

open Lean Elab Term in
elab "step98e2_outer_evidence" : term => do
  match LowerTrace.emitRaw outerSource.entry outerTarget outerSource [] with
  | .error msg => throwError "Step98e2 outer-loop replay: {msg}"
  | .ok ev => return toExpr ev

def outerEvidence : LowerEvidence := step98e2_outer_evidence

theorem outer_emitRaw :
    LowerTrace.emitRaw outerSource.entry outerTarget outerSource [] = .ok outerEvidence := by
  kernel_refl_before

/-- Replay preserves the outer count at bb8, despite its later reassignment at bb1. -/
theorem outer_resume_capture :
    outerEvidence.lowerCert.nodes.toList.any (fun n =>
      n.irLoc == IRLoc.mk none 8 0 && n.varMap.lookup? 1 == some (.reg 6)) = true := by
  decide +kernel

/-- Scoped ABI composition accepts the outer loop under exact host observations. -/
theorem outer_validated :
    LowerABIEndToEnd.validateLowerProgramABI outerSource [] outerTarget outerEvidence.lowerCert = true := by
  decide +kernel

/-- The same scoped ABI certificate also validates allocation-cursor observations. -/
theorem outer_cursor_validated :
    LowerABIEndToEnd.validateLowerProgramABI outerSource [] outerTarget outerEvidence.lowerCert
      .allocationCursor = true := by
  decide +kernel

def outerClobber : Program :=
  { outerTarget with entry.blocks := outerTarget.entry.blocks.map fun b =>
    if b.id == 6 then { b with stmts := b.stmts.push (.constImm 6 99) } else b }

def outerBackedge : Program :=
  { outerTarget with entry.blocks := outerTarget.entry.blocks.map fun b =>
    if b.id == 6 then { b with term := .jmp 1 #[17] } else b }

theorem outer_clobber_rejected :
    LowerABIEndToEnd.validateLowerProgramABI outerSource [] outerClobber outerEvidence.lowerCert = false := by
  decide +kernel

theorem outer_backedge_rejected :
    LowerABIEndToEnd.validateLowerProgramABI outerSource [] outerBackedge outerEvidence.lowerCert = false := by
  decide +kernel

theorem outer_cursor_clobber_rejected :
    LowerABIEndToEnd.validateLowerProgramABI outerSource [] outerClobber outerEvidence.lowerCert
      .allocationCursor = false := by
  decide +kernel

theorem outer_cursor_backedge_rejected :
    LowerABIEndToEnd.validateLowerProgramABI outerSource [] outerBackedge outerEvidence.lowerCert
      .allocationCursor = false := by
  decide +kernel

/-- A recursive callee preserves r6 until bb8, before the outer loop rebinds it. -/
def nestedSource : MonoProgram :=
  { outerSource with decls := outerSource.decls.map fun d =>
      if d.name == `nextCursor then
        { d with body := (.letBind 30 (.atom (.lit (.uint64 0)))
          (.cases 0 [(0, [], .ret 0)] (some
            (.letBind 31 (.app `nextCursor [.var 30, .var 1]) (.ret 31))))) }
      else d }

def nestedTarget : Program :=
  { outerTarget with entry.blocks := #[
      { id := 0, term := .jmp 1 #[0] },
      { id := 1, params := #[6], stmts := #[.constImm 9 0],
        term := .brCmpImm .eq 6 0 9 #[] 3 #[] },
      { id := 3, term := .jmp 10 #[6] },
      { id := 10, params := #[30], stmts := #[.constImm 31 0],
        term := .brCmpImm .eq 30 0 8 #[] 6 #[] },
      { id := 6, term := .jmp 10 #[31] },
      { id := 8, stmts := #[.constImm 20 1, .binOp .sub64 21 6 20], term := .jmp 1 #[21] },
      { id := 9, term := .ret 6 }] }

open Lean Elab Term in
elab "step98e2_nested_evidence" : term => do
  match LowerTrace.emitRaw nestedSource.entry nestedTarget nestedSource [] with
  | .error msg => throwError "Step98e2 nested recursive replay: {msg}"
  | .ok ev => return toExpr ev

def nestedEvidence : LowerEvidence := step98e2_nested_evidence

theorem nested_emitRaw :
    LowerTrace.emitRaw nestedSource.entry nestedTarget nestedSource [] = .ok nestedEvidence := by
  kernel_refl_before

theorem nested_validated :
    LowerABIEndToEnd.validateLowerProgramABI nestedSource [] nestedTarget nestedEvidence.lowerCert = true := by
  decide +kernel

theorem nested_cursor_validated :
    LowerABIEndToEnd.validateLowerProgramABI nestedSource [] nestedTarget nestedEvidence.lowerCert
      .allocationCursor = true := by
  decide +kernel


/-- The recursive entry needs scoped preservation: r6 is rebound only after its resume. -/
theorem nested_scoped_loop_entry :
    let ctx : LowerCtx := ⟨nestedSource, [], nestedTarget, nestedEvidence.lowerCert⟩
    let n := nestedEvidence.lowerCert.nodes[6]'(by decide)
    LowerInline.checkInlineLoopEntryWith LowerInline.savedTo ctx n = true ∧
    LowerInline.checkInlineLoopEntry ctx n = false ∧
    nestedEvidence.lowerCert.nodes.toList.any (fun t =>
      t.irLoc == IRLoc.mk none 8 0 && t.varMap.lookup? 1 == some (.reg 6)) = true := by
  decide +kernel

/-- Keep the entry check at node 6 separate from the later joined return. -/
def outerCtx (p : Program) : LowerCtx := ⟨outerSource, [], p, outerEvidence.lowerCert⟩

def outerEntry : LowerNode := outerEvidence.lowerCert.nodes[6]'(by decide)

theorem outer_scoped_entry_accepted :
    LowerABIEndToEnd.ScopedInlineLift.checkInlineBody (outerCtx outerTarget) outerEntry = true ∧
    LowerInline.checkInlineBodyWith LowerInline.savedTo (outerCtx outerTarget) outerEntry = true := by
  decide +kernel

theorem outer_scoped_clobber_entry_rejected :
    LowerABIEndToEnd.ScopedInlineLift.checkInlineBody (outerCtx outerClobber) outerEntry = false ∧
    LowerInline.checkInlineBodyWith LowerInline.savedTo (outerCtx outerClobber) outerEntry = false := by
  decide +kernel

theorem outer_scoped_backedge_entry_rejected :
    LowerABIEndToEnd.ScopedInlineLift.checkInlineBody (outerCtx outerBackedge) outerEntry = false ∧
    LowerInline.checkInlineBodyWith LowerInline.savedTo (outerCtx outerBackedge) outerEntry = false := by
  decide +kernel

/-- Rebinding r6 through the outer header preserves strict SSA and the bb6 joined return. -/
def outerSSABackedge : Program :=
  { outerTarget with entry.blocks := outerTarget.entry.blocks.map fun b =>
    if b.id == 7 then { b with term := .jmp 1 #[26] } else b }

/-- Structural gates and node 11 pass. Only capture preservation fails at entry node 6. -/
theorem outer_ssa_backedge_entry_discriminates :
    checkProgramCFG outerSSABackedge = true ∧
    checkFuncSSA outerSSABackedge.entry.params outerSSABackedge.entry.blocks.toList = true ∧
    OptimizeProofs.certifyLoweredProg outerSSABackedge = true ∧
    LowerABIEndToEnd.ScopedInlineLift.checkJoinedStepReturn (outerCtx outerSSABackedge)
      (outerEvidence.lowerCert.nodes[11]'(by decide)) = true ∧
    LowerABIEndToEnd.InlineLift.checkInlineBodyWith (fun _ _ _ _ => true)
      (outerCtx outerSSABackedge) outerEntry = true ∧
    LowerInline.checkInlineBodyWith (fun _ _ _ _ => true)
      (outerCtx outerSSABackedge) outerEntry = true ∧
    LowerABIEndToEnd.ScopedInlineLift.checkInlineBody (outerCtx outerSSABackedge) outerEntry = false ∧
    LowerInline.checkInlineBodyWith LowerInline.savedTo (outerCtx outerSSABackedge) outerEntry = false ∧
    LowerABIEndToEnd.validateLowerProgramABI outerSource [] outerSSABackedge outerEvidence.lowerCert = false ∧
    LowerABIEndToEnd.validateLowerProgramABI outerSource [] outerSSABackedge outerEvidence.lowerCert
      .allocationCursor = false := by
  decide +kernel

end Step98e2

namespace Step98f2

/-- Entry inline errors materialize distinct payloads before the shared tag/payload join. -/
def matcherError (dst : MonoVar) (code : UInt64) : MonoCode :=
  .letBind dst (.atom (.lit (.uint64 code)))
    (.letBind (dst + 1) (.ctor 1 [.var dst, .var 11]) (.ret (dst + 1)))

def matcherSource : MonoProgram :=
  ⟨`matcherEntry, [⟨`matcherEntry, [0],
    .letBind 1 (.app `matcherDispatch [.var 0, .erased])
      (.cases 1 [(0, [2, 3], .ret 2), (1, [4, 5], .ret 4)] none)⟩,
    ⟨`matcherDispatch, [10, 11], .cases 10 [(0, [], matcherError 20 12884901888)]
      (some (matcherError 22 123))⟩]⟩

def matcherTarget : Program :=
  { entry := { name := "matcherEntry", params := #[0], isEntry := true, blocks := #[
      { id := 0, term := .brCmpImm .eq 0 0 2 #[] 8 #[] },
      { id := 2, stmts := #[.constImm 3 12884901888, .constImm 4 1], term := .jmp 1 #[4, 3] },
      { id := 8, stmts := #[.constImm 5 123, .constImm 6 1], term := .jmp 1 #[6, 5] },
      { id := 1, params := #[1, 2], term := .brCmpImm .eq 1 0 3 #[] 4 #[] },
      { id := 3, term := .ret 2 }, { id := 4, term := .ret 2 }] }
    rodata := ByteArray.empty }

/-- Both store continuations project erased state and pass six source arguments to five IR slots. -/
def incentivesStore : MonoCode :=
  .letBind 30 (.app `LeanSVM.rawStoreU64 [.var 0, .var 1, .erased])
    (.cases 30 [(0, [31, 32], .letBind 33 (.proj 1 30)
      (.jmp 20 [.var 0, .var 1, .var 2, .var 3, .var 4, .var 33]))] none)

def incentivesSource : MonoProgram :=
  ⟨`incentivesEntry, [⟨`incentivesEntry, [0],
    .letBind 1 (.atom (.lit (.uint64 7)))
      (.letBind 2 (.atom (.lit (.uint64 8)))
        (.letBind 3 (.atom (.lit (.uint64 9)))
          (.letBind 4 (.atom (.lit (.uint64 10)))
            (.jp 20 [10, 11, 12, 13, 14, 15] (.ret 10)
              (.cases 0 [(0, [], incentivesStore)] (some incentivesStore))))))⟩]⟩

def incentivesTarget : Program :=
  { entry := { name := "incentivesEntry", params := #[0], isEntry := true, blocks := #[
      { id := 0, stmts := #[.constImm 1 7, .constImm 2 8, .constImm 3 9, .constImm 4 10],
        term := .brCmpImm .eq 0 0 2 #[] 3 #[] },
      { id := 1, params := #[5, 6, 7, 8, 9], term := .ret 5 },
      { id := 2, stmts := #[.store .b8 0 0 1], term := .jmp 1 #[0, 1, 2, 3, 4] },
      { id := 3, stmts := #[.store .b8 0 0 1], term := .jmp 1 #[0, 1, 2, 3, 4] }] }
    rodata := ByteArray.empty }

open Lean Elab Term in
elab "step98f2_evidence" fixture:ident : term => do
  let (source, target) := if fixture.getId == `matcher then
      (matcherSource, matcherTarget)
    else (incentivesSource, incentivesTarget)
  match LowerTrace.emitRaw source.entry target source [] with
  | .error msg => throwError "Step98f2 {fixture}: {msg}"
  | .ok ev => return toExpr ev

def matcherEvidence : LowerEvidence := step98f2_evidence matcher
def incentivesEvidence : LowerEvidence := step98f2_evidence incentives

theorem matcher_emitRaw :
    LowerTrace.emitRaw matcherSource.entry matcherTarget matcherSource [] = .ok matcherEvidence := by
  kernel_refl_before

theorem matcher_validated :
    LowerABIEndToEnd.validateLowerProgramABI matcherSource [] matcherTarget matcherEvidence.lowerCert = true ∧
    LowerABIEndToEnd.validateLowerProgramABI matcherSource [] matcherTarget matcherEvidence.lowerCert
      .allocationCursor = true := by
  decide +kernel

theorem matcher_joined_resume :
    matcherEvidence.lowerCert.nodes.toList.any (fun n =>
      n.irLoc == IRLoc.mk none 1 0 && n.varMap.lookup? 1 == some (.joinedStep 1 2)) = true := by
  decide +kernel

theorem incentives_emitRaw :
    LowerTrace.emitRaw incentivesSource.entry incentivesTarget incentivesSource [] = .ok incentivesEvidence := by
  kernel_refl_before

theorem incentives_validated :
    LowerABIEndToEnd.validateLowerProgramABI incentivesSource [] incentivesTarget incentivesEvidence.lowerCert = true ∧
    LowerABIEndToEnd.validateLowerProgramABI incentivesSource [] incentivesTarget incentivesEvidence.lowerCert
      .allocationCursor = true := by
  decide +kernel

theorem incentives_erased_join :
    incentivesEvidence.lowerCert.nodes.toList.any (fun n =>
      n.irLoc == IRLoc.mk none 1 0 && n.varMap.take 6 ==
        [(10, .reg 5), (11, .reg 6), (12, .reg 7), (13, .reg 8), (14, .reg 9), (15, .erased)]) = true := by
  decide +kernel

end Step98f2

namespace Step98e3

open LowerStackAlloc

def allocCode : MonoCode :=
  .letBind 3 (.app `LeanSVM.rawStackAlloc [.var 1, .var 0])
    (.letBind 4 (.proj 0 3) (.ret 4))

def source (bytes : UInt64 := 40) : MonoProgram :=
  ⟨`insuranceClock, [⟨`insuranceClock, [9],
    .letBind 0 (.atom .erased) (.letBind 1 (.atom (.lit (.uint64 bytes))) allocCode)⟩]⟩

def target (constant : Bool) (bytes : UInt64 := 40) (off : Int16 := -40) : Program :=
  { entry := {
      name := "insuranceClock"
      params := #[0]
      isEntry := true
      stackAllocBytes := 64
      blocks := #[{
        id := 0
        stmts := (if constant then #[] else #[.constImm 1 bytes]) ++ #[.stackAddr 2 off]
        term := .ret 2 }] }
    rodata := ByteArray.empty }

open Lean Elab Term in
elab "insurance_alloc_evidence" c:ident : term => do
  let constant := c.getId == `constant
  match LowerTrace.emitRaw source.entry (target constant) source [] with
  | .error msg => throwError "Insurance allocation replay: {msg}"
  | .ok ev => return toExpr ev

def regEvidence : LowerEvidence := insurance_alloc_evidence register
def constEvidence : LowerEvidence := insurance_alloc_evidence constant

def ctx (constant : Bool) : LowerCtx :=
  ⟨source, [], target constant, (if constant then constEvidence else regEvidence).lowerCert⟩

def allocNode (constant : Bool) : LowerNode :=
  ((ctx constant).cert.nodes.toList.find? (fun n => decide (n.rule = .mem))).getD
    ⟨0, .unreach, ⟨none, 0, 0⟩, [], [], none, .mem, [], .direct none⟩

theorem register_replayCert :
    LowerTrace.emitRaw source.entry (target false) source [] = .ok regEvidence := by
  kernel_refl_before

theorem constant_replayCert :
    LowerTrace.emitRaw source.entry (target true) source [] = .ok constEvidence := by
  kernel_refl_before

theorem register_accepted :
    checkStackAllocNode (ctx false) (allocNode false) = true ∧
    LowerABIEndToEnd.validateLowerProgramABI source [] (target false)
      regEvidence.lowerCert .allocationCursor = true ∧
    (allocNode false).varMap.lookup? 1 = some (.reg 1) ∧
    (allocNode false).varMap.lookup? 0 = some .erased := by
  decide +kernel

theorem constant_accepted :
    checkStackAllocNode (ctx true) (allocNode true) = true ∧
    LowerABIEndToEnd.validateLowerProgramABI source [] (target true)
      constEvidence.lowerCert .allocationCursor = true ∧
    (allocNode true).varMap.lookup? 1 = some (.constScalar 40) ∧
    (allocNode true).varMap.lookup? 0 = some .erased := by
  decide +kernel

abbrev rejected (p : Program) (n : LowerNode := allocNode false) : Prop :=
  checkStackAllocNode { ctx false with target := p } n = false ∧
  LowerABIEndToEnd.validateLowerProgramABI source [] p
    { regEvidence.lowerCert with nodes := regEvidence.lowerCert.nodes.map fun old =>
        if old.id == n.id then n else old } .allocationCursor = false

def wrongSizeCert : LowerCert :=
  { regEvidence.lowerCert with nodes := regEvidence.lowerCert.nodes.map fun n =>
      { n with srcCode := match n.id with
          | 0 => .letBind 0 (.atom .erased) (.letBind 1 (.atom (.lit (.uint64 48))) allocCode)
          | 1 => .letBind 1 (.atom (.lit (.uint64 48))) allocCode
          | _ => n.srcCode } }

def wrongSizeCtx : LowerCtx := ⟨source 48, [], target false 48, wrongSizeCert⟩

/-- Every other node and root binding pass, isolating allocation geometry. -/
theorem wrong_size_rejected :
    LowerEndToEnd.checkRootBinding (source 48) [] (target false 48) wrongSizeCert = true ∧
    (wrongSizeCert.nodes.toList.filter (fun n => n.id != 2)).all
      (LowerABIEndToEnd.Cursor.checkNode wrongSizeCtx) = true ∧
    nodeSite? wrongSizeCtx (wrongSizeCert.nodes[2]'(by decide +kernel)) = some ⟨48, -40, 2, [], []⟩ ∧
    checkStackAllocNode wrongSizeCtx (wrongSizeCert.nodes[2]'(by decide +kernel)) = false ∧
    LowerABIEndToEnd.validateLowerProgramABI (source 48) [] (target false 48)
      wrongSizeCert .allocationCursor = false := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  kernel_refl_before

theorem wrong_offset_rejected : rejected (target false 40 (-56)) := by
  decide +kernel

def unknownTarget : Program :=
  { target false with entry := { (target false).entry with
      params := #[0], blocks := #[{ id := 0, stmts := #[.stackAddr 2 (-40)], term := .ret 2 }] } }

def unknownSource : MonoProgram :=
  ⟨`insuranceClock, [⟨`insuranceClock, [1], .letBind 0 (.atom .erased) allocCode⟩]⟩

def unknownCert : LowerCert :=
  { regEvidence.lowerCert with nodes :=
      regEvidence.lowerCert.nodes.map fun n =>
        { n with
          srcCode := if n.id ≤ 1 then .letBind 0 (.atom .erased) allocCode else n.srcCode
          irLoc := { n.irLoc with stmtIdx := n.irLoc.stmtIdx - 1 }
          varMap := if n.id == 0 then [(1, .reg 0)] else if n.id ≤ 2 then
            [(0, .erased), (1, .reg 0)] else
            n.varMap.filterMap fun p =>
              if p.1 == 9 then none else some (if p.1 == 1 then (1, .reg 0) else p)
          succs := n.succs.map fun j => if j == 1 then 2 else j } }

def unknownCtx : LowerCtx := ⟨unknownSource, [], unknownTarget, unknownCert⟩

/-- Root binding and all non-allocation checks pass for an unknown size register. -/
theorem unknown_register_rejected :
    LowerEndToEnd.checkRootBinding unknownSource [] unknownTarget unknownCert = true ∧
    (unknownCert.nodes.toList.filter (fun n => n.id != 2)).all
      (LowerABIEndToEnd.Cursor.checkNode unknownCtx) = true ∧
    NodePreserves unknownCtx (unknownCert.nodes[2]'(by decide +kernel)) (unknownCert.nodes[3]'(by decide +kernel))
      3 ⟨40, -40, 2, [], []⟩ ∧
    allocSize? (LowerRegFacts.atLoc unknownTarget (LowerRegFacts.computeRegFacts unknownTarget)
      (unknownCert.nodes[2]'(by decide +kernel)).irLoc)
      (unknownCert.nodes[2]'(by decide +kernel)).varMap (.var 1) = none ∧
    checkStackAllocNode unknownCtx (unknownCert.nodes[2]'(by decide +kernel)) = false ∧
    LowerABIEndToEnd.validateLowerProgramABI unknownSource [] unknownTarget
      unknownCert .allocationCursor = false := by
  decide +kernel

def nonerasedSource : MonoProgram :=
  ⟨`insuranceClock, [⟨`insuranceClock, [0],
    .letBind 1 (.atom (.lit (.uint64 40))) allocCode⟩]⟩

def nonerasedCert : LowerCert :=
  { regEvidence.lowerCert with
    entry := 0
    nodes := (regEvidence.lowerCert.nodes.extract 1 5).map fun n =>
      { n with
        id := n.id - 1
        succs := n.succs.map (· - 1)
        varMap := n.varMap.filterMap fun p =>
          if p.1 == 9 then none else some (if p.1 == 0 then (0, .reg 0) else p) } }

def nonerasedCtx : LowerCtx := ⟨nonerasedSource, [], target false, nonerasedCert⟩

/-- The state argument alone is unsupported, with live-register preservation intact. -/
theorem nonerased_state_rejected :
    LowerEndToEnd.checkRootBinding nonerasedSource [] (target false) nonerasedCert = true ∧
    (nonerasedCert.nodes.toList.filter (fun n => n.id != 1)).all
      (LowerABIEndToEnd.Cursor.checkNode nonerasedCtx) = true ∧
    NodePreserves nonerasedCtx (nonerasedCert.nodes[1]'(by decide +kernel)) (nonerasedCert.nodes[2]'(by decide +kernel))
      3 ⟨40, -40, 2, [], []⟩ ∧
    allocErased (nonerasedCert.nodes[1]'(by decide +kernel)).varMap (.var 0) = false ∧
    checkStackAllocNode nonerasedCtx (nonerasedCert.nodes[1]'(by decide +kernel)) = false ∧
    LowerABIEndToEnd.validateLowerProgramABI nonerasedSource [] (target false)
      nonerasedCert .allocationCursor = false := by
  decide +kernel

end Step98e3

namespace Step98e2e

open LowerRegFacts LowerScalar

/-- A real narrow memory primitive followed by one comparison instruction. -/
def loadSource (loadFn : Lean.Name) (cmpFn : Lean.Name) : MonoProgram :=
  ⟨`narrowEntry, [⟨`narrowEntry, [0],
    .letBind 4 (.app loadFn [.var 0, .erased])
      (.cases 4 [(0, [1, 5],
        .letBind 2 (.atom (.lit (.uint64 7)))
          (.letBind 3 (.app cmpFn [.var 1, .var 2]) (.ret 3)))] none)⟩]⟩

def loadTarget (sz : SBPF.MemSize) : Program :=
  { entry := { name := "narrowEntry", params := #[0], blocks := #[{
      id := 0, stmts := #[.load sz 1 0 0, .constImm 2 7, .cmp .eq 3 1 2], term := .ret 3 }] }
    rodata := ByteArray.empty }

def byteSource := loadSource `LeanSVM.rawLoadU8 `UInt8.decEq

def maskSource : MonoProgram :=
  ⟨`narrowEntry, [⟨`narrowEntry, [0],
    .letBind 4 (.atom (.lit (.uint64 0xffff)))
      (.letBind 1 (.app `UInt64.land [.var 0, .var 4])
        (.letBind 2 (.atom (.lit (.uint64 7)))
          (.letBind 3 (.app `UInt16.decLt [.var 1, .var 2]) (.ret 3))))⟩]⟩

def maskTarget : Program :=
  { entry := { name := "narrowEntry", params := #[0], blocks := #[{
      id := 0, stmts := #[.constImm 4 0xffff, .binOp .and64 1 0 4,
        .constImm 2 7, .cmp .ult 3 1 2], term := .ret 3 }] }
    rodata := ByteArray.empty }

def paramSource (fn : Lean.Name) : MonoProgram :=
  ⟨`narrowEntry, [⟨`narrowEntry, [0],
    .letBind 2 (.atom (.lit (.uint64 7)))
      (.letBind 3 (.app fn [.var 0, .var 2]) (.ret 3))⟩]⟩

def paramTarget : Program :=
  { entry := { name := "narrowEntry", params := #[0], blocks := #[{
      id := 0, stmts := #[.constImm 2 7, .cmp .eq 3 0 2], term := .ret 3 }] }
    rodata := ByteArray.empty }

open Lean Elab Term in
elab "narrow_evidence" k:ident : term => do
  let (source, target) := match k.getId with
    | `byte => (byteSource, loadTarget .b1)
    | `mask => (maskSource, maskTarget)
    | `param => (paramSource `UInt64.decEq, paramTarget)
    | _ => (loadSource `LeanSVM.rawLoadU16 `UInt16.decEq, loadTarget .b2)
  match LowerTrace.emitRaw source.entry target source [] with
  | .error msg => throwError "narrow comparison replay: {msg}"
  | .ok ev => return toExpr ev

def byteEvidence : LowerEvidence := narrow_evidence byte
def maskEvidence : LowerEvidence := narrow_evidence mask
def paramEvidence : LowerEvidence := narrow_evidence param
def halfEvidence : LowerEvidence := narrow_evidence half

theorem byte_emitRaw :
    LowerTrace.emitRaw byteSource.entry (loadTarget .b1) byteSource [] = .ok byteEvidence := by
  kernel_refl_before

theorem mask_emitRaw :
    LowerTrace.emitRaw maskSource.entry maskTarget maskSource [] = .ok maskEvidence := by
  kernel_refl_before

theorem byte_validated :
    LowerABIEndToEnd.validateLowerProgramABI byteSource [] (loadTarget .b1)
      byteEvidence.lowerCert .exactHost = true := by
  decide +kernel

theorem mask_validated :
    LowerABIEndToEnd.validateLowerProgramABI maskSource [] maskTarget
      maskEvidence.lowerCert .exactHost = true := by
  decide +kernel

/-- Change only the comparison primitive, retaining the independently replayed node layout. -/
def changeCmp : MonoCode → MonoCode
  | .letBind x (.app _ args) body => .letBind x (.app `UInt8.decEq args) body
  | code => code

def paramCert : LowerCert :=
  { paramEvidence.lowerCert with nodes := paramEvidence.lowerCert.nodes.map fun n =>
      { n with srcCode := match n.srcCode with
          | .letBind 2 rhs body => .letBind 2 rhs (changeCmp body)
          | code => changeCmp code } }

def halfBody : MonoCode → MonoCode
  | .letBind 2 rhs body => .letBind 2 rhs (changeCmp body)
  | code => changeCmp code

/-- Preserve the fixture's load/cases prefix while replacing its comparison. -/
def halfCode : MonoCode → MonoCode
  | .letBind 4 rhs (.cases 4 [(0, ps, body)] none) =>
    .letBind 4 rhs (.cases 4 [(0, ps, halfBody body)] none)
  | .cases 4 [(0, ps, body)] none => .cases 4 [(0, ps, halfBody body)] none
  | code => halfBody code

def halfCert : LowerCert :=
  { halfEvidence.lowerCert with nodes := halfEvidence.lowerCert.nodes.map fun n =>
      { n with srcCode := halfCode n.srcCode } }

def paramCtx : LowerCtx := ⟨paramSource `UInt8.decEq, [], paramTarget, paramCert⟩
def halfCtx : LowerCtx := ⟨loadSource `LeanSVM.rawLoadU16 `UInt8.decEq, [], loadTarget .b2, halfCert⟩

def cmpNode (ctx : LowerCtx) : LowerNode :=
  (ctx.cert.nodes.toList.find? (fun n => n.rule == .scalar)).getD
    ⟨0, .unreach, ⟨none, 0, 0⟩, [], [], none, .scalar, [], .direct none⟩

def exactHostIsolated (ctx : LowerCtx) : Bool :=
  checkRegFacts ctx.target (computeRegFacts ctx.target) &&
  LowerSource.checkMonoProgram ctx.source && checkProgramCFG ctx.target &&
  OptimizeProofs.certifyLoweredProg ctx.target &&
  checkRodataCert ctx.target ctx.target.rodataTables &&
  LowerABIEndToEnd.checkFunctionKinds ctx.target &&
  LowerABIEndToEnd.checkRootBindingABI ctx.source ctx.rodata ctx.target ctx.cert &&
  LowerHelperABI.checkNodeLinksABI ctx &&
  (ctx.cert.nodes.toList.filter (fun n => n.rule != .scalar)).all (fun n =>
    LowerABIEndToEnd.validateLowerNodeABI ctx n &&
      LowerABIEndToEnd.checkABICoreFacts ctx n .exactHost)

theorem unmasked_rejected :
    hasMask (atLoc paramTarget (computeRegFacts paramTarget) (cmpNode paramCtx).irLoc) 0 0xff = false ∧
    checkScalarFacts paramCtx (cmpNode paramCtx) = false ∧
    LowerABIEndToEnd.validateLowerNodeABI paramCtx (cmpNode paramCtx) = false ∧
    LowerABIEndToEnd.checkABICoreFacts paramCtx (cmpNode paramCtx) .exactHost = false ∧
    exactHostIsolated paramCtx = true ∧
    LowerABIEndToEnd.validateLowerProgramABI paramCtx.source [] paramTarget paramCert .exactHost = false := by
  decide +kernel

theorem wrong_width_rejected :
    hasMask (atLoc (loadTarget .b2) (computeRegFacts (loadTarget .b2)) (cmpNode halfCtx).irLoc) 1 0xff = false ∧
    checkScalarFacts halfCtx (cmpNode halfCtx) = false ∧
    LowerABIEndToEnd.validateLowerNodeABI halfCtx (cmpNode halfCtx) = false ∧
    LowerABIEndToEnd.checkABICoreFacts halfCtx (cmpNode halfCtx) .exactHost = false ∧
    exactHostIsolated halfCtx = true ∧
    LowerABIEndToEnd.validateLowerProgramABI halfCtx.source [] (loadTarget .b2) halfCert .exactHost = false := by
  decide +kernel

/-- Canonical facts remain small and propagate through copies and destructive writes. -/
theorem mask_fact_transfers :
    transferStmt [] (.loadStack .b4 1 (-4)) = [.masked 1 0xffffffff] ∧
    transferStmt [] (.binImm .and64 1 0 0xff) = [.masked 1 0xff] ∧
    transferStmt [.masked 0 0xff] (.binOp .and64 0 0 2) = [.masked 0 0xff] ∧
    transferStmt [.eqImm 0 0xffff] (.binOp .and64 1 2 0) =
      [.eqImm 0 0xffff, .masked 1 0xffff] ∧
    transferStmt [.masked 0 0xff] (.mov 1 0) = [.masked 0 0xff, .masked 1 0xff] ∧
    transferStmt [.masked 1 0xff] (.constImm 1 7) = [.eqImm 1 7] ∧
    hasMask [.masked 0 0xff] 0 0xffff = true ∧
    hasMask [.isBit 0] 0 0xff = true ∧
    hasMask [.eqImm 0 7] 0 0xff = true ∧
    hasMask (transferStmt [] (.cmp .eq 1 0 2)) 1 1 = true := by
  decide

end Step98e2e

namespace Step98e2eZeroStep

open LowerRegFacts LowerScalar LowerWidenZeroStep

/-- The conversion lies between the byte load and an unrelated constant/comparison slice. -/
def source : MonoProgram :=
  ⟨`widenEntry, [⟨`widenEntry, [0],
    .letBind 4 (.app `LeanSVM.rawLoadU8 [.var 0, .erased])
      (.cases 4 [(0, [1, 5],
        .letBind 6 (.app `UInt8.toUInt64 [.var 1])
          (.letBind 2 (.atom (.lit (.uint64 8)))
            (.letBind 3 (.app `UInt64.decLt [.var 6, .var 2]) (.ret 3))))] none)⟩]⟩

def target : Program :=
  { entry := { name := "widenEntry", params := #[0], blocks := #[{
      id := 0, stmts := #[.load .b1 12 0 0, .constImm 13 8, .cmp .ult 14 12 13], term := .ret 14 }] }
    rodata := ByteArray.empty }

open Lean Elab Term in
elab "widen_evidence" : term => do
  match LowerTrace.emitRaw source.entry target source [] with
  | .error msg => throwError "zero-step widening replay: {msg}"
  | .ok ev => return toExpr ev

def evidence : LowerEvidence := widen_evidence

def ctx : LowerCtx := ⟨source, [], target, evidence.lowerCert⟩

def node : LowerNode :=
  (ctx.cert.nodes.toList.find? fun n => match n.srcCode with
    | .letBind _ (.app `UInt8.toUInt64 _) _ => true
    | _ => false).getD
      ⟨0, .unreach, ⟨none, 0, 0⟩, [], [], none, .scalar, [], .direct none⟩

theorem replay_zero_step :
    LowerTrace.emitRaw source.entry target source [] = .ok evidence := by
  kernel_refl_before

theorem masked_zero_step_accepted :
    hasMask (atLoc target (computeRegFacts target) node.irLoc) 12 255 = true ∧
    node.irLoc.stmtIdx = 1 ∧
    checkWidenZeroStep ctx node = true ∧
    checkScalarFactsWith false ctx node = true ∧
    checkScalarFactsWith true ctx node = true ∧
    LowerABIEndToEnd.validateLowerNodeABI ctx node = true ∧
    LowerABIEndToEnd.checkABICoreFacts ctx node .exactHost = true ∧
    LowerABIEndToEnd.validateLowerProgramABI source [] target evidence.lowerCert .exactHost = true ∧
    LowerABIEndToEnd.validateLowerProgramABI source [] target evidence.lowerCert .allocationCursor = true := by
  decide +kernel

/-- An otherwise well-linked zero-step certificate cannot widen the unmasked entry register. -/
def unmaskedSource : MonoProgram :=
  ⟨`widenEntry, [⟨`widenEntry, [0], .letBind 1 (.app `UInt8.toUInt64 [.var 0]) (.ret 1)⟩]⟩

def unmaskedTarget : Program :=
  { entry := { name := "widenEntry", params := #[0], blocks := #[{ id := 0, term := .ret 0 }] }
    rodata := ByteArray.empty }

def unmaskedNode : LowerNode :=
  { id := 0, srcCode := .letBind 1 (.app `UInt8.toUInt64 [.var 0]) (.ret 1)
    irLoc := ⟨none, 0, 0⟩, varMap := [(0, .reg 0)], jpMap := [], callDepth? := some 0
    rule := .scalar, succs := [1] }

def unmaskedCert : LowerCert :=
  { nodes := #[unmaskedNode,
      { id := 1, srcCode := .ret 1, irLoc := ⟨none, 0, 0⟩, varMap := [(1, .reg 0), (0, .reg 0)]
        jpMap := [], callDepth? := some 0, rule := .ret, succs := [] }]
    entry := 0, helpers := #[] }

def unmaskedCtx : LowerCtx := ⟨unmaskedSource, [], unmaskedTarget, unmaskedCert⟩

theorem unmasked_zero_step_rejected :
    hasMask (atLoc unmaskedTarget (computeRegFacts unmaskedTarget) unmaskedNode.irLoc) 0 255 = false ∧
    checkWidenZeroStep unmaskedCtx unmaskedNode = false ∧
    checkScalarFactsWith false unmaskedCtx unmaskedNode = false ∧
    checkScalarFactsWith true unmaskedCtx unmaskedNode = false ∧
    LowerABIEndToEnd.validateLowerNodeABI unmaskedCtx unmaskedNode = false ∧
    LowerABIEndToEnd.checkABICoreFacts unmaskedCtx unmaskedNode .exactHost = false ∧
    Step98e2e.exactHostIsolated unmaskedCtx = true ∧
    LowerABIEndToEnd.validateLowerProgramABI unmaskedSource [] unmaskedTarget unmaskedCert .exactHost = false ∧
    LowerABIEndToEnd.validateLowerProgramABI unmaskedSource [] unmaskedTarget unmaskedCert
      .allocationCursor = false := by
  decide +kernel

end Step98e2eZeroStep

namespace Step98f3a

/-- Nullary Bool values and scalar comparison bits share one folded SvmStep join. -/
def boolReturn (tag : Nat) : MonoCode :=
  .letBind 50 (.ctor tag []) (.letBind 51 (.ctor 0 [.var 50, .erased]) (.ret 51))

def scalarResult (w : UInt64) : MonoCode := .letBind 60 (.atom (.lit (.uint64 w))) (.ret 60)

def source : MonoProgram :=
  ⟨`foldedBoolEntry, [⟨`foldedBoolEntry, [0],
    .letBind 2 (.app `foldedBoolHelper [.var 0, .erased])
      (.cases 2 [(0, [3, 4], .cases 3
        [(0, [], scalarResult 10), (1, [], scalarResult 11)] none)] none)⟩,
    ⟨`foldedBoolHelper, [0, 1], .cases 0 [(0, [], boolReturn 0)] (some
      (.cases 0 [(1, [], boolReturn 1)] (some
        (.letBind 42 (.app `UInt64.decEq [.var 0, .var 0])
          (.letBind 51 (.ctor 0 [.var 42, .erased]) (.ret 51))))))⟩]⟩

def target : Program :=
  { entry := { name := "foldedBoolEntry", params := #[0], isEntry := true, blocks := #[
      { id := 0, term := .brCmpImm .eq 0 0 6 #[] 7 #[] },
      { id := 6, stmts := #[.constImm 17 0, .constImm 18 0], term := .jmp 5 #[18, 17] },
      { id := 7, term := .brCmpImm .eq 0 1 9 #[] 10 #[] },
      { id := 9, stmts := #[.constImm 26 1, .constImm 27 0], term := .jmp 5 #[27, 26] },
      { id := 10, stmts := #[.cmp .eq 36 0 0, .constImm 37 0], term := .jmp 5 #[37, 36] },
      { id := 5, params := #[11, 12], term := .jmp 8 #[] },
      { id := 8, term := .brCmpImm .eq 12 0 11 #[] 12 #[] },
      { id := 11, stmts := #[.constImm 40 10], term := .ret 40 },
      { id := 12, stmts := #[.constImm 41 11], term := .ret 41 }] }
    rodata := ByteArray.empty }

open Lean Elab Term in
elab "step98f3a_evidence" : term => do
  match LowerTrace.emitRaw source.entry target source [] with
  | .error msg => throwError "Step98f3a folded Bool replay: {msg}"
  | .ok ev => return toExpr ev

def evidence : LowerEvidence := step98f3a_evidence

theorem folded_bool_replay :
    LowerTrace.emitRaw source.entry target source [] = .ok evidence := by
  kernel_refl_before

theorem folded_bool_exactHost :
    LowerABIEndToEnd.validateLowerProgramABI source [] target evidence.lowerCert .exactHost = true ∧
    LowerABIEndToEnd.validateLowerProgramABI source [] target evidence.lowerCert .allocationCursor = true ∧
    LowerEndToEnd.validateLowerProgram source [] target evidence.lowerCert = true := by
  decide +kernel

theorem folded_bool_nodes :
    let ctx : LowerCtx := ⟨source, [], target, evidence.lowerCert⟩
    ctx.cert.nodes.toList.all (LowerABIEndToEnd.validateLowerNodeABI ctx) = true ∧
    ctx.cert.nodes.toList.all (LowerEndToEnd.validateLowerNodeFacts ctx) = true ∧
    ctx.cert.nodes.toList.any (LowerControl.checkFoldedBoolJoinedStepCases ctx) = true ∧
    (ctx.cert.nodes.toList.filter (LowerBoolMaterialize.checkBoolCtorMaterialize ctx)).length = 2 ∧
    ctx.cert.nodes.toList.any (fun n => n.varMap.lookup? 3 == some (.boolReg 12)) = true := by
  decide +kernel

/-- Scalar 0/1 folded joins keep scalar `.reg` payloads even when branched with `.cases` then returned. -/
def scalarBitSource : MonoProgram :=
  ⟨`foldedEntry, [
    ⟨`foldedEntry, [0],
      .letBind 2 (.app `foldedHelper [.var 0, .erased])
        (.cases 2 [(0, [3, 4], .cases 3 [(0, [], .ret 3), (1, [], .ret 3)] none),
          (1, [5, 6], .ret 5)] none)⟩,
    ⟨`foldedHelper, [0, 1], .cases 0 [(0, [], Step98a.returning 17 0)]
      (some (Step98a.returning 26 1))⟩]⟩

def scalarBitTarget : Program :=
  { entry := { name := "foldedEntry", params := #[0], isEntry := true, blocks := #[
      { id := 0, term := .brCmpImm .eq 0 0 6 #[] 7 #[] },
      { id := 6, stmts := #[.constImm 17 0, .constImm 18 0], term := .jmp 5 #[18, 17] },
      { id := 7, stmts := #[.constImm 26 1, .constImm 27 0], term := .jmp 5 #[27, 26] },
      { id := 5, params := #[11, 12], stmts := #[], term := .jmp 8 #[] },
      { id := 8, term := .brCmpImm .eq 12 0 10 #[] 11 #[] },
      { id := 10, term := .ret 12 },
      { id := 11, term := .ret 12 },
      { id := 9, stmts := #[.constImm 30 99], term := .ret 30 }] }
    rodata := ByteArray.empty }

open Lean Elab Term in
elab "step98f3a_scalar_bit_evidence" : term => do
  match LowerTrace.emitRaw scalarBitSource.entry scalarBitTarget scalarBitSource [] with
  | .error msg => throwError "Step98f3a scalar 0/1 replay: {msg}"
  | .ok ev => return toExpr ev

def scalarBitEvidence : LowerEvidence := step98f3a_scalar_bit_evidence

theorem scalar_bit_replay :
    LowerTrace.emitRaw scalarBitSource.entry scalarBitTarget scalarBitSource [] = .ok scalarBitEvidence := by
  kernel_refl_before

theorem scalar_bit_stays_scalar :
    LowerABIEndToEnd.validateLowerProgramABI scalarBitSource [] scalarBitTarget
      scalarBitEvidence.lowerCert .exactHost = true ∧
    LowerABIEndToEnd.validateLowerProgramABI scalarBitSource [] scalarBitTarget
      scalarBitEvidence.lowerCert .allocationCursor = true ∧
    LowerEndToEnd.validateLowerProgram scalarBitSource [] scalarBitTarget
      scalarBitEvidence.lowerCert = true ∧
    scalarBitEvidence.lowerCert.nodes.toList.any (fun n => n.varMap.lookup? 3 == some (.reg 12)) = true := by
  decide +kernel

/-- The same syntax gate rejects both a non-Bool constructor (even with matching `.eqImm`) and an unverified scalar. -/
theorem invalid_bool_payloads :
    LowerHelpers.checkPayloadReturn true [.eqImm 36 2] (.ctorTag 2 []) 36 = false ∧
    LowerHelpers.checkPayloadReturn true [] (.reg 36) 36 = false ∧
    LowerHelpers.checkPayloadReturn true [.isBit 36] (.reg 36) 36 = true := by
  decide +kernel

/-- Remove the comparison's bit proof while keeping the same return registers and join. -/
def nonbitTarget : Program :=
  { target with entry.blocks := target.entry.blocks.map fun b =>
    if b.id == 10 then { b with stmts := #[.mov 36 0, .constImm 37 0] } else b }

/-- The Bool-return checker itself rejects the unverified scalar at the join edge. -/
theorem nonbit_join_return_rejected :
    let ctx : LowerCtx := ⟨source, [], nonbitTarget, evidence.lowerCert⟩
    let returns := ctx.cert.nodes.toList.filter fun n => n.irLoc.blockId == 10 && n.irLoc.stmtIdx == 1 &&
      match n.srcCode with | .ret _ => true | _ => false
    returns.isEmpty = false ∧ returns.all (fun n =>
      !LowerABIEndToEnd.InlineLift.checkBoolJoinedStepReturn ctx n
        (LowerRegFacts.atLoc nonbitTarget (LowerRegFacts.computeRegFacts nonbitTarget) n.irLoc) &&
      !LowerABIEndToEnd.validateLowerNodeABI ctx n && !LowerABIEndToEnd.checkABICoreFacts ctx n &&
      !LowerEndToEnd.validateLowerNodeFacts ctx n) = true ∧
    LowerABIEndToEnd.validateLowerProgramABI source [] nonbitTarget evidence.lowerCert .exactHost = false ∧
    LowerEndToEnd.validateLowerProgram source [] nonbitTarget evidence.lowerCert = false := by
  decide +kernel

/-- Change the live nullary payload to tag 2 WITH matching immediate 2 to isolate the tag bound. -/
def tagTwoTarget : Program :=
  { target with entry.blocks := target.entry.blocks.map fun b =>
    if b.id == 6 then { b with stmts := #[.constImm 17 2, .constImm 18 0] }
    else if b.id == 9 then { b with stmts := #[.constImm 26 2, .constImm 27 0] }
    else b }

def tagTwoCert : LowerCert :=
  { evidence.lowerCert with nodes := evidence.lowerCert.nodes.map fun n =>
    { n with varMap := n.varMap.map fun q =>
      if q.1 == 51 && n.irLoc.blockId == 6 then (51, .ctorTag 0 [.ctorTag 2 [], .erased]) else q } }

theorem tag_two_join_return_rejected :
    let ctx : LowerCtx := ⟨source, [], tagTwoTarget, tagTwoCert⟩
    let returns := ctx.cert.nodes.toList.filter fun n => n.irLoc.blockId == 6 && n.irLoc.stmtIdx == 1 &&
      match n.srcCode with | .ret _ => true | _ => false
    returns.isEmpty = false ∧ returns.all (fun n =>
      let facts := LowerRegFacts.atLoc tagTwoTarget (LowerRegFacts.computeRegFacts tagTwoTarget) n.irLoc
      (LowerRegFacts.RegFact.eqImm 17 2 ∈ facts) &&
      !LowerABIEndToEnd.InlineLift.checkBoolJoinedStepReturn ctx n facts &&
      !LowerABIEndToEnd.validateLowerNodeABI ctx n && !LowerABIEndToEnd.checkABICoreFacts ctx n &&
      !LowerEndToEnd.validateLowerNodeFacts ctx n) = true := by
  decide +kernel

/-- Bool materialization rejects tag 2 even when the emitted `.constImm` matches immediate 2. -/
theorem tag_two_materialization_rejected :
    let ctx : LowerCtx := ⟨source, [], target, evidence.lowerCert⟩
    let badCtx : LowerCtx := ⟨source, [], tagTwoTarget, evidence.lowerCert⟩
    let bindings := ctx.cert.nodes.toList.filter (LowerBoolMaterialize.checkBoolCtorMaterialize ctx)
    bindings.isEmpty = false ∧ bindings.all (fun n =>
      let bad := { n with srcCode := match n.srcCode with
        | .letBind dst (.ctor _ []) body => .letBind dst (.ctor 2 []) body
        | code => code }
      !LowerBoolMaterialize.checkBoolCtorMaterialize badCtx bad &&
      !LowerABIEndToEnd.validateLowerNodeABI badCtx bad &&
      !LowerABIEndToEnd.checkABICoreFacts badCtx bad &&
      !LowerEndToEnd.validateLowerNode badCtx bad) = true := by
  decide +kernel

/-- Outlined helper matching `LeanSVM.pubkeyEq` bb2: `ctor 0 []` materializes `.constImm`
    before a subsequent `UInt64.decEq` and is returned inside a downstream `cases` arm. -/
def outlinedBoolSource : MonoProgram :=
  ⟨`outlinedEntry, [
    ⟨`outlinedEntry, [0],
      .letBind 2 (.app `outlinedEq [.var 0, .var 0, .erased])
        (.cases 2 [(0, [3, 4], .cases 3
          [(0, [], scalarResult 10), (1, [], scalarResult 11)] none)] none)⟩,
    ⟨`outlinedEq, [0, 1, 2],
      .letBind 19 (.ctor 0 [])
        (.letBind 20 (.app `UInt64.decEq [.var 0, .var 1])
          (.cases 20
            [(0, [], .letBind 21 (.ctor 0 [.var 19, .var 2]) (.ret 21)),
             (1, [], .letBind 22 (.ctor 1 [])
               (.letBind 23 (.ctor 0 [.var 22, .var 2]) (.ret 23)))] none))⟩]⟩

def outlinedBoolTarget : Program :=
  { entry := { name := "outlinedEntry", params := #[0], isEntry := true, blocks := #[
      { id := 0, stmts := #[.call (some 5) "fn_outlinedEq_" #[0, 0]],
        term := .brCmpImm .eq 5 0 1 #[] 2 #[] },
      { id := 1, stmts := #[.constImm 40 10], term := .ret 40 },
      { id := 2, stmts := #[.constImm 41 11], term := .ret 41 }] },
    helpers := #[{
      name := "outlinedEq", labelPrefix := "fn_outlinedEq_", isEntry := false,
      params := #[0, 1], blocks := #[
        { id := 0, stmts := #[.constImm 10 0, .cmp .eq 11 0 1],
          term := .brCmpImm .eq 11 0 1 #[] 2 #[] },
        { id := 1, term := .ret 10 },
        { id := 2, stmts := #[.constImm 12 1], term := .ret 12 }] }],
    rodata := ByteArray.empty }

open Lean Elab Term in
elab "step98f3a_outlined_bool_evidence" : term => do
  match LowerTrace.emitRaw outlinedBoolSource.entry outlinedBoolTarget outlinedBoolSource [] with
  | .error msg => throwError "Step98f3a outlined Bool replay: {msg}"
  | .ok ev => return toExpr ev

def outlinedBoolEvidence : LowerEvidence := step98f3a_outlined_bool_evidence

theorem outlined_bool_replay :
    LowerTrace.emitRaw outlinedBoolSource.entry outlinedBoolTarget outlinedBoolSource [] =
      .ok outlinedBoolEvidence := by
  kernel_refl_before

theorem outlined_bool_validated :
    let ctx : LowerCtx := ⟨outlinedBoolSource, [], outlinedBoolTarget, outlinedBoolEvidence.lowerCert⟩
    LowerABIEndToEnd.validateLowerProgramABI outlinedBoolSource [] outlinedBoolTarget
      outlinedBoolEvidence.lowerCert .exactHost = true ∧
    LowerABIEndToEnd.validateLowerProgramABI outlinedBoolSource [] outlinedBoolTarget
      outlinedBoolEvidence.lowerCert .allocationCursor = true ∧
    (ctx.cert.nodes.toList.filter (LowerBoolMaterialize.checkBoolCtorMaterialize ctx)).length = 1 := by
  decide +kernel

end Step98f3a

namespace Step98f3c

/-- Arm 0 jumps to join `10` from an inner join `11` whose parameter `4` is statically unknown
    to `incomingJoinMask` (`atomRep vars (.var 4) = none`), while arm 1 jumps with known
    `[reg, reg, erased]`. Exact-first `incomingJoinMask` skips arm 0, recovers `[false, false, true]`
    from arm 1, and matches the 2-param IR join block `3`. -/
def unknownFirstSource : MonoProgram :=
  ⟨`unknownFirst, [
    ⟨`unknownFirst, [0],
      .jp 10 [20, 21, 22]
        (.letBind 30 (.app `UInt64.add [.var 20, .var 21]) (.ret 30))
        (.letBind 2 (.app `UInt64.decEq [.var 0, .var 0])
          (.cases 2
            [(0, [],
              .jp 11 [4]
                (.jmp 10 [.var 0, .var 0, .var 4])
                (.jmp 11 [.erased])),
             (1, [],
              .jmp 10 [.var 0, .var 0, .erased])]
            none))⟩]⟩

def unknownFirstTarget : Program :=
  { entry := { name := "unknownFirst", params := #[0], isEntry := true, blocks := #[
      { id := 0, stmts := #[.cmp .eq 2 0 0],
        term := .brCmpImm .eq 2 0 1 #[] 2 #[] },
      { id := 1, term := .jmp 4 #[] },
      { id := 2, term := .jmp 3 #[0, 0] },
      { id := 3, params := #[10, 11], stmts := #[.binOp .add64 12 10 11], term := .ret 12 },
      { id := 4, term := .jmp 3 #[0, 0] }] },
    helpers := #[],
    rodata := ByteArray.empty }

open Lean Elab Term in
elab "step98f3c_unknown_first_evidence" : term => do
  match LowerTrace.emitRaw unknownFirstSource.entry unknownFirstTarget unknownFirstSource [] with
  | .error msg => throwError "Step98f3c unknown-first erased join replay: {msg}"
  | .ok ev => return toExpr ev

def unknownFirstEvidence : LowerEvidence := step98f3c_unknown_first_evidence

theorem unknown_first_replay :
    LowerTrace.emitRaw unknownFirstSource.entry unknownFirstTarget unknownFirstSource [] =
      .ok unknownFirstEvidence := by
  kernel_refl_before

theorem later_erased_join_accepted :
    LowerABIEndToEnd.validateLowerProgramABI unknownFirstSource [] unknownFirstTarget
      unknownFirstEvidence.lowerCert .exactHost = true ∧
    LowerABIEndToEnd.validateLowerProgramABI unknownFirstSource [] unknownFirstTarget
      unknownFirstEvidence.lowerCert .allocationCursor = true := by
  decide +kernel

/-- Negative test: isolating `LowerControl.checkJmp` on both incoming jump nodes to join `10`
    confirms the original erased third arg is accepted (`true`) while substituting a live
    register (`.var 0`) for the erased third arg is rejected (`false`). -/
theorem live_erased_join_rejected :
    (let ctx : LowerCtx :=
      ⟨unknownFirstSource, [], unknownFirstTarget, unknownFirstEvidence.lowerCert⟩
    let jmps := ctx.cert.nodes.toList.filter fun n =>
      match n.srcCode with
      | .jmp 10 _ => true
      | _ => false
    jmps.length == 2 &&
    jmps.all fun n =>
      match n.srcCode with
      | .jmp 10 args =>
        LowerControl.checkJmp ctx n 10 args &&
        !LowerControl.checkJmp ctx n 10 [.var 0, .var 0, .var 0]
      | _ => false) = true := by
  decide +kernel

end Step98f3c

namespace Step98f3b

/-- `entry` tail-calls transparent wrapper `wrap`, whose body calls hardware helper `inner`
    (`fn_1_`). The wrapper is not a hardware helper itself, so `LowerTrace` falls back to
    `LowerTailWrapper.checkTailWrapper` and replays `wrap`'s body at the same IR cursor. -/
def tailWrapSource : MonoProgram :=
  ⟨`entry, [
    ⟨`entry, [0],
      .letBind 1 (.app `wrap [.var 0]) (.ret 1)⟩,
    ⟨`wrap, [10],
      .letBind 11 (.app `inner [.var 10])
        (.letBind 12 (.app `UInt64.add [.var 11, .var 10]) (.ret 12))⟩,
    ⟨`inner, [20],
      .letBind 21 (.app `UInt64.add [.var 20, .var 20]) (.ret 21)⟩]⟩

def tailWrapTarget : Program :=
  { entry := { name := "entry", params := #[0], isEntry := true, blocks := #[
      { id := 0, stmts := #[.call (some 1) "fn_1_" #[0], .binOp .add64 2 1 0],
        term := .ret 2 }] },
    helpers := #[
      { name := "inner", labelPrefix := "fn_1_", params := #[0], isEntry := false, blocks := #[
        { id := 0, stmts := #[.binOp .add64 1 0 0], term := .ret 1 }] }],
    rodata := ByteArray.empty }

open Lean Elab Term in
elab "step98f3b_tail_wrap_evidence" : term => do
  match LowerTrace.emitRaw tailWrapSource.entry tailWrapTarget tailWrapSource [] with
  | .error msg => throwError "Step98f3b tail wrapper replay: {msg}"
  | .ok ev => return toExpr ev

def tailWrapEvidence : LowerEvidence := step98f3b_tail_wrap_evidence

theorem tail_wrapper_replay :
    LowerTrace.emitRaw tailWrapSource.entry tailWrapTarget tailWrapSource [] =
      .ok tailWrapEvidence := by
  kernel_refl_before

theorem tail_wrapper_accepted :
    LowerABIEndToEnd.validateLowerProgramABI tailWrapSource [] tailWrapTarget
      tailWrapEvidence.lowerCert .exactHost = true := by
  decide +kernel

/-- Negative test: the replayed wrapper node passes `LowerTailWrapper.checkTailWrapper`
    and `checkABICore`, while mutating the tail return variable from `1` to `0` is rejected. -/
theorem wrong_tail_ret_rejected :
    (let ctx : LowerCtx :=
      ⟨tailWrapSource, [], tailWrapTarget, tailWrapEvidence.lowerCert⟩
    let wraps := ctx.cert.nodes.toList.filter fun n =>
      LowerTailWrapper.checkTailWrapper ctx n
    wraps.length == 1 &&
    wraps.all fun n =>
      LowerABIEndToEnd.checkABICore ctx n &&
      !LowerTailWrapper.checkTailWrapper ctx
        { n with srcCode := .letBind 1 (.app `wrap [.var 0]) (.ret 0) }) = true := by
  decide +kernel

/-- Depth-10 failing scalar tail-call chain: confirms `(fn, loc)` failure memoization keeps
    failing tail-call replay polynomial instead of exponential. -/
def failingTailChainSource (depth : Nat) : MonoProgram :=
  let decls := (List.range depth).map fun i =>
    let nm := Lean.Name.mkSimple s!"f{i}"
    let next := Lean.Name.mkSimple s!"f{i + 1}"
    ⟨nm, [0], .letBind 1 (.app next [.var 0]) (.ret 1)⟩
  let leaf : MonoDecl :=
    ⟨Lean.Name.mkSimple s!"f{depth}", [0],
      .letBind 1 (.app `UInt64.sub [.var 0, .var 0]) (.ret 1)⟩
  ⟨`f0, decls ++ [leaf]⟩

def failingTailChainTarget (depth : Nat) : Program :=
  let mkHelper (i : Nat) : Func :=
    if i < depth then
      { name := s!"f{i}", labelPrefix := s!"fn_{i}_", params := #[0], isEntry := i == 0,
        blocks := #[{ id := 0, stmts := #[.call (some 1) s!"fn_{i + 1}_" #[0]], term := .ret 1 }] }
    else
      { name := s!"f{i}", labelPrefix := s!"fn_{i}_", params := #[0], isEntry := i == 0,
        blocks := #[{ id := 0, stmts := #[.binOp .add64 1 0 0], term := .ret 1 }] }
  { entry := mkHelper 0,
    helpers := ((List.range depth).map (fun i => mkHelper (i + 1))).toArray,
    rodata := ByteArray.empty }

theorem failing_tail_chain_depth10_fast :
    (match LowerTrace.emitRaw (failingTailChainSource 10).entry (failingTailChainTarget 10)
        (failingTailChainSource 10) [] with
      | .error _ => true
      | .ok _ => false) = true := by
  decide +kernel

end Step98f3b

namespace Step98dHelperMasks

open LowerRegFacts

private def mkHelper (name prefixStr : String) (params : Array VReg) (stmts : Array Stmt)
    (term : Term := .ret 3) (extraBlocks : Array Block := #[]) : Func :=
  { name := name, labelPrefix := prefixStr, params := params, isEntry := false
    blocks := #[{ id := 0, stmts := stmts, term := term }] ++ extraBlocks }

private def mkEntry (stmts : Array Stmt) (term : Term := .ret 0) : Func :=
  { name := "entry", labelPrefix := "entry_", params := #[0, 1], isEntry := true
    blocks := #[{ id := 0, stmts := stmts, term := term }] }

private def helper32 : Func :=
  mkHelper "h32" "fn_h32_" #[3] #[.constImm 4 7, .cmp .eq 5 3 4] (.ret 5)

/-- 16 callers passing masked 32-bit arguments infer `.masked 3 0xffffffff`. -/
def prog16Callers : Program :=
  let calls := (List.range 16).foldl (fun acc _ =>
    acc.push (.load .b4 10 0 0) |>.push (.call (some 11) "fn_h32_" #[10])) #[]
  { entry := mkEntry calls (.ret 11), helpers := #[helper32], rodata := ByteArray.empty }

/-- Helper forwarding a masked byte parameter to a second helper infers `.masked 3 0xff`. -/
def progForwardByte : Program :=
  let h2 := mkHelper "h2" "fn_h2_" #[3] #[] (.ret 3)
  let h1 := mkHelper "h1" "fn_h1_" #[2] #[.call (some 4) "fn_h2_" #[2]] (.ret 4)
  { entry := mkEntry #[.load .b1 10 0 0, .call (some 11) "fn_h1_" #[10]] (.ret 11)
    helpers := #[h1, h2], rodata := ByteArray.empty }

/-- Byte and 32-bit callers together infer the common 32-bit mask only. -/
def progMixedWidth : Program :=
  { entry := mkEntry #[.load .b1 10 0 0, .call (some 11) "fn_h32_" #[10],
      .load .b4 12 0 0, .call (some 13) "fn_h32_" #[12]] (.ret 13)
    helpers := #[helper32], rodata := ByteArray.empty }

/-- One unknown caller out of two rejects any forged mask on the helper. -/
def progOneUnknown : Program :=
  { entry := mkEntry #[.load .b4 10 0 0, .call (some 11) "fn_h32_" #[10],
      .call (some 12) "fn_h32_" #[1]] (.ret 12)
    helpers := #[helper32], rodata := ByteArray.empty }

/-- Destination aliasing the argument register uses the pre-call mask safely. -/
def progDestAlias : Program :=
  { entry := mkEntry #[.load .b4 10 0 0, .call (some 10) "fn_h32_" #[10]] (.ret 10)
    helpers := #[helper32], rodata := ByteArray.empty }

/-- Mask established only after the call or clobbered before the call is rejected. -/
def progAfterOrClobbered : Program :=
  { entry := mkEntry #[.call (some 11) "fn_h32_" #[1], .load .b4 1 0 0] (.ret 11)
    helpers := #[helper32], rodata := ByteArray.empty }

def progClobberedBefore : Program :=
  { entry := mkEntry #[.load .b4 10 0 0, .load .b8 10 0 0, .call (some 11) "fn_h32_" #[10]] (.ret 11)
    helpers := #[helper32], rodata := ByteArray.empty }

/-- Duplicate parameters, wrong arity, and wrong positional argument are rejected. -/
def progDupParam : Program :=
  let hDup := mkHelper "hDup" "fn_hDup_" #[3, 3] #[] (.ret 3)
  { entry := mkEntry #[.load .b4 10 0 0, .call (some 11) "fn_hDup_" #[10, 10]] (.ret 11)
    helpers := #[hDup], rodata := ByteArray.empty }

def progWrongArity : Program :=
  { entry := mkEntry #[.load .b4 10 0 0, .call (some 11) "fn_h32_" #[10, 10]] (.ret 11)
    helpers := #[helper32], rodata := ByteArray.empty }

def progWrongPos : Program :=
  let hTwo := mkHelper "hTwo" "fn_hTwo_" #[3, 4] #[] (.ret 3)
  { entry := mkEntry #[.load .b4 10 0 0, .call (some 11) "fn_hTwo_" #[1, 10]] (.ret 11)
    helpers := #[hTwo], rodata := ByteArray.empty }

/-- Clobbering CFG backedge into helper block zero rejects the forged entry mask. -/
def progBackedge : Program :=
  let hLoop := mkHelper "hLoop" "fn_hLoop_" #[3] #[] (.jmp 1 #[])
    #[{ id := 1, params := #[], stmts := #[.load .b8 3 0 0], term := .jmp 0 #[] }]
  { entry := mkEntry #[.load .b4 10 0 0, .call (some 11) "fn_hLoop_" #[10]] (.ret 11)
    helpers := #[hLoop], rodata := ByteArray.empty }

/-- Uncalled helper must not accept any forged entry mask. -/
def progUncalled : Program :=
  { entry := mkEntry #[.load .b4 10 0 0] (.ret 10)
    helpers := #[helper32], rodata := ByteArray.empty }

/-- Distinct caller functions both passing masked args infer the mask, while adding an unknown
caller function rejects it. -/
def progMultiCaller : Program :=
  let c1 := mkHelper "c1" "fn_c1_" #[2] #[.load .b4 10 2 0, .call (some 11) "fn_h32_" #[10]] (.ret 11)
  let c2 := mkHelper "c2" "fn_c2_" #[2] #[.load .b1 10 2 0, .call (some 11) "fn_h32_" #[10]] (.ret 11)
  { entry := mkEntry #[.call (some 5) "fn_c1_" #[0], .call (some 6) "fn_c2_" #[0]] (.ret 6)
    helpers := #[c1, c2, helper32], rodata := ByteArray.empty }

def progMultiCallerUnknown : Program :=
  let c1 := mkHelper "c1" "fn_c1_" #[2] #[.load .b4 10 2 0, .call (some 11) "fn_h32_" #[10]] (.ret 11)
  let c2 := mkHelper "c2" "fn_c2_" #[2] #[.call (some 11) "fn_h32_" #[2]] (.ret 11)
  { entry := mkEntry #[.call (some 5) "fn_c1_" #[0], .call (some 6) "fn_c2_" #[0]] (.ret 6)
    helpers := #[c1, c2, helper32], rodata := ByteArray.empty }

/-- Second parameter position masked while first is unmasked infers `.masked 4 0xff` only. -/
def progSecondParam : Program :=
  let hTwo := mkHelper "hTwo" "fn_hTwo_" #[3, 4] #[] (.ret 4)
  { entry := mkEntry #[.load .b1 10 0 0, .call (some 11) "fn_hTwo_" #[1, 10]] (.ret 11)
    helpers := #[hTwo], rodata := ByteArray.empty }

/-- Join rollback fixture: 6 failing join candidates precede the valid block, and every failing
candidate executes a matching `UInt64.add` binding (which queries `regFacts`) before failing on
the second binding and rolling back, exercising that whole-program register facts are initialized
once at `emitRaw` / `joinSearchAttempts` and never recomputed on speculative rollback. -/
def rollbackJoinSource : MonoProgram :=
  ⟨`rbEntry, [⟨`rbEntry, [0],
    .jp 10 [1]
      (.letBind 2 (.app `UInt64.add [.var 1, .var 1])
        (.letBind 3 (.app `UInt64.sub [.var 2, .var 1]) (.ret 3)))
      (.ret 0)⟩]⟩

def rollbackJoinTarget : Program :=
  let bad : List Block := (List.range 6).map fun k =>
    { id := k + 1, params := #[10 + k],
      stmts := #[.binOp .add64 (20 + k) (10 + k) (10 + k),
        .binOp .xor64 (30 + k) (20 + k) (10 + k)],
      term := .ret (30 + k) }
  let good : Block :=
    { id := 7, params := #[1],
      stmts := #[.binOp .add64 2 1 1, .binOp .sub64 3 2 1],
      term := .ret 3 }
  let entryB : Block := { id := 0, stmts := #[], term := .ret 0 }
  let entryF : Func :=
    { name := "rbEntry", labelPrefix := "rbEntry_", params := #[0], isEntry := true,
      blocks := #[entryB] ++ bad.toArray ++ #[good] }
  { entry := entryF, helpers := #[], rodata := ByteArray.empty }

theorem positive_masks_and_replay_agree :
    entryFacts (computeRegFacts prog16Callers) helper32 0 = [.masked 3 0xffffffff] ∧
    entryFacts (computeRegFacts progForwardByte) (progForwardByte.helpers[1]!) 0 = [.masked 3 0xff] ∧
    entryFacts (computeRegFacts progMixedWidth) helper32 0 = [.masked 3 0xffffffff] ∧
    entryFacts (computeRegFacts progDestAlias) helper32 0 = [.masked 3 0xffffffff] ∧
    entryFacts (computeRegFacts progMultiCaller) helper32 0 = [.masked 3 0xffffffff] ∧
    entryFacts (computeRegFacts progSecondParam) (progSecondParam.helpers[0]!) 0 =
      [.masked 4 0xff] := by
  decide +kernel

theorem replay_agrees_all_fixtures :
    LowerTrace.replayRegFacts prog16Callers = computeRegFacts prog16Callers ∧
    LowerTrace.replayRegFacts progForwardByte = computeRegFacts progForwardByte ∧
    LowerTrace.replayRegFacts progMixedWidth = computeRegFacts progMixedWidth ∧
    LowerTrace.replayRegFacts progDestAlias = computeRegFacts progDestAlias ∧
    LowerTrace.replayRegFacts progOneUnknown = computeRegFacts progOneUnknown ∧
    LowerTrace.replayRegFacts progAfterOrClobbered = computeRegFacts progAfterOrClobbered ∧
    LowerTrace.replayRegFacts progClobberedBefore = computeRegFacts progClobberedBefore ∧
    LowerTrace.replayRegFacts progDupParam = computeRegFacts progDupParam ∧
    LowerTrace.replayRegFacts progWrongArity = computeRegFacts progWrongArity ∧
    LowerTrace.replayRegFacts progWrongPos = computeRegFacts progWrongPos ∧
    LowerTrace.replayRegFacts progBackedge = computeRegFacts progBackedge ∧
    LowerTrace.replayRegFacts progUncalled = computeRegFacts progUncalled ∧
    LowerTrace.replayRegFacts progMultiCaller = computeRegFacts progMultiCaller ∧
    LowerTrace.replayRegFacts progMultiCallerUnknown = computeRegFacts progMultiCallerUnknown ∧
    LowerTrace.replayRegFacts progSecondParam = computeRegFacts progSecondParam :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem forged_masks_rejected :
    checkRegFacts progOneUnknown [(("h32", 0), [.masked 3 0xffffffff])] = false ∧
    checkRegFacts progAfterOrClobbered [(("h32", 0), [.masked 3 0xffffffff])] = false ∧
    checkRegFacts progClobberedBefore [(("h32", 0), [.masked 3 0xffffffff])] = false ∧
    checkRegFacts progDupParam [(("hDup", 0), [.masked 3 0xffffffff])] = false ∧
    checkRegFacts progWrongArity [(("h32", 0), [.masked 3 0xffffffff])] = false ∧
    checkRegFacts progWrongPos [(("hTwo", 0), [.masked 3 0xffffffff])] = false ∧
    checkRegFacts progBackedge [(("hLoop", 0), [.masked 3 0xffffffff])] = false ∧
    checkRegFacts progUncalled [(("h32", 0), [.masked 3 0xffffffff])] = false ∧
    checkRegFacts progMultiCallerUnknown [(("h32", 0), [.masked 3 0xffffffff])] = false ∧
    checkRegFacts prog16Callers [(("h32", 0), [.eqImm 3 0])] = false ∧
    checkRegFacts prog16Callers [(("h32", 0), [.isBit 3])] = false ∧
    checkRegFacts prog16Callers [(("h32", 0), [.masked 99 0xffffffff])] = false ∧
    checkRegFacts prog16Callers [(("entry", 0), [.masked 0 0xffffffff])] = false ∧
    checkRegFacts prog16Callers [(("h32", 0), [.masked 3 0xff])] = false := by
  decide +kernel

theorem rollback_reuses_facts :
    (match LowerTrace.joinSearchAttempts rollbackJoinSource.entry rollbackJoinTarget
        rollbackJoinSource false with
      | .ok n => n == 7
      | .error _ => false) = true ∧
    (match LowerTrace.emitRaw rollbackJoinSource.entry rollbackJoinTarget
        rollbackJoinSource [] false with
      | .ok ev => LowerABIEndToEnd.validateLowerProgramABI rollbackJoinSource []
          rollbackJoinTarget ev.lowerCert .exactHost
      | .error _ => false) = true := by
  decide +kernel

end Step98dHelperMasks

end LeanSVM.Compiler.LowerTraceRegression

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerTraceRegression."

#print axioms LeanSVM.Compiler.LowerTraceRegression.evil_actual_replay_closes_bb8_bb1
#print axioms LeanSVM.Compiler.LowerTraceRegression.evil_closed_actual_replay_and_abi

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step95.governance_abi
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step95.error_return_cannot_be_scalarized

#print axioms LeanSVM.Compiler.LowerTraceRegression.evil_dynamic_join_now_checked
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step95b.swapped_join_arguments_rejected
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step95b.swapped_join_representation_rejected
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step95b.swapped_ok_err_branches_rejected
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step95b.distinct_branches_fresh_replay_discriminates

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step96.allocation_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceRegression.log64_preserves_allocation_cursor

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step96b.clock_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step96b.clock_whole_program_accepted

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step97.sharedJoin_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step97.sharedJoin_validated
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step97.sharedJoin_fewer_attempts
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step97.returnCoverage_fallback

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step97.sharedJoin_rollback
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step97.deadArmJoin_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step97.deadArmJoin_validated

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98a.folded_emitRaw

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98a.folded_validated

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98a.folded_rules_present

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98a.mismatched_tag_rejected

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98a.wrong_target_rejected

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98b.neBranch_emitRaw

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98b.neBranch_validated

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98b.switchDefault_emitRaw

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98b.switchDefault_validated

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98b.switchExhaustive_emitRaw

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98b.switchExhaustive_validated

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98b.wrongImmediate_rejected

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98b.nonemptyIntermediate_rejected

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98b.wrongDefault_rejected

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98b.wrongNeDestinations_rejected

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98b.switch_control_coverage

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98b.negative_targets_cfg

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98b.cursor_validated

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98c.erased_emitRaw

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98c.erased_validated

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98c.erased_cursor_validated

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98c.erased_entry_order

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98c.live_erased_argument_rejected

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98c.swapped_live_arguments_rejected

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98c.negative_targets_cfg

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98c.swapped_diagnostic

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98c.empty_candidates_diagnostic

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98c.live_erased_jump_check_rejected

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d1.cse_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d1.cse_validated
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d1.cse_cursor_validated
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d1.branch_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d1.branch_validated
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d1.branch_cursor_validated
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d1.wrong_immediate_rejected
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d1.clobbered_rejected
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d1.one_sided_join_rejected
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d1.reversed_branch_rejected

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d1.stale_cse_facts_rejected
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d1.loop_facts_validated

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d1.cse_reuses_r32
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d1.delayed_copy_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d1.delayed_copy_validated
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d1.delayed_copy_keeps_static
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d1.static_operand_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d1.static_operand_validated
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d1.static_operand_cursor_validated
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d1.static_operand_preserved
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d1.clobbering_loop_rejected
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d1.ne_true_refinement_rejected
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d1.parallel_overwrite_rejected
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d1.caller_callee_leak_rejected

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d1.literal_operand_emitRaw

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d1.literal_operand_validated

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d1.wrong_scalar_register_rejected

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d1.reuse_backtrack_emitRaw

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d1.reuse_backtrack_validated

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d2.pubkeyEq_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d2.pubkeyEq_validated
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d2.pubkeyEq_cursor_validated
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d2.tag_two_rejected
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d2.mixed_error_rejected
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d2.nonbit_return_rejected

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d2.literal_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d2.literal_validated
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d2.literal_return_cursor

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d2.negative_return_gates_rejected
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d2.negative_return_guard_facts
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d2.scalar_after_ctor_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98d2.scalar_after_ctor_validated

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e1.chain_failure
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e1.chain_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e1.chain_validated
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e1.alias_validated
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98f1.deepest_failure

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e1.store_validated

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e1.static_failure

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e1.indexed_facts_equivalent

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e1.helper_facts_equivalent

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e1.call_validated

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e1.delayed_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e1.delayed_validated
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98f1.short_deepest_failure
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98f1.short_reordered_deepest_failure

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e2.capture_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e2.capture_validated
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e2.capture_resume
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e2.recursive_saved_registers

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e2.scoped_outer_parameter
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e2.scoped_clobbers_rejected
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e2.scoped_slice

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e2.scoped_resume_parameter_rejected

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e2.outer_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e2.outer_resume_capture
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e2.outer_clobber_rejected
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e2.outer_backedge_rejected

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e2.outer_cursor_clobber_rejected
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e2.outer_cursor_backedge_rejected

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e2.outer_validated
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e2.outer_cursor_validated

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e2.nested_emitRaw

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e2.nested_validated

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e2.nested_cursor_validated

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e2.outer_scoped_entry_accepted

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e2.outer_scoped_clobber_entry_rejected

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e2.outer_scoped_backedge_entry_rejected

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e2.outer_ssa_backedge_entry_discriminates

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e2.nested_scoped_loop_entry

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98f2.matcher_emitRaw

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98f2.matcher_validated

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98f2.matcher_joined_resume

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98f2.incentives_emitRaw

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98f2.incentives_validated

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98f2.incentives_erased_join

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e3.register_replayCert
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e3.constant_replayCert
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e3.register_accepted
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e3.constant_accepted
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e3.wrong_size_rejected
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e3.wrong_offset_rejected
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e3.unknown_register_rejected
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e3.nonerased_state_rejected

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e2e.byte_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e2e.mask_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e2e.byte_validated
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e2e.mask_validated
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e2e.unmasked_rejected
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e2e.wrong_width_rejected

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e2e.mask_fact_transfers

#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e2eZeroStep.replay_zero_step
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e2eZeroStep.masked_zero_step_accepted
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98e2eZeroStep.unmasked_zero_step_rejected
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98f3c.unknown_first_replay
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98f3c.later_erased_join_accepted
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98f3c.live_erased_join_rejected
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98f3b.tail_wrapper_replay
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98f3b.tail_wrapper_accepted
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98f3b.wrong_tail_ret_rejected
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98f3b.failing_tail_chain_depth10_fast
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98dHelperMasks.positive_masks_and_replay_agree
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98dHelperMasks.replay_agrees_all_fixtures
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98dHelperMasks.forged_masks_rejected
#print axioms LeanSVM.Compiler.LowerTraceRegression.Step98dHelperMasks.rollback_reuses_facts
