import LeanSVM.Compiler.LowerTrace

/-!
Step 91 records the production prefixes before changing replay. The suffixes are small,
closed stand-ins for the handlers' remaining logic. No production lowering runs here.
The frozen error predicates contain literal messages, independently of future replay changes.
-/
namespace LeanSVM.Compiler.LowerTraceRegression

open LeanSVM LowerSource LowerCertificate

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
  let some (_, _, rhs) := (← goal.getType).eq? | throwError "expected equality"
  goal.assign (← mkEqRefl rhs)
  replaceMainGoal []

theorem evil_loop_entry_rejected_before :
    EvilRejectedBefore (LowerTrace.emitRaw evilSource.entry evilTarget evilSource []) := by
  unfold EvilRejectedBefore
  kernel_refl_before

theorem governance_zero_prefix_rejected_before :
    GovernanceRejectedBefore
      (LowerTrace.emitRaw governanceSource.entry governanceTarget governanceSource []) := by
  unfold GovernanceRejectedBefore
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

end LeanSVM.Compiler.LowerTraceRegression

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerTraceRegression."
