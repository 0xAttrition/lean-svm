import LeanSVM.Compiler.LowerTrace
import LeanSVM.Verify.Hygiene

/-!
Kernel-verified regressions for observation-based join pruning and `.boolReg` fallback:
1. `deadArmBoolSlot`: a statically unreachable arm passing `.ctor 0 []` to a join must not
   poison a live `.reg` parameter slot via `mergeSlot`.
2. `deadNestedJp`: a `.jmp outer` inside a dead inner `.jp`'s body must not pin `outer` in
   `matchedJps` and abort outer backtracking.
3. `zeroFoldRollback`: a failed `attemptReplay` (zero-fold speculation) must preserve
   `lookedUpJps` so `chooseBlock` still tries subsequent candidate blocks when the fallback
   fails before reaching `.jmp`.
-/

namespace LeanSVM.Compiler.LowerTraceJoinPruningRegression

open LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerCertificate LeanSVM.Compiler.LowerABIEndToEnd

open Lean Meta Elab Tactic in
elab "kernel_refl_pruning" : tactic => do
  let goal ← getMainGoal
  let type ← instantiateMVars (← goal.getType)
  let some (_, _, rhs) := type.eq? | throwError "expected equality"
  goal.assign (← mkEqRefl rhs)
  replaceMainGoal []

/-- Dead arm 0 passes `.ctor 0 []` (bool candidate) to join 10 while live arm 1 passes `.reg 0`. -/
def deadArmBoolSlotCode : MonoCode :=
  .letBind 1 (.ctor 1 [])
    (.jp 10 [2] (.letBind 3 (.app ``UInt64.add [.var 2, .var 0]) (.ret 3))
      (.cases 1
        [(0, [], .letBind 4 (.ctor 0 []) (.jmp 10 [.var 4])),
         (1, [], .jmp 10 [.var 0])]
        none))

def deadArmBoolSlotSource : MonoProgram :=
  ⟨`deadArmBoolSlot, [⟨`deadArmBoolSlot, [0], deadArmBoolSlotCode⟩]⟩

def deadArmBoolSlotTarget : Program :=
  { entry := { name := "deadArmBoolSlot", params := #[0], isEntry := true, blocks := #[
      { id := 0, term := .jmp 1 #[0] },
      { id := 1, params := #[2], stmts := #[.binOp .add64 3 2 0], term := .ret 3 }] }
    rodata := ByteArray.empty }

/-- Outer join 10 has wrong candidate `bb2` (`sub64`) and right candidate `bb3` (`add64`).
    Dead inner join 11 has `bb1` jumping to `bb2` and `bb4` jumping to `bb3`. -/
def deadNestedJpCode : MonoCode :=
  .jp 10 [2] (.letBind 4 (.app ``UInt64.add [.var 2, .var 0]) (.ret 4))
    (.jp 11 [3] (.jmp 10 [.var 3]) (.ret 0))

def deadNestedJpSource : MonoProgram :=
  ⟨`deadNestedJp, [⟨`deadNestedJp, [0], deadNestedJpCode⟩]⟩

def deadNestedJpTarget : Program :=
  { entry := { name := "deadNestedJp", params := #[0], isEntry := true, blocks := #[
      { id := 0, term := .ret 0 },
      { id := 1, params := #[3], term := .jmp 2 #[3] },
      { id := 2, params := #[2], stmts := #[.binOp .sub64 4 2 0], term := .ret 4 },
      { id := 3, params := #[5], stmts := #[.binOp .add64 6 5 0], term := .ret 6 },
      { id := 4, params := #[7], term := .jmp 3 #[7] }] }
    rodata := ByteArray.empty }

/-- Zero-fold speculates on `letBind 7` then `jmp 10` at `bb1` inside `attemptReplay`. With
    `prune = false`, wrong candidate `bb2` is tried first, looks up `10` inside `attemptReplay`
    and rolls back. Then `replayStatic` at `bb0` fails immediately at `letBind 7` before reaching
    `.jmp 10`. Preserving `lookedUpJps` across rollback lets `chooseBlock` advance to `bb3`. -/
def zeroFoldRollbackCode : MonoCode :=
  .letBind 1 (.ctor 0 [])
    (.jp 10 [2] (.letBind 4 (.atom (.lit (.uint64 42))) (.ret 4))
      (.cases 1
        [(0, [], .letBind 7 (.atom (.lit (.uint64 1))) (.jmp 10 [.var 7])),
         (1, [], .ret 0)]
        none))

def zeroFoldRollbackSource : MonoProgram :=
  ⟨`zeroFoldRollback, [⟨`zeroFoldRollback, [0], zeroFoldRollbackCode⟩]⟩

def zeroFoldRollbackTarget : Program :=
  { entry := { name := "zeroFoldRollback", params := #[0], isEntry := true, blocks := #[
      { id := 0, term := .jmp 1 #[] },
      { id := 1, stmts := #[.constImm 7 1], term := .jmp 3 #[7] },
      { id := 2, params := #[2], stmts := #[.constImm 4 42], term := .ret 4 },
      { id := 3, params := #[5], stmts := #[.constImm 6 42], term := .ret 6 }] }
    rodata := ByteArray.empty }

open Lean Elab Term in
elab "dead_arm_bool_slot_ev" : term => do
  match LowerTrace.emitRaw deadArmBoolSlotSource.entry deadArmBoolSlotTarget
      deadArmBoolSlotSource [] with
  | .error msg => throwError "deadArmBoolSlot: {msg}"
  | .ok ev => return toExpr ev

open Lean Elab Term in
elab "dead_nested_jp_ev" : term => do
  match LowerTrace.emitRaw deadNestedJpSource.entry deadNestedJpTarget
      deadNestedJpSource [] with
  | .error msg => throwError "deadNestedJp: {msg}"
  | .ok ev => return toExpr ev

open Lean Elab Term in
elab "zero_fold_rollback_ev" : term => do
  match LowerTrace.emitRaw zeroFoldRollbackSource.entry zeroFoldRollbackTarget
      zeroFoldRollbackSource [] false with
  | .error msg => throwError "zeroFoldRollback: {msg}"
  | .ok ev => return toExpr ev

def deadArmBoolSlotEv : LowerEvidence := dead_arm_bool_slot_ev
def deadNestedJpEv : LowerEvidence := dead_nested_jp_ev
def zeroFoldRollbackEv : LowerEvidence := zero_fold_rollback_ev

theorem deadArmBoolSlot_emitRaw :
    LowerTrace.emitRaw deadArmBoolSlotSource.entry deadArmBoolSlotTarget
      deadArmBoolSlotSource [] = .ok deadArmBoolSlotEv := by
  kernel_refl_pruning

theorem deadArmBoolSlot_validated :
    validateLowerProgramABI deadArmBoolSlotSource [] deadArmBoolSlotTarget
      deadArmBoolSlotEv.lowerCert = true := by
  decide +kernel

theorem deadNestedJp_emitRaw :
    LowerTrace.emitRaw deadNestedJpSource.entry deadNestedJpTarget
      deadNestedJpSource [] = .ok deadNestedJpEv := by
  kernel_refl_pruning

theorem deadNestedJp_validated :
    validateLowerProgramABI deadNestedJpSource [] deadNestedJpTarget
      deadNestedJpEv.lowerCert = true := by
  decide +kernel

theorem zeroFoldRollback_emitRaw :
    LowerTrace.emitRaw zeroFoldRollbackSource.entry zeroFoldRollbackTarget
      zeroFoldRollbackSource [] false = .ok zeroFoldRollbackEv := by
  kernel_refl_pruning

theorem zeroFoldRollback_validated :
    validateLowerProgramABI zeroFoldRollbackSource [] zeroFoldRollbackTarget
      zeroFoldRollbackEv.lowerCert = true := by
  decide +kernel

end LeanSVM.Compiler.LowerTraceJoinPruningRegression

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerTraceJoinPruningRegression."

#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.deadArmBoolSlot_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.deadArmBoolSlot_validated
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.deadNestedJp_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.deadNestedJp_validated
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.zeroFoldRollback_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.zeroFoldRollback_validated
