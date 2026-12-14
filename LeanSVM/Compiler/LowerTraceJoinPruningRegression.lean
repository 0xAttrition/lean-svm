import LeanSVM.Compiler.LowerTraceToExpr
import LeanSVM.Verify.Hygiene

/-!
Kernel-verified regressions for observation-based join pruning, lexical join scoping,
and targeted `.boolReg` slot downgrade:
1. `deadArmBoolSlot`: a statically unreachable arm passing `.ctor 0 []` to a join must not
   poison a live `.reg` parameter slot via `mergeSlot`.
2. `wideMixedBoolSlot`: with 4+ inferred `.boolReg` slots, targeted `failedBoolSlots`
   downgrades only the mismatched `.reg` slot in a single retry, accepting mixed layouts
   such as `[.reg, .boolReg, .boolReg, .boolReg]`.
3. `deadNestedJp`: a `.jmp outer` inside a dead inner `.jp`'s body must not pin `outer` in
   `matchedJps` and abort outer backtracking.
4. `inlineCalleeSameJpId`: an inline callee reusing a dead inner join's ID must not leak
   `matchedJps` into the caller's scope and falsely mark the caller's dead join live.
5. `zeroFoldRollback`: a failed `attemptReplay` (zero-fold speculation) must preserve
   `lookedUpJps` so `chooseBlock` still tries subsequent candidate blocks when the fallback
   fails on a non-atom binding (`UInt64.add`) before reaching `.jmp`.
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

/-- 4 inferred `.boolReg` slots inside an inline callee where live arm passes
    `[.reg, .boolReg, .boolReg, .boolReg]`. -/
def wideMixedBoolSlotCallee : MonoCode :=
  .letBind 1 (.ctor 1 [])
    (.jp 10 [2, 3, 4, 5] (.letBind 9 (.app ``UInt64.add [.var 2, .var 0]) (.ret 9))
      (.cases 1
        [(0, [], .letBind 7 (.ctor 0 []) (.jmp 10 [.var 7, .var 7, .var 7, .var 7])),
         (1, [], .letBind 8 (.ctor 1 []) (.jmp 10 [.var 0, .var 8, .var 8, .var 8]))]
        none))

def wideMixedBoolSlotSource : MonoProgram :=
  ⟨`wideMixedBoolSlot,
    [⟨`wideMixedBoolSlot, [0], .letBind 20 (.app `wideCallee [.var 0]) (.ret 20)⟩,
     ⟨`wideCallee, [0], wideMixedBoolSlotCallee⟩]⟩

def wideMixedBoolSlotTarget : Program :=
  { entry := { name := "wideMixedBoolSlot", params := #[0], isEntry := true, blocks := #[
      { id := 0, stmts := #[.constImm 8 1], term := .jmp 1 #[0, 8, 8, 8] },
      { id := 1, params := #[2, 3, 4, 5], stmts := #[.binOp .add64 9 2 0], term := .ret 9 }] }
    rodata := ByteArray.empty }

/-- Same 4-slot mixed layout preceded by an empty zero-fold jump (`bb0 -> bb2 -> bb1`),
    verifying failed static speculation does not record `.ctorTag` args as bool mismatches. -/
def foldedWideBoolTarget : Program :=
  { entry := { name := "wideMixedBoolSlot", params := #[0], isEntry := true, blocks := #[
      { id := 0, term := .jmp 2 #[] },
      { id := 1, params := #[2, 3, 4, 5], stmts := #[.binOp .add64 9 2 0], term := .ret 9 },
      { id := 2, stmts := #[.constImm 8 1], term := .jmp 1 #[0, 8, 8, 8] }] }
    rodata := ByteArray.empty }

/-- Lexical shadowing: inner `.jp 10` jumps in its body to outer `.jp 10`. Distinct scope IDs
    ensure outer `10` keeps its lookup observation across inner `chooseBlock`. -/
def shadowSameJpCode : MonoCode :=
  .jp 10 [2] (.letBind 4 (.app ``UInt64.add [.var 2, .var 0]) (.ret 4))
    (.jp 10 [3] (.jmp 10 [.var 3]) (.jmp 10 [.var 0]))

def shadowSameJpSource : MonoProgram :=
  ⟨`shadowSameJp, [⟨`shadowSameJp, [0], shadowSameJpCode⟩]⟩

def shadowSameJpTarget : Program :=
  { entry := { name := "shadowSameJp", params := #[0], isEntry := true, blocks := #[
      { id := 0, term := .jmp 1 #[0] },
      { id := 1, params := #[3], term := .jmp 2 #[3] },
      { id := 2, params := #[2], stmts := #[.binOp .add64 4 2 0], term := .ret 4 }] }
    rodata := ByteArray.empty }

/-- Three nested shadowed `.jp 10` binders: innermost jumps to middle, middle jumps to outermost.
    Transitive `jpClosure` ensures outermost `10` stays marked looked-up across nested scopes. -/
def tripleShadowSameJpCode : MonoCode :=
  .jp 10 [2] (.letBind 4 (.app ``UInt64.add [.var 2, .var 0]) (.ret 4))
    (.jp 10 [3] (.jmp 10 [.var 3])
      (.jp 10 [5] (.jmp 10 [.var 5]) (.jmp 10 [.var 0])))

def tripleShadowSameJpSource : MonoProgram :=
  ⟨`tripleShadowSameJp, [⟨`tripleShadowSameJp, [0], tripleShadowSameJpCode⟩]⟩

def tripleShadowSameJpTarget : Program :=
  { entry := { name := "tripleShadowSameJp", params := #[0], isEntry := true, blocks := #[
      { id := 0, term := .jmp 1 #[0] },
      { id := 1, params := #[5], term := .jmp 2 #[5] },
      { id := 2, params := #[3], term := .jmp 3 #[3] },
      { id := 3, params := #[2], stmts := #[.binOp .add64 4 2 0], term := .ret 4 }] }
    rodata := ByteArray.empty }

/-- Void `SolanaM Unit` helper call (`Stmt.call none`) returning `.ctorTag 0 [.erased, .erased]`
    with a dummy `constImm r 0` + `ret r` (matching `LeanSVM.CPI.zeroWords`). -/
def erasedUnitHelperCode : MonoCode :=
  .letBind 2 (.ctor 0 [.erased, .erased]) (.ret 2)

def erasedUnitCallerCode : MonoCode :=
  .letBind 1 (.app `unitHelper [.var 0, .erased])
    (.cases 1 [(0, [3, 4], .ret 0)] none)

def erasedUnitHelperSource : MonoProgram :=
  ⟨`erasedUnitCaller,
    [⟨`erasedUnitCaller, [0], erasedUnitCallerCode⟩,
     ⟨`unitHelper, [5, 6], erasedUnitHelperCode⟩]⟩

def erasedUnitHelperTarget : Program :=
  { entry := { name := "erasedUnitCaller", params := #[0], isEntry := true, blocks := #[
      { id := 0, stmts := #[.call none "fn_unit_" #[0]], term := .ret 0 }] },
    helpers := #[{
      name := "unitHelper", labelPrefix := "fn_unit_", params := #[5], isEntry := false,
      blocks := #[{ id := 0, stmts := #[.constImm 7 0], term := .ret 7 }] }],
    rodata := ByteArray.empty }

/-- Depth-10 chain of pure atom bindings over 10 empty-arg jumps ending in `.unreach`.
    Without `jumpValueRetriesLeft`, speculation explores `C(20, 10) = 184,756` terminal paths. -/
def jumpValueChainCode : Nat → MonoCode
  | 0 => .unreach
  | k + 1 => .letBind (k + 1) (.atom (.lit (.uint64 0))) (jumpValueChainCode k)

def jumpValueChainSource : MonoProgram :=
  ⟨`jumpValueChain, [⟨`jumpValueChain, [0], jumpValueChainCode 10⟩]⟩

def jumpValueChainTarget : Program :=
  let blks := (List.range 10).map (fun i => ({ id := i, term := .jmp (i + 1) #[] } : Block)) ++
    [({ id := 10, term := .ret 0 } : Block)]
  { entry := { name := "jumpValueChain", params := #[0], isEntry := true, blocks := blks.toArray },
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

/-- Inline callee matches its own join 11 before returning. Caller's dead join 11 must remain
    dead so `.jmp 10` inside caller's dead join 11 does not pin outer join 10. -/
def inlineCalleeCode : MonoCode :=
  .jp 11 [8] (.ret 8) (.jmp 11 [.var 0])

def inlineCalleeSameJpCode : MonoCode :=
  .jp 10 [2] (.letBind 4 (.app ``UInt64.add [.var 2, .var 0]) (.ret 4))
    (.jp 11 [3] (.jmp 10 [.var 3])
      (.letBind 9 (.app `inlineCallee [.var 0]) (.ret 9)))

def inlineCalleeSameJpSource : MonoProgram :=
  ⟨`inlineCalleeSameJp,
    [⟨`inlineCalleeSameJp, [0], inlineCalleeSameJpCode⟩,
     ⟨`inlineCallee, [0], inlineCalleeCode⟩]⟩

def inlineCalleeSameJpTarget : Program :=
  { entry := { name := "inlineCalleeSameJp", params := #[0], isEntry := true, blocks := #[
      { id := 0, term := .jmp 5 #[0] },
      { id := 1, params := #[3], term := .jmp 2 #[3] },
      { id := 2, params := #[2], stmts := #[.binOp .sub64 4 2 0], term := .ret 4 },
      { id := 3, params := #[5], stmts := #[.binOp .add64 6 5 0], term := .ret 6 },
      { id := 4, params := #[7], term := .jmp 3 #[7] },
      { id := 5, params := #[8], term := .ret 8 }] }
    rodata := ByteArray.empty }

/-- Zero-fold speculates on `UInt64.add` then `jmp 10` at `bb1` inside `attemptReplay`. With
    `prune = false`, wrong candidate `bb2` is tried first, looks up `10` inside `attemptReplay`
    and rolls back. Then `replayStatic` at `bb0` fails immediately on `UInt64.add` before
    reaching `.jmp 10`. Preserving `lookedUpJps` across rollback lets `chooseBlock` try `bb3`. -/
def zeroFoldRollbackCode : MonoCode :=
  .letBind 1 (.ctor 0 [])
    (.jp 10 [2] (.letBind 4 (.atom (.lit (.uint64 42))) (.ret 4))
      (.cases 1
        [(0, [], .letBind 7 (.app ``UInt64.add [.var 0, .var 0]) (.jmp 10 [.var 7])),
         (1, [], .ret 0)]
        none))

def zeroFoldRollbackSource : MonoProgram :=
  ⟨`zeroFoldRollback, [⟨`zeroFoldRollback, [0], zeroFoldRollbackCode⟩]⟩

def zeroFoldRollbackTarget : Program :=
  { entry := { name := "zeroFoldRollback", params := #[0], isEntry := true, blocks := #[
      { id := 0, term := .jmp 1 #[] },
      { id := 1, stmts := #[.binOp .add64 7 0 0], term := .jmp 3 #[7] },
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
elab "wide_mixed_bool_slot_ev" : term => do
  match LowerTrace.emitRaw wideMixedBoolSlotSource.entry wideMixedBoolSlotTarget
      wideMixedBoolSlotSource [] with
  | .error msg => throwError "wideMixedBoolSlot: {msg}"
  | .ok ev => return toExpr ev

open Lean Elab Term in
elab "dead_nested_jp_ev" : term => do
  match LowerTrace.emitRaw deadNestedJpSource.entry deadNestedJpTarget
      deadNestedJpSource [] with
  | .error msg => throwError "deadNestedJp: {msg}"
  | .ok ev => return toExpr ev

open Lean Elab Term in
elab "inline_callee_same_jp_ev" : term => do
  match LowerTrace.emitRaw inlineCalleeSameJpSource.entry inlineCalleeSameJpTarget
      inlineCalleeSameJpSource [] with
  | .error msg => throwError "inlineCalleeSameJp: {msg}"
  | .ok ev => return toExpr ev

open Lean Elab Term in
elab "zero_fold_rollback_ev" : term => do
  match LowerTrace.emitRaw zeroFoldRollbackSource.entry zeroFoldRollbackTarget
      zeroFoldRollbackSource [] false with
  | .error msg => throwError "zeroFoldRollback: {msg}"
  | .ok ev => return toExpr ev

open Lean Elab Term in
elab "folded_wide_bool_ev" : term => do
  match LowerTrace.emitRaw wideMixedBoolSlotSource.entry foldedWideBoolTarget
      wideMixedBoolSlotSource [] with
  | .error msg => throwError "foldedWideBool: {msg}"
  | .ok ev => return toExpr ev

open Lean Elab Term in
elab "shadow_same_jp_ev" : term => do
  match LowerTrace.emitRaw shadowSameJpSource.entry shadowSameJpTarget
      shadowSameJpSource [] with
  | .error msg => throwError "shadowSameJp: {msg}"
  | .ok ev => return toExpr ev

open Lean Elab Term in
elab "triple_shadow_same_jp_ev" : term => do
  match LowerTrace.emitRaw tripleShadowSameJpSource.entry tripleShadowSameJpTarget
      tripleShadowSameJpSource [] with
  | .error msg => throwError "tripleShadowSameJp: {msg}"
  | .ok ev => return toExpr ev

open Lean Elab Term in
elab "erased_unit_helper_ev" : term => do
  match LowerTrace.emitRaw erasedUnitHelperSource.entry erasedUnitHelperTarget
      erasedUnitHelperSource [] with
  | .error msg => throwError "erasedUnitHelper: {msg}"
  | .ok ev => return toExpr ev

def deadArmBoolSlotEv : LowerEvidence := dead_arm_bool_slot_ev
def wideMixedBoolSlotEv : LowerEvidence := wide_mixed_bool_slot_ev
def foldedWideBoolEv : LowerEvidence := folded_wide_bool_ev
def shadowSameJpEv : LowerEvidence := shadow_same_jp_ev
def tripleShadowSameJpEv : LowerEvidence := triple_shadow_same_jp_ev
def erasedUnitHelperEv : LowerEvidence := erased_unit_helper_ev
def deadNestedJpEv : LowerEvidence := dead_nested_jp_ev
def inlineCalleeSameJpEv : LowerEvidence := inline_callee_same_jp_ev
def zeroFoldRollbackEv : LowerEvidence := zero_fold_rollback_ev

theorem deadArmBoolSlot_emitRaw :
    LowerTrace.emitRaw deadArmBoolSlotSource.entry deadArmBoolSlotTarget
      deadArmBoolSlotSource [] = .ok deadArmBoolSlotEv := by
  kernel_refl_pruning

theorem deadArmBoolSlot_validated :
    validateLowerProgramABI deadArmBoolSlotSource [] deadArmBoolSlotTarget
      deadArmBoolSlotEv.lowerCert = true := by
  decide +kernel

theorem wideMixedBoolSlot_emitRaw :
    LowerTrace.emitRaw wideMixedBoolSlotSource.entry wideMixedBoolSlotTarget
      wideMixedBoolSlotSource [] = .ok wideMixedBoolSlotEv := by
  kernel_refl_pruning

theorem wideMixedBoolSlot_validated :
    validateLowerProgramABI wideMixedBoolSlotSource [] wideMixedBoolSlotTarget
      wideMixedBoolSlotEv.lowerCert = true := by
  decide +kernel

theorem deadNestedJp_emitRaw :
    LowerTrace.emitRaw deadNestedJpSource.entry deadNestedJpTarget
      deadNestedJpSource [] = .ok deadNestedJpEv := by
  kernel_refl_pruning

theorem deadNestedJp_validated :
    validateLowerProgramABI deadNestedJpSource [] deadNestedJpTarget
      deadNestedJpEv.lowerCert = true := by
  decide +kernel

theorem inlineCalleeSameJp_emitRaw :
    LowerTrace.emitRaw inlineCalleeSameJpSource.entry inlineCalleeSameJpTarget
      inlineCalleeSameJpSource [] = .ok inlineCalleeSameJpEv := by
  kernel_refl_pruning

theorem inlineCalleeSameJp_validated :
    validateLowerProgramABI inlineCalleeSameJpSource [] inlineCalleeSameJpTarget
      inlineCalleeSameJpEv.lowerCert = true := by
  decide +kernel

theorem zeroFoldRollback_emitRaw :
    LowerTrace.emitRaw zeroFoldRollbackSource.entry zeroFoldRollbackTarget
      zeroFoldRollbackSource [] false = .ok zeroFoldRollbackEv := by
  kernel_refl_pruning

theorem zeroFoldRollback_validated :
    validateLowerProgramABI zeroFoldRollbackSource [] zeroFoldRollbackTarget
      zeroFoldRollbackEv.lowerCert = true := by
  decide +kernel

theorem foldedWideBool_emitRaw :
    LowerTrace.emitRaw wideMixedBoolSlotSource.entry foldedWideBoolTarget
      wideMixedBoolSlotSource [] = .ok foldedWideBoolEv := by
  kernel_refl_pruning

theorem foldedWideBool_validated :
    validateLowerProgramABI wideMixedBoolSlotSource [] foldedWideBoolTarget
      foldedWideBoolEv.lowerCert = true := by
  decide +kernel

theorem shadowSameJp_emitRaw :
    LowerTrace.emitRaw shadowSameJpSource.entry shadowSameJpTarget
      shadowSameJpSource [] = .ok shadowSameJpEv := by
  kernel_refl_pruning

theorem shadowSameJp_validated :
    validateLowerProgramABI shadowSameJpSource [] shadowSameJpTarget
      shadowSameJpEv.lowerCert = true := by
  decide +kernel

theorem tripleShadowSameJp_emitRaw :
    LowerTrace.emitRaw tripleShadowSameJpSource.entry tripleShadowSameJpTarget
      tripleShadowSameJpSource [] = .ok tripleShadowSameJpEv := by
  kernel_refl_pruning

theorem tripleShadowSameJp_validated :
    validateLowerProgramABI tripleShadowSameJpSource [] tripleShadowSameJpTarget
      tripleShadowSameJpEv.lowerCert = true := by
  decide +kernel

theorem erasedUnitHelper_emitRaw :
    LowerTrace.emitRaw erasedUnitHelperSource.entry erasedUnitHelperTarget
      erasedUnitHelperSource [] = .ok erasedUnitHelperEv := by
  kernel_refl_pruning

theorem erasedUnitHelper_validated :
    validateLowerProgramABI erasedUnitHelperSource [] erasedUnitHelperTarget
      erasedUnitHelperEv.lowerCert = true := by
  decide +kernel

theorem jumpValueChain_depth10_fast :
    (LowerTrace.emitRaw jumpValueChainSource.entry jumpValueChainTarget
      jumpValueChainSource []).isOk = false := by
  decide +kernel

end LeanSVM.Compiler.LowerTraceJoinPruningRegression

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerTraceJoinPruningRegression."

#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.deadArmBoolSlot_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.deadArmBoolSlot_validated
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.wideMixedBoolSlot_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.wideMixedBoolSlot_validated
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.foldedWideBool_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.foldedWideBool_validated
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.shadowSameJp_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.shadowSameJp_validated
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.tripleShadowSameJp_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.tripleShadowSameJp_validated
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.erasedUnitHelper_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.erasedUnitHelper_validated
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.jumpValueChain_depth10_fast
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.deadNestedJp_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.deadNestedJp_validated
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.inlineCalleeSameJp_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.inlineCalleeSameJp_validated
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.zeroFoldRollback_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.zeroFoldRollback_validated
