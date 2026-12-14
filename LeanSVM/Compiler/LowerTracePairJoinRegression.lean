import LeanSVM.Compiler.LowerTraceToExpr
import LeanSVM.Verify.Hygiene

/-!
Positive and negative regressions for 3-register pair-valued inline return joins
(`LowerPairJoinReturn`, `LowerControl.checkJoinedPairCases`, Ref #69, #70).
-/

namespace LeanSVM.Compiler.LowerTracePairJoinRegression

open LeanSVM.Compiler LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerABIEndToEnd LeanSVM.Compiler.LowerPairJoinReturn

/-- Entry calls an inline helper returning `SvmStep (UInt64 × UInt64)`:
    when `x == 0` it returns `.ok (10, 20)` else `.err 7`. Entry matches the result and
    returns either `a` (from `.ok (a, b)`) or `e` (from `.err e`). -/
def pairJoinSource : MonoProgram :=
  ⟨`entry, [
    ⟨`entry, [0],
      .letBind 1 (.app `pairHelper [.var 0])
        (.cases 1 [
          (0, [2, 3], .cases 2 [(LowerSource.pairTag, [4, 5], .ret 4)] none),
          (1, [6, 7], .ret 6)
        ] none)⟩,
    ⟨`pairHelper, [8],
      .cases 8 [(0, [],
          .letBind 9 (.app `UInt64.add [.var 8, .var 8])
            (.letBind 10 (.app `UInt64.sub [.var 9, .var 8])
              (.letBind 11 (.ctor LowerSource.pairTag [.var 9, .var 10])
                (.letBind 12 (.ctor 0 [.var 11, .erased]) (.ret 12)))))]
        (some (.letBind 13 (.app `UInt64.add [.var 8, .var 8])
          (.letBind 14 (.ctor 1 [.var 13, .erased]) (.ret 14))))⟩]⟩

def pairJoinTarget : Program :=
  { entry := { name := "entry", params := #[0], isEntry := true, blocks := #[
      { id := 0, term := .brCmpImm .eq 0 0 1 #[] 2 #[] },
      { id := 1, stmts := #[.binOp .add64 1 0 0, .binOp .sub64 2 1 0, .constImm 3 0],
        term := .jmp 3 #[3, 1, 2] },
      { id := 2, stmts := #[.binOp .add64 4 0 0, .constImm 5 0, .constImm 6 1],
        term := .jmp 3 #[6, 4, 5] },
      { id := 3, params := #[7, 8, 9], term := .brCmpImm .eq 7 0 4 #[] 5 #[] },
      { id := 4, term := .ret 8 },
      { id := 5, term := .ret 8 }] }
    helpers := #[]
    rodata := ByteArray.empty }

def pairJoinEvidence? : Option LowerEvidence :=
  match LowerTrace.emitRaw pairJoinSource.entry pairJoinTarget pairJoinSource [] with
  | .ok ev => some ev
  | .error _ => none

theorem pair_join_replay : pairJoinEvidence?.isSome = true := by
  decide +kernel

theorem pair_join_accepted :
    (match pairJoinEvidence? with
      | some ev => validateLowerProgramABI pairJoinSource [] pairJoinTarget ev.lowerCert .exactHost
      | none => false) = true := by
  decide +kernel

theorem pair_join_both_arms_present :
    (match pairJoinEvidence? with
      | some ev =>
        let ctx : LowerCtx := ⟨pairJoinSource, [], pairJoinTarget, ev.lowerCert⟩
        ev.lowerCert.nodes.toList.any (fun n => checkPairJoinOkReturn ctx n) &&
        ev.lowerCert.nodes.toList.any (fun n => checkPairJoinErrReturn ctx n)
      | none => false) = true := by
  decide +kernel

/-- Negative regression 1: ok arm passing wrong tag `1` instead of `0` is rejected. -/
def pairJoinBadOkTagTarget : Program :=
  { pairJoinTarget with
    entry := { pairJoinTarget.entry with
      blocks := pairJoinTarget.entry.blocks.map fun b =>
        if b.id == 1 then
          { b with stmts := #[.binOp .add64 1 0 0, .binOp .sub64 2 1 0, .constImm 3 1] }
        else b } }

theorem pair_join_bad_ok_tag_rejected :
    (match pairJoinEvidence? with
      | some ev =>
        validateLowerProgramABI pairJoinSource [] pairJoinBadOkTagTarget ev.lowerCert .exactHost
      | none => true) = false := by
  decide +kernel

/-- Negative regression 2: err arm passing wrong tag `0` instead of `1` is rejected. -/
def pairJoinBadErrTagTarget : Program :=
  { pairJoinTarget with
    entry := { pairJoinTarget.entry with
      blocks := pairJoinTarget.entry.blocks.map fun b =>
        if b.id == 2 then
          { b with stmts := #[.binOp .add64 4 0 0, .constImm 5 0, .constImm 6 0] }
        else b } }

theorem pair_join_bad_err_tag_rejected :
    (match pairJoinEvidence? with
      | some ev =>
        validateLowerProgramABI pairJoinSource [] pairJoinBadErrTagTarget ev.lowerCert .exactHost
      | none => true) = false := by
  decide +kernel

/-- Negative regression 3: swapped pair arguments `(b, a)` in ok jump are rejected. -/
def pairJoinSwappedOkArgsTarget : Program :=
  { pairJoinTarget with
    entry := { pairJoinTarget.entry with
      blocks := pairJoinTarget.entry.blocks.map fun b =>
        if b.id == 1 then { b with term := .jmp 3 #[3, 2, 1] } else b } }

theorem pair_join_swapped_ok_args_rejected :
    (match pairJoinEvidence? with
      | some ev =>
        validateLowerProgramABI pairJoinSource [] pairJoinSwappedOkArgsTarget ev.lowerCert .exactHost
      | none => true) = false := by
  decide +kernel

/-- Negative regression 4: missing dst binding in resume node is rejected. -/
theorem pair_join_missing_dst_rejected :
    (match pairJoinEvidence? with
      | some ev =>
        let ctx : LowerCtx := ⟨pairJoinSource, [], pairJoinTarget, ev.lowerCert⟩
        match ev.lowerCert.nodes.toList.find? (fun n => checkPairJoinOkReturn ctx n) with
        | some n =>
          match n.kont with
          | .direct (some (j, dst)) =>
            let badNodes := ctx.cert.nodes.map fun m =>
              if m.id == j then
                { m with varMap := m.varMap.filter fun p => p.1 != dst }
              else m
            checkPairJoinOkReturn { ctx with cert := { ctx.cert with nodes := badNodes } } n
          | _ => true
        | none => true
      | none => true) = false := by
  decide +kernel

/-- Negative regression 5: join-block branch checking wrong register is rejected. -/
def pairJoinBadBranchRegTarget : Program :=
  { pairJoinTarget with
    entry := { pairJoinTarget.entry with
      blocks := pairJoinTarget.entry.blocks.map fun b =>
        if b.id == 3 then { b with term := .brCmpImm .eq 8 0 4 #[] 5 #[] } else b } }

theorem pair_join_bad_branch_reg_rejected :
    (match pairJoinEvidence? with
      | some ev =>
        validateLowerProgramABI pairJoinSource [] pairJoinBadBranchRegTarget ev.lowerCert .exactHost
      | none => true) = false := by
  decide +kernel

/-- Regression (Astra E2 P2): recursive inline loop returning `SvmStep (UInt64 × UInt64)`
    through a 3-register pair join block (`.loop` unwind + `checkPairJoinReturn` in `checkBase`). -/
def recPairJoinSource : MonoProgram :=
  ⟨`entry, [
    ⟨`entry, [0],
      .letBind 1 (.app `recPair [.var 0])
        (.cases 1 [
          (0, [2, 3], .cases 2 [(LowerSource.pairTag, [4, 5], .ret 4)] none),
          (1, [6, 7], .ret 6)
        ] none)⟩,
    ⟨`recPair, [8],
      .cases 8 [
        (0, [],
          .letBind 9 (.app `UInt64.add [.var 8, .var 8])
            (.letBind 10 (.app `UInt64.sub [.var 9, .var 8])
              (.letBind 11 (.ctor LowerSource.pairTag [.var 9, .var 10])
                (.letBind 12 (.ctor 0 [.var 11, .erased]) (.ret 12))))),
        (1, [],
          .letBind 13 (.app `UInt64.add [.var 8, .var 8])
            (.letBind 14 (.ctor 1 [.var 13, .erased]) (.ret 14)))
      ] (some (.letBind 17 (.atom (.lit (.uint64 1)))
        (.letBind 15 (.app `UInt64.sub [.var 8, .var 17])
          (.letBind 16 (.app `recPair [.var 15]) (.ret 16)))))⟩]⟩

def recPairJoinTarget : Program :=
  { entry := { name := "entry", params := #[0], isEntry := true, blocks := #[
      { id := 0, term := .jmp 1 #[0] },
      { id := 1, params := #[1], term := .brCmpImm .eq 1 0 2 #[] 3 #[] },
      { id := 2, stmts := #[.binOp .add64 2 1 1, .binOp .sub64 3 2 1, .constImm 4 0],
        term := .jmp 6 #[4, 2, 3] },
      { id := 3, term := .brCmpImm .eq 1 1 4 #[] 5 #[] },
      { id := 4, stmts := #[.binOp .add64 5 1 1, .constImm 6 0, .constImm 7 1],
        term := .jmp 6 #[7, 5, 6] },
      { id := 5, stmts := #[.constImm 8 1, .binOp .sub64 9 1 8], term := .jmp 1 #[9] },
      { id := 6, params := #[10, 11, 12], term := .brCmpImm .eq 10 0 7 #[] 8 #[] },
      { id := 7, term := .ret 11 },
      { id := 8, term := .ret 11 }] }
    helpers := #[]
    rodata := ByteArray.empty }

theorem recursive_pair_join_accepted :
    (match LowerTrace.emitRaw recPairJoinSource.entry recPairJoinTarget
        recPairJoinSource [] false with
      | .ok ev =>
        validateLowerProgramABI recPairJoinSource [] recPairJoinTarget ev.lowerCert .exactHost
      | .error _ => false) = true := by
  decide +kernel

end LeanSVM.Compiler.LowerTracePairJoinRegression

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerTracePairJoinRegression."

#print axioms LeanSVM.Compiler.LowerTracePairJoinRegression.pair_join_replay
#print axioms LeanSVM.Compiler.LowerTracePairJoinRegression.pair_join_accepted
#print axioms LeanSVM.Compiler.LowerTracePairJoinRegression.pair_join_both_arms_present
#print axioms LeanSVM.Compiler.LowerTracePairJoinRegression.pair_join_bad_ok_tag_rejected
#print axioms LeanSVM.Compiler.LowerTracePairJoinRegression.pair_join_bad_err_tag_rejected
#print axioms LeanSVM.Compiler.LowerTracePairJoinRegression.pair_join_swapped_ok_args_rejected
#print axioms LeanSVM.Compiler.LowerTracePairJoinRegression.pair_join_missing_dst_rejected
#print axioms LeanSVM.Compiler.LowerTracePairJoinRegression.pair_join_bad_branch_reg_rejected
#print axioms LeanSVM.Compiler.LowerTracePairJoinRegression.recursive_pair_join_accepted
