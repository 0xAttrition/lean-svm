import LeanSVM.Compiler.LowerTraceToExpr
import LeanSVM.Compiler.LowerScalarJoin
import LeanSVM.Verify.Hygiene

/-!
Closed sibling regression suite for checked single-register scalar return joins
(`LowerScalarJoin`, Ref #69, #70). Covers positive replay + ABI validation and
six targeted negative mutations without rebuilding `LowerTraceRegression.lean`.
-/

namespace LeanSVM.Compiler.LowerTraceScalarJoinRegression

open LeanSVM LowerSource LowerCertificate LowerIRBridge
open LeanSVM.Compiler.LowerScalarJoin LeanSVM.Compiler.LowerABIEndToEnd

/-- Minimal inlined scalar-return helper modeled on `validAdapterSize` in `OracleAdapter`:
    both branches return a UInt64 scalar in distinct registers and jump to a single-param
    join block `bb3(r6)`, after which the caller uses the joined scalar. -/
def helperBody : MonoCode :=
  .letBind 2 (.atom (.lit (.uint64 0)))
    (.letBind 3 (.app `UInt64.decEq [.var 0, .var 2])
      (.cases 3 [
        (0, [], .letBind 4 (.atom (.lit (.uint64 11))) (.ret 4)),
        (1, [], .letBind 5 (.atom (.lit (.uint64 22))) (.ret 5))
      ] none))

def callerBody : MonoCode :=
  .letBind 1 (.app `scalarHelper [.var 0])
    (.letBind 2 (.atom (.lit (.uint64 1)))
      (.letBind 3 (.app `UInt64.add [.var 1, .var 2]) (.ret 3)))

def scalarJoinSource : MonoProgram :=
  ⟨`entry, [
    ⟨`entry, [0], callerBody⟩,
    ⟨`scalarHelper, [0], helperBody⟩]⟩

def scalarJoinTarget : Program :=
  { entry := { name := "entry", params := #[0], isEntry := true, blocks := #[
      { id := 0, stmts := #[.constImm 1 0, .cmp .eq 2 0 1],
        term := .brCmpImm .eq 2 0 1 #[] 2 #[] },
      { id := 1, stmts := #[.constImm 4 11], term := .jmp 3 #[4] },
      { id := 2, stmts := #[.constImm 5 22], term := .jmp 3 #[5] },
      { id := 3, params := #[6], stmts := #[.constImm 7 1, .binOp .add64 8 6 7],
        term := .ret 8 }] }
    helpers := #[]
    rodata := ByteArray.empty }

def scalarJoinEmit : Except String LowerEvidence :=
  LowerTrace.emitRaw scalarJoinSource.entry scalarJoinTarget scalarJoinSource [] false

theorem scalar_join_replay : scalarJoinEmit.isOk = true := by
  decide +kernel

theorem scalar_join_accepted :
    (match scalarJoinEmit with
      | .ok ev => validateLowerProgramABI scalarJoinSource [] scalarJoinTarget ev.lowerCert .exactHost
      | .error _ => false) = true := by
  decide +kernel

private def sampleCtx : Option LowerCtx :=
  match scalarJoinEmit with
  | .ok ev => some ⟨scalarJoinSource, [], scalarJoinTarget, ev.lowerCert⟩
  | .error _ => none

private def sampleReturnNode (ctx : LowerCtx) : Option LowerNode :=
  ctx.cert.nodes.toList.find? fun n =>
    checkScalarJoinReturn ctx n

theorem scalar_join_node_present :
    (match sampleCtx with
      | some ctx => (sampleReturnNode ctx).isSome
      | none => false) = true := by
  decide +kernel

/-- Negative 1: wrong jump argument register in the target block is rejected. -/
theorem scalar_join_wrong_arg_rejected :
    (match sampleCtx with
      | some ctx =>
        match sampleReturnNode ctx with
        | some n =>
          let badBlocks := ctx.target.entry.blocks.map fun b =>
            if b.id == n.irLoc.blockId then { b with term := .jmp 3 #[0] } else b
          let badTarget := { ctx.target with entry := { ctx.target.entry with blocks := badBlocks } }
          checkScalarJoinReturn { ctx with target := badTarget } n
        | none => true
      | none => true) = false := by
  decide +kernel

/-- Negative 2: wrong resume destination register mapping is rejected. -/
theorem scalar_join_wrong_resume_reg_rejected :
    (match sampleCtx with
      | some ctx =>
        match sampleReturnNode ctx with
        | some n =>
          let badNodes := ctx.cert.nodes.map fun m =>
            if m.id ∈ n.succs then
              { m with varMap := m.varMap.map fun p => (p.1, .reg 99) }
            else m
          checkScalarJoinReturn { ctx with cert := { ctx.cert with nodes := badNodes } } n
        | none => true
      | none => true) = false := by
  decide +kernel

/-- Negative 3: extra unexecuted statement before the jump is rejected. -/
theorem scalar_join_extra_stmt_rejected :
    (match sampleCtx with
      | some ctx =>
        match sampleReturnNode ctx with
        | some n =>
          let badNode := { n with irLoc := { n.irLoc with stmtIdx := 0 } }
          checkScalarJoinReturn ctx badNode
        | none => true
      | none => true) = false := by
  decide +kernel

/-- Negative 4: multi-parameter join target block is rejected. -/
theorem scalar_join_two_params_rejected :
    (match sampleCtx with
      | some ctx =>
        match sampleReturnNode ctx with
        | some n =>
          let badBlocks := ctx.target.entry.blocks.map fun b =>
            if b.id == 3 then { b with params := #[6, 9] } else b
          let badTarget := { ctx.target with entry := { ctx.target.entry with blocks := badBlocks } }
          checkScalarJoinReturn { ctx with target := badTarget } n
        | none => true
      | none => true) = false := by
  decide +kernel

/-- Negative 5: missing successor link to the reserved resume node is rejected. -/
theorem scalar_join_missing_succ_rejected :
    (match sampleCtx with
      | some ctx =>
        match sampleReturnNode ctx with
        | some n =>
          checkScalarJoinReturn ctx { n with succs := [] }
        | none => true
      | none => true) = false := by
  decide +kernel

/-- Negative 6: non-register (constructor) return representation is rejected by `scalarJoin?`. -/
theorem scalar_join_ctor_rep_rejected :
    scalarJoin? scalarJoinTarget ⟨none, 1, 1⟩ (.ctorTag 0 [.reg 4, .erased]) = none := by
  decide +kernel

/-- Negative 7: missing destination binding in resume `varMap` is rejected (non-vacuous check). -/
theorem scalar_join_missing_dst_rejected :
    (match sampleCtx with
      | some ctx =>
        match sampleReturnNode ctx with
        | some n =>
          match n.kont with
          | .direct (some (j, dst)) =>
            let badNodes := ctx.cert.nodes.map fun m =>
              if m.id == j then
                { m with varMap := m.varMap.filter fun p => p.1 != dst }
              else m
            checkScalarJoinReturn { ctx with cert := { ctx.cert with nodes := badNodes } } n
          | _ => true
        | none => true
      | none => true) = false := by
  decide +kernel

/-- Regression: inline identity helper followed by a caller-owned `.jp`/`.jmp` falls back
    cleanly to direct resume instead of greedily consuming the caller's jump. -/
def callerOwnedJumpSource : MonoProgram :=
  ⟨`entry, [
    ⟨`entry, [0],
      .letBind 1 (.app `helperId [.var 0])
        (.jp 2 [3] (.ret 3) (.jmp 2 [.var 1]))⟩,
    ⟨`helperId, [4], .ret 4⟩]⟩

def callerOwnedJumpTarget : Program :=
  { entry := { name := "entry", params := #[0], isEntry := true, blocks := #[
      { id := 0, term := .jmp 1 #[0] },
      { id := 1, params := #[5], term := .ret 5 }] }
    helpers := #[]
    rodata := ByteArray.empty }

theorem caller_owned_jump_fallback_accepted :
    (match LowerTrace.emitRaw callerOwnedJumpSource.entry callerOwnedJumpTarget
        callerOwnedJumpSource [] false with
      | .ok ev =>
        validateLowerProgramABI callerOwnedJumpSource [] callerOwnedJumpTarget ev.lowerCert .exactHost
      | .error _ => false) = true := by
  decide +kernel

/-- Regression: nested inline identity helpers followed by a caller-owned `.jp`/`.jmp`
    also fall back cleanly to direct resume when the inner return tried scalarJoin. -/
def nestedCallerOwnedJumpSource : MonoProgram :=
  ⟨`entry, [
    ⟨`entry, [0],
      .letBind 1 (.app `helperId [.var 0])
        (.jp 2 [3] (.ret 3) (.jmp 2 [.var 1]))⟩,
    ⟨`helperId, [4], .letBind 5 (.app `inner [.var 4]) (.ret 5)⟩,
    ⟨`inner, [6], .ret 6⟩]⟩

theorem nested_caller_owned_jump_fallback_accepted :
    (match LowerTrace.emitRaw nestedCallerOwnedJumpSource.entry callerOwnedJumpTarget
        nestedCallerOwnedJumpSource [] false with
      | .ok ev =>
        validateLowerProgramABI nestedCallerOwnedJumpSource [] callerOwnedJumpTarget ev.lowerCert .exactHost
      | .error _ => false) = true := by
  decide +kernel

/-- Regression: inner branching helper requires scalarJoin into `bb3`, while an outer
    inline identity wrapper precedes a caller-owned `.jp`/`.jmp` from `bb3` to `bb4`.
    Selective fallback must preserve the required inner joins and suppress only `bb3`. -/
def mixedScalarJoinCallerJumpSource : MonoProgram :=
  ⟨`entry, [
    ⟨`entry, [0],
      .letBind 1 (.app `outerId [.var 0])
        (.jp 2 [3] (.ret 3) (.jmp 2 [.var 1]))⟩,
    ⟨`outerId, [4], .letBind 5 (.app `branchHelper [.var 4]) (.ret 5)⟩,
    ⟨`branchHelper, [6],
      .cases 6 [(0, [], .letBind 7 (.atom (.lit (.uint64 10))) (.ret 7))]
        (some (.letBind 8 (.atom (.lit (.uint64 20))) (.ret 8)))⟩]⟩

def mixedScalarJoinCallerJumpTarget : Program :=
  { entry := { name := "entry", params := #[0], isEntry := true, blocks := #[
      { id := 0, term := .brCmpImm .eq 0 0 1 #[] 2 #[] },
      { id := 1, stmts := #[.constImm 1 10], term := .jmp 3 #[1] },
      { id := 2, stmts := #[.constImm 2 20], term := .jmp 3 #[2] },
      { id := 3, params := #[3], term := .jmp 4 #[3] },
      { id := 4, params := #[4], term := .ret 4 }] }
    helpers := #[]
    rodata := ByteArray.empty }

theorem mixed_scalar_join_caller_jump_accepted :
    (match LowerTrace.emitRaw mixedScalarJoinCallerJumpSource.entry mixedScalarJoinCallerJumpTarget
        mixedScalarJoinCallerJumpSource [] false with
      | .ok ev =>
        validateLowerProgramABI mixedScalarJoinCallerJumpSource []
          mixedScalarJoinCallerJumpTarget ev.lowerCert .exactHost
      | .error _ => false) = true := by
  decide +kernel

/-- Regression (Astra E2 P1): two nested outer identity wrappers preceding two caller-owned
    jumps (`bb3 -> bb4` and `bb4 -> bb5`) while preserving the inner branching scalarJoin
    from `bb1`/`bb2` into `bb3`. Cumulative BFS suppression must suppress both `bb3` and `bb4`. -/
def doubleMixedScalarJoinSource : MonoProgram :=
  ⟨`entry, [
    ⟨`entry, [0],
      .letBind 1 (.app `wrap1 [.var 0])
        (.jp 2 [3] (.ret 3) (.jmp 2 [.var 1]))⟩,
    ⟨`wrap1, [4],
      .letBind 5 (.app `wrap2 [.var 4])
        (.jp 6 [7] (.ret 7) (.jmp 6 [.var 5]))⟩,
    ⟨`wrap2, [8], .letBind 9 (.app `branchHelper [.var 8]) (.ret 9)⟩,
    ⟨`branchHelper, [10],
      .cases 10 [(0, [], .letBind 11 (.atom (.lit (.uint64 10))) (.ret 11))]
        (some (.letBind 12 (.atom (.lit (.uint64 20))) (.ret 12)))⟩]⟩

def doubleMixedScalarJoinTarget : Program :=
  { entry := { name := "entry", params := #[0], isEntry := true, blocks := #[
      { id := 0, term := .brCmpImm .eq 0 0 1 #[] 2 #[] },
      { id := 1, stmts := #[.constImm 1 10], term := .jmp 3 #[1] },
      { id := 2, stmts := #[.constImm 2 20], term := .jmp 3 #[2] },
      { id := 3, params := #[3], term := .jmp 4 #[3] },
      { id := 4, params := #[4], term := .jmp 5 #[4] },
      { id := 5, params := #[5], term := .ret 5 }] }
    helpers := #[]
    rodata := ByteArray.empty }

theorem double_mixed_scalar_join_caller_jump_accepted :
    (match LowerTrace.emitRaw doubleMixedScalarJoinSource.entry doubleMixedScalarJoinTarget
        doubleMixedScalarJoinSource [] false with
      | .ok ev =>
        validateLowerProgramABI doubleMixedScalarJoinSource []
          doubleMixedScalarJoinTarget ev.lowerCert .exactHost
      | .error _ => false) = true := by
  decide +kernel

end LeanSVM.Compiler.LowerTraceScalarJoinRegression

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerTraceScalarJoinRegression."

#print axioms LeanSVM.Compiler.LowerTraceScalarJoinRegression.scalar_join_replay
#print axioms LeanSVM.Compiler.LowerTraceScalarJoinRegression.scalar_join_accepted
#print axioms LeanSVM.Compiler.LowerTraceScalarJoinRegression.scalar_join_node_present
#print axioms LeanSVM.Compiler.LowerTraceScalarJoinRegression.scalar_join_wrong_arg_rejected
#print axioms LeanSVM.Compiler.LowerTraceScalarJoinRegression.scalar_join_wrong_resume_reg_rejected
#print axioms LeanSVM.Compiler.LowerTraceScalarJoinRegression.scalar_join_extra_stmt_rejected
#print axioms LeanSVM.Compiler.LowerTraceScalarJoinRegression.scalar_join_two_params_rejected
#print axioms LeanSVM.Compiler.LowerTraceScalarJoinRegression.scalar_join_missing_succ_rejected
#print axioms LeanSVM.Compiler.LowerTraceScalarJoinRegression.scalar_join_ctor_rep_rejected
#print axioms LeanSVM.Compiler.LowerTraceScalarJoinRegression.scalar_join_missing_dst_rejected
#print axioms LeanSVM.Compiler.LowerTraceScalarJoinRegression.caller_owned_jump_fallback_accepted
#print axioms LeanSVM.Compiler.LowerTraceScalarJoinRegression.nested_caller_owned_jump_fallback_accepted
#print axioms LeanSVM.Compiler.LowerTraceScalarJoinRegression.mixed_scalar_join_caller_jump_accepted
#print axioms LeanSVM.Compiler.LowerTraceScalarJoinRegression.double_mixed_scalar_join_caller_jump_accepted
