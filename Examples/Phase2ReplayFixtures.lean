import LeanSVM.Compiler.LowerTraceToExpr

namespace Examples.Phase2ReplayFixtures

open LeanSVM LeanSVM.Compiler LowerSource LowerCertificate LowerEndToEnd

/-- Both operands come from observable input, so neither guard arm is specialized away. -/
def divide (input : Ptr) : SolanaM Unit := fun s =>
  match rawLoadU64 input s with
  | .ok a t =>
    match rawLoadU64 (input + 8) t with
    | .ok b u => rawStoreU64 input (a / b) u
    | .err e u => .err e u
  | .err e t => .err e t

def modulo (input : Ptr) : SolanaM Unit := fun s =>
  match rawLoadU64 input s with
  | .ok a t =>
    match rawLoadU64 (input + 8) t with
    | .ok b u => rawStoreU64 input (a % b) u
    | .err e u => .err e u
  | .err e t => .err e t

@[noinline] def scalarHelper (a : UInt64) : UInt64 := a + 7

def outlined (input : Ptr) : SolanaM Unit := fun s =>
  rawStoreU64 input (scalarHelper input) s

@[noinline] def two (a b : UInt64) : UInt64 := a + b

def repeatedArguments (input : Ptr) : SolanaM Unit := fun s =>
  rawStoreU64 input (two input input) s

/-- A scalar loop traverses fixed-width account slots without unrolling the account count. -/
def walkAccounts (cursor remaining : UInt64) : UInt64 :=
  if h : remaining = 0 then cursor
  else walkAccounts (cursor + 8) (remaining - 1)
termination_by remaining.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < remaining.toNat := by
    have hne : remaining.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by simpa using hz))
    omega
  change (remaining - 1).toNat < remaining.toNat
  rw [UInt64.toNat_sub_of_le, h1]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by omega)

def walkEntry (input : Ptr) : UInt64 := walkAccounts input input

/-- The second zero test in each arm is decided by its sole predecessor. -/
def foldInput : Func :=
  { name := "foldInput", params := #[0], isEntry := true, blocks := #[
      { id := 0, term := .brCmpImm .eq 0 0 1 #[] 2 #[] },
      { id := 1, term := .brCmpImm .eq 0 0 3 #[] 4 #[] },
      { id := 2, term := .brCmpImm .eq 0 0 3 #[] 4 #[] },
      { id := 3, term := .ret 0 }, { id := 4, term := .ret 0 }] }

open Lean Elab Term in
elab "phase2_fold_target" : term =>
  return toExpr ({ entry := foldDecidedZeroTests foldInput, rodata := ByteArray.empty } : Program)

/-- Reify the actual production fold output before independent kernel validation. -/
def foldedProgram : Program := phase2_fold_target

def foldedArm (tag : Nat) : MonoCode :=
  .letBind 1 (.ctor tag []) (.cases 1 [(0, [], .ret 0), (1, [], .ret 0)] none)

def foldedSource : MonoProgram :=
  ⟨`folded, [⟨`folded, [0], .cases 0 [(0, [], foldedArm 0), (1, [], foldedArm 1)] none⟩]⟩

open Lean Elab Term in
elab "phase2_fixture" n:ident : term => do
  let env ← getEnv
  let name ← realizeGlobalConstNoOverloadWithInfo n
  match lowerEntrypointWithCert env name with
  | .ok (p, .ok ev) => return toExpr (p, ev)
  | .ok (_, .error msg) => throwError "Phase II replay: {msg}"
  | .error msg => throwError "Phase II lowering: {msg}"

open Lean Elab Term in
elab "phase2_folded" : term => do
  match LowerTrace.emitRaw `folded foldedProgram foldedSource [] with
  | .ok ev => return toExpr ev
  | .error msg => throwError "Phase II zero fold: {msg}"

def foldedEvidence : LowerEvidence := phase2_folded

def walkResult : Program × LowerEvidence := phase2_fixture walkEntry

def divideResult : Program × LowerEvidence := phase2_fixture divide
def moduloResult : Program × LowerEvidence := phase2_fixture modulo
def outlinedResult : Program × LowerEvidence := phase2_fixture outlined
def repeatedArgumentsResult : Program × LowerEvidence := phase2_fixture repeatedArguments

/-- The static case shares the block-ending jump with its zero-argument continuation. -/
def staticJoinSource : MonoProgram :=
  ⟨`staticJoin, [⟨`staticJoin, [0],
    .jp 10 [] (.ret 0)
      (.letBind 1 (.ctor 0 []) (.cases 1 [(0, [], .jmp 10 [])] none))⟩]⟩

def staticJoinProgram : Program :=
  { entry := { name := "staticJoin", params := #[0], isEntry := true, blocks := #[
      { id := 0, term := .jmp 1 #[] },
      { id := 1, term := .ret 0 }] }
    rodata := ByteArray.empty }

open Lean Elab Term in
elab "phase2_static_join" : term => do
  match LowerTrace.emitRaw `staticJoin staticJoinProgram staticJoinSource [] with
  | .ok ev => return toExpr ev
  | .error msg => throwError "Phase II static join: {msg}"

def staticJoinEvidence : LowerEvidence := phase2_static_join

theorem staticJoin_accepted :
    validateLowerProgram staticJoinSource [] staticJoinProgram staticJoinEvidence.lowerCert = true := by decide

/-- The failed speculative fold leaves neither its rule nor any reserved continuation nodes. -/
theorem staticJoin_rollback :
    staticJoinEvidence.lowerCert.nodes.size = 5 ∧
      staticJoinEvidence.lowerCert.nodes.toList.all (fun n => n.rule != .zeroFold) = true := by decide

/-- The callee's static case must leave the jump for the caller's zero-argument join. -/
def inlineJoinAfterStaticCase : MonoProgram :=
  let joinK := MonoCode.jp 10 [] (.ret 1) (.jmp 10 [])
  ⟨`inlineJoinAfterStaticCase,
    [⟨`inlineJoinAfterStaticCase, [0], .letBind 1 (.app `staticCallee [.var 0]) joinK⟩,
     ⟨`staticCallee, [0], .letBind 1 (.ctor 0 []) (.cases 1 [(0, [], .ret 0)] none)⟩]⟩

/-- The caller's constant scalar case owns the folded jump after the callee returns. -/
def inlineFoldAfterStaticCase : MonoProgram :=
  let foldK := MonoCode.letBind 2 (.atom (.lit (.uint64 0))) (.cases 2 [(0, [], .ret 1)] none)
  ⟨`inlineFoldAfterStaticCase,
    [⟨`inlineFoldAfterStaticCase, [0], .letBind 1 (.app `staticCallee [.var 0]) foldK⟩,
     ⟨`staticCallee, [0], .letBind 1 (.ctor 0 []) (.cases 1 [(0, [], .ret 0)] none)⟩]⟩

open Lean Elab Term in
elab "phase2_inline_static" n:ident : term => do
  let source := if n.getId == `join then inlineJoinAfterStaticCase else inlineFoldAfterStaticCase
  match LowerTrace.emitRaw source.entry staticJoinProgram source [] with
  | .ok ev => return toExpr ev
  | .error msg => throwError "Phase II inline static case: {msg}"

def inlineJoinAfterStaticCaseEvidence : LowerEvidence := phase2_inline_static join
def inlineFoldAfterStaticCaseEvidence : LowerEvidence := phase2_inline_static fold

theorem inlineJoinAfterStaticCase_accepted :
    validateLowerProgram inlineJoinAfterStaticCase [] staticJoinProgram
      inlineJoinAfterStaticCaseEvidence.lowerCert = true := by decide

theorem inlineFoldAfterStaticCase_accepted :
    validateLowerProgram inlineFoldAfterStaticCase [] staticJoinProgram
      inlineFoldAfterStaticCaseEvidence.lowerCert = true := by decide

theorem inlineFoldAfterStaticCase_zeroFold :
    inlineFoldAfterStaticCaseEvidence.lowerCert.nodes.toList.any (fun n => n.rule == .zeroFold) = true := by
  decide

theorem repeatedArguments_accepted :
    validateLowerProgram repeatedArgumentsResult.2.monoProg repeatedArgumentsResult.2.rodata
      repeatedArgumentsResult.1 repeatedArgumentsResult.2.lowerCert = true := by decide

/-- Equal caller registers still occupy distinct positional callee registers. -/
theorem repeatedArguments_parameters :
    repeatedArgumentsResult.1.helpers.toList.any (fun f => f.params == #[0, 1]) = true ∧
      repeatedArgumentsResult.2.lowerCert.nodes.toList.any (fun n =>
        n.irLoc.helperLabel?.isSome && n.irLoc.blockId == 0 && n.irLoc.stmtIdx == 0 &&
          n.varMap.any (fun q => q.2 == .reg 0) && n.varMap.any (fun q => q.2 == .reg 1)) = true := by decide

theorem divide_accepted :
    validateLowerProgram divideResult.2.monoProg divideResult.2.rodata
      divideResult.1 divideResult.2.lowerCert = true := by decide

theorem modulo_accepted :
    validateLowerProgram moduloResult.2.monoProg moduloResult.2.rodata
      moduloResult.1 moduloResult.2.lowerCert = true := by decide

theorem outlined_accepted :
    validateLowerProgram outlinedResult.2.monoProg outlinedResult.2.rodata
      outlinedResult.1 outlinedResult.2.lowerCert = true := by decide

theorem folded_accepted :
    validateLowerProgram foldedSource [] foldedProgram foldedEvidence.lowerCert = true := by decide

theorem folded_changed :
    (foldedProgram.entry.blocks[1]?.map (·.term) = some (.jmp 3 #[])) ∧
      foldedEvidence.lowerCert.nodes.toList.any (fun n => n.rule == .zeroFold) = true := by decide

theorem walk_accepted :
    validateLowerProgram walkResult.2.monoProg walkResult.2.rodata
      walkResult.1 walkResult.2.lowerCert = true := by decide

theorem walk_finite :
    walkResult.2.lowerCert.nodes.size < 32 ∧
      walkResult.2.lowerCert.nodes.toList.any (fun n => n.succs.any (· < n.id)) = true := by decide

theorem arithmetic_rules :
    divideResult.2.lowerCert.nodes.toList.any (fun n => n.rule == .arithDiamond) = true ∧
      moduloResult.2.lowerCert.nodes.toList.any (fun n => n.rule == .arithDiamond) = true := by decide

theorem helper_rules :
    outlinedResult.2.lowerCert.helpers.size = 1 ∧
      outlinedResult.2.lowerCert.nodes.toList.any (fun n => n.rule == .helperCall) = true ∧
      outlinedResult.2.lowerCert.nodes.toList.any (fun n => n.rule == .helperRet) = true := by decide

/-- A changed operation remains a well-formed diamond but computes the wrong result. -/
def wrongDivision : Program :=
  { divideResult.1 with entry.blocks := (divideResult.1.entry.blocks.toList.map fun b =>
      { b with stmts := (b.stmts.toList.map fun stmt => match stmt with
          | .binOp .div64 dst a b => .binOp .mod64 dst a b
          | other => other).toArray }).toArray }

theorem division_mutation_rejected :
    validateLowerProgram divideResult.2.monoProg divideResult.2.rodata
      wrongDivision divideResult.2.lowerCert = false := by decide

def wrongFold : Program :=
  { foldedProgram with entry.blocks := foldedProgram.entry.blocks.modify 1 fun b =>
      { b with term := .jmp 4 #[] } }

theorem fold_mutation_rejected :
    validateLowerProgram foldedSource [] wrongFold foldedEvidence.lowerCert = false := by decide

/-- Keep the call and callee intact while redirecting only the declaration-to-label binding. -/
def wrongHelperBinding : LowerCert :=
  { outlinedResult.2.lowerCert with helpers := (outlinedResult.2.lowerCert.helpers.toList.map fun hb =>
      { hb with helperLabel := "wrong_helper" }).toArray }

theorem helper_binding_rejected :
    validateLowerProgram outlinedResult.2.monoProg outlinedResult.2.rodata
      outlinedResult.1 wrongHelperBinding = false := by decide

/-- Permute the two live loop arguments on its back-edge. -/
def wrongLoop : Program :=
  { walkResult.1 with entry.blocks := (walkResult.1.entry.blocks.toList.map fun b =>
      match b.term with
      | .jmp 1 args =>
        if b.id == 0 then b else { b with term := .jmp 1 args.toList.reverse.toArray }
      | _ => b).toArray }

theorem loop_arguments_rejected :
    validateLowerProgram walkResult.2.monoProg walkResult.2.rodata
      wrongLoop walkResult.2.lowerCert = false := by decide

end Examples.Phase2ReplayFixtures

#eval LeanSVM.Verify.Hygiene.auditNamespace "Examples.Phase2ReplayFixtures."
