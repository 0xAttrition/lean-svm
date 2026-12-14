import LeanSVM.Compiler.LowerTraceToExpr

/-!
Inline elaborator and kernel-checked self-tests split out of `LowerTrace.lean`
so editing `LowerTrace.lean` and rebuilding `lean-svm` stays fast.
-/

namespace LeanSVM.Compiler.LowerTrace

open LeanSVM LowerSource LowerSemantics LowerCertificate LowerEndToEnd LowerValue

/-- Real state-threading counter with a checked overflow path. -/
def checkedCounter (input : Ptr) : SolanaM Unit := fun s =>
  match rawLoadU64 input s with
  | .ok v t =>
    if v == 0xFFFFFFFFFFFFFFFF then
      .err 0x0000001800000000 t
    else rawStoreU64 input (v + 1) t
  | .err e t => .err e t

/- The elaborator reifies data only. Acceptance below is proved by kernel reduction of
   the independent validator, with no trusted evaluation of a proposition. -/

open Lean Elab Term in
elab "checked_counter_result" : term => do
  let env ← getEnv
  let result ← match lowerEntrypointWithCert env ``checkedCounter with
    | .ok (p, .ok ev) => pure (p, ev)
    | .ok (_, .error msg) => throwError "counter evidence: {msg}"
    | .error msg => throwError "counter lowering: {msg}"
  let compiled ← match compileEntrypoint env ``checkedCounter with
    | .ok c => pure c
    | .error msg => throwError "counter compilation: {msg}"
  unless compiled.elfBytes.size == 408 do throwError "counter ELF size changed"
  unless result.2.lowerCert.nodes.size == 13 do throwError "counter replay shape changed"
  return toExpr result

/-- Actual successful production output and emitted evidence, regenerated from the real
    environment on every build. The elaborator fails if either nested result is an error. -/
def checkedCounterResult : Program × LowerEvidence := checked_counter_result

def checkedCounterProgram : Program := checkedCounterResult.1
def checkedCounterEvidence : LowerEvidence := checkedCounterResult.2

/-- Independent kernel check of the extracted, state-erased checked counter and its final IR. -/
theorem checkedCounter_accepted :
    validateLowerProgram checkedCounterEvidence.monoProg checkedCounterEvidence.rodata
      checkedCounterProgram checkedCounterEvidence.lowerCert = true := by
  decide

/-- Refinement follows from the validator soundness theorem. -/
theorem checkedCounter_refines :
    LowerSemantics.LowerRefines checkedCounterEvidence.monoProg checkedCounterEvidence.rodata
      checkedCounterProgram :=
  validateLowerProgram_sound _ _ _ _ checkedCounter_accepted

/-- Change the emitted addition while preserving destinations and the CFG. -/
def mutateAddToSub (p : Program) : Program :=
  { p with entry := { p.entry with blocks := (p.entry.blocks.toList.map fun b =>
      { b with stmts := (b.stmts.toList.map fun s => match s with
        | .binOp .add64 dst a b => .binOp .sub64 dst a b
        | s => s).toArray }).toArray } }

def checkedCounterSub : Program := mutateAddToSub checkedCounterProgram

theorem checkedCounter_sub_cfg : checkProgramCFG checkedCounterSub = true := by decide

/-- Kernel mutation rejection uses the same extracted source and emitted certificate. -/
theorem checkedCounter_sub_rejected :
    validateLowerProgram checkedCounterEvidence.monoProg checkedCounterEvidence.rodata
      checkedCounterSub checkedCounterEvidence.lowerCert = false := by
  decide

/-- Exercise a syscall outside the former memset/log64 specialization. -/
def returnInput (input : Ptr) : SolanaM Unit := fun s => sysSetReturnData input 0 s

open Lean Elab Term in
elab "return_input_result" : term => do
  let env ← getEnv
  match lowerEntrypointWithCert env ``returnInput with
  | .ok (p, .ok ev) => return toExpr (p, ev)
  | .ok (_, .error msg) => throwError "return-data evidence: {msg}"
  | .error msg => throwError "return-data lowering: {msg}"

/-- Reified actual source extraction, syscall arguments, target, and certificate. -/
def returnInputResult : Program × LowerEvidence := return_input_result

/-- The general syscall dispatcher accepts the production return-data fixture in the kernel. -/
theorem returnInput_accepted :
    validateLowerProgram returnInputResult.2.monoProg returnInputResult.2.rodata
      returnInputResult.1 returnInputResult.2.lowerCert = true := by
  decide

open Lean Elab Term in
elab "captured_join_certificate" : term => do
  match LowerTrace.replayCert capturedJoinSource capturedJoinTarget 32 capturedJoinCode
      ⟨none, 0, 0⟩ [(0, .reg 0)] [] (.direct none) (some 0) with
  | .error msg => throwError "captured join replay: {msg}"
  | .ok cert => return toExpr cert

/-- The graph is emitted by replay, rather than supplied as a handwritten certificate. -/
def capturedJoinCert : LowerCert := captured_join_certificate

/-- The entire emitted captured-variable join graph passes the independent kernel checker. -/
theorem capturedJoin_accepted :
    validateLowerProgram capturedJoinSource [] capturedJoinTarget capturedJoinCert = true := by
  decide

/-- The two branch edges have one successor node, and the join body retains the entry pointer. -/
theorem capturedJoin_shared :
    capturedJoinCert.nodes.size = 8 ∧
      capturedJoinCert.nodes[3]?.map (·.succs) = some [4, 4] ∧
      capturedJoinCert.nodes[2]?.map (fun n => n.varMap.lookup? 0) = some (some (.reg 0)) := by
  decide

/-- Permute block parameters without changing the source, statements or emitted certificate. -/
def capturedJoinPermuted : Program :=
  { capturedJoinTarget with entry.blocks := capturedJoinTarget.entry.blocks.modify 2 fun b =>
      { b with params := #[3, 2] } }

theorem capturedJoin_permutation_cfg : checkProgramCFG capturedJoinPermuted = true := by
  decide

/-- Ordered parameter validation rejects the mutation even though its CFG is well formed. -/
theorem capturedJoin_permutation_rejected :
    validateLowerProgram capturedJoinSource [] capturedJoinPermuted capturedJoinCert = false := by
  decide

theorem capturedJoin_refines : LowerRefines capturedJoinSource [] capturedJoinTarget :=
  validateLowerProgram_sound _ _ _ _ capturedJoin_accepted

/-- Distinct callees resume at the same non-return continuation and IR cursor. -/
def sharedInlineCont : MonoCode := .letBind 2 (.atom (.var 1)) (.ret 2)

def sharedInlineCode : MonoCode :=
  .cases 0 [(0, [], .letBind 1 (.app `inlineFirst [.var 0]) sharedInlineCont),
    (1, [], .letBind 1 (.app `inlineSecond [.var 0]) sharedInlineCont)] none

def sharedInlineSource : MonoProgram :=
  ⟨`sharedInline, [⟨`sharedInline, [0], sharedInlineCode⟩,
    ⟨`inlineFirst, [3], .ret 3⟩, ⟨`inlineSecond, [3], .ret 3⟩]⟩

def sharedInlineTarget : Program :=
  { entry := { name := "sharedInline", params := #[0], isEntry := true, blocks := #[
      { id := 0, term := .br 0 1 #[] 1 #[] }, { id := 1, term := .ret 0 }] }
    rodata := ByteArray.empty }

/-- The same calls also run while a join binding is in scope. -/
def joinInlineCode : MonoCode := .jp 10 [3] (.ret 0) sharedInlineCode

def joinInlineSource : MonoProgram :=
  { sharedInlineSource with decls :=
      ⟨`sharedInline, [0], joinInlineCode⟩ :: sharedInlineSource.decls.tail }

def joinInlineTarget : Program :=
  { sharedInlineTarget with entry.blocks := sharedInlineTarget.entry.blocks.push (
      { id := 2, params := #[3], term := .ret 0 }) }

open Lean Elab Term in
elab "inline_regression_cert" scopeName:ident : term => do
  let inJoin := scopeName.getId == `join
  let source := if inJoin then joinInlineSource else sharedInlineSource
  let code := if inJoin then joinInlineCode else sharedInlineCode
  let target := if inJoin then joinInlineTarget else sharedInlineTarget
  match LowerTrace.replayCert source target 32 code
      ⟨none, 0, 0⟩ [(0, .reg 0)] [] (.direct none) (some 0) with
  | .error msg => throwError "inline regression replay: {msg}"
  | .ok cert => return toExpr cert

def sharedInlineCert : LowerCert := inline_regression_cert shared
def joinInlineCert : LowerCert := inline_regression_cert join

/-- Both distinct inline calls, including the copied resume slot, pass every node checker. -/
theorem sharedInline_accepted :
    validateLowerProgram sharedInlineSource [] sharedInlineTarget sharedInlineCert = true := by
  decide

/-- Inline resumes have empty join maps even when their callers have a join in scope. -/
theorem joinInline_accepted :
    validateLowerProgram joinInlineSource [] joinInlineTarget joinInlineCert = true := by
  decide

/-- The second reserved resume is filled and shares the first resume's successor. -/
theorem sharedInline_resumes :
    sharedInlineCert.nodes.size = 8 ∧
      sharedInlineCert.nodes[2]?.map (fun n => (n.rule, n.succs)) = some (.val, [4]) ∧
      sharedInlineCert.nodes[6]?.map (fun n => (n.id, n.rule, n.succs)) = some (6, .val, [4]) := by
  decide

end LeanSVM.Compiler.LowerTrace

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerTrace.checkedCounter"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerTrace.returnInput"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerTrace.capturedJoin"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerTrace.sharedInline"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerTrace.joinInline"
