/-
  Replay extracted source syntax against the final production IR. Certificate construction
  is downstream of lowering, including both rollback mechanisms and final zero-test folding.
-/
import LeanSVM.Compiler.Lower
import LeanSVM.Compiler.LowerExtract
import LeanSVM.Compiler.LowerEndToEnd
import LeanSVM.Compiler.Driver

namespace LeanSVM.Compiler

/-- Checked evidence accompanies a program without changing production lowering decisions. -/
structure LowerEvidence where
  monoProg : LowerSource.MonoProgram
  rodata : LowerSemantics.MonoRodata
  lowerCert : LowerCertificate.LowerCert

namespace LowerTrace

open LeanSVM LowerSource LowerSemantics LowerCertificate LowerEndToEnd LowerValue
open LowerProofs

private def requireSome (msg : String) : Option α → Except String α
  | some a => .ok a
  | none => .error msg

private def atomRep (vars : VarMap) : MonoAtom → Except String VarRep
  | .var v => requireSome "missing replay variable" (vars.lookup? v)
  | .lit l => .ok (literalRep l)
  | .erased => .ok .erased

private def blockAt (p : Program) (loc : IRLoc) : Except String Block := do
  let f ← requireSome "missing replay function" (loc.func? p)
  requireSome "missing replay block" (findBlock? f.blocks.toList loc.blockId)

private def advance (loc : IRLoc) (count : Nat) : IRLoc :=
  { loc with stmtIdx := loc.stmtIdx + count }

/-- Bindings are replayed using actual emitted destinations. Static error literals stay
    static so the return rule consumes their ABI materialization. -/
private def binding (p : Program) (vars : VarMap) (loc : IRLoc) (rhs : MonoRhs)
    (body : MonoCode) : Except String (LowerRule × VarRep × IRLoc) := do
  let blk ← blockAt p loc
  let ss := blk.stmts.toList.drop loc.stmtIdx
  match rhs with
  | .atom a =>
    let rep ← atomRep vars a
    let staticError := match body with
      | .letBind _ (.ctor 1 _) _ => true
      | _ => false
    match ss, rep with
    | .constImm r v :: _, .constScalar c =>
      if v == c && !staticError then return (.val, .reg r, advance loc 1)
      else return (.val, rep, loc)
    | .mov r s :: _, .reg t =>
      if s == t then return (.val, .reg r, advance loc 1)
      else return (.val, rep, loc)
    | _, _ => return (.val, rep, loc)
  | .ctor tag args => return (.layout, .ctorTag tag (← args.mapM (atomRep vars)), loc)
  | .proj idx src =>
    let some (.ctorTag _ fs) := vars.lookup? src | throw "nonstatic replay projection"
    let rep ← requireSome "missing replay field" fs[idx]?
    return (.layout, rep, loc)
  | .app fn args =>
    let ctx : LowerCtx := ⟨⟨.anonymous, []⟩, [], p, ⟨#[], 0, #[]⟩⟩
    let n : LowerNode := ⟨0, .unreach, loc, vars, [], some 0, .mem, [], .direct none⟩
    if let some a := LowerMemory.access? ctx n then
      if fn == a.name then return (.mem, a.rep, advance loc 1)
    let some (sh, _, _) := LowerScalar.plan true vars fn args <|> LowerScalar.plan false vars fn args
      | throw s!"unsupported replay application: {fn}"
    let rd := LowerScalar.slot ss (sh.len - 1)
    return (.scalar, .reg rd, advance loc sh.len)
  | .externCall sym _ =>
    match ss with
    | .syscall dst actual _ :: _ =>
      if sym != actual then throw "replay syscall symbol mismatch"
      return (.syscall, dst.map VarRep.reg |>.getD .erased, advance loc 1)
    | _ => throw "missing replay syscall"

private abbrev ReplayM := StateT (Array LowerNode) (Except String)

private def node (code : MonoCode) (loc : IRLoc) (vars : VarMap) (rule : LowerRule)
    (kont : KontMode) (reuse : Option Nat := none) : ReplayM Nat := do
  let id := reuse.getD (← get).size
  let n : LowerNode := ⟨id, code, loc, vars, [], some 0, rule, [], kont⟩
  modify fun ns => if reuse.isSome then ns.set! id n else ns.push n
  return id

private def link (id : Nat) (succs : List Nat) : ReplayM Unit :=
  modify fun ns => ns.modify id (fun n => { n with succs })

/-- Bounded tree replay over the final IR, with explicit inline return sites.
    Resume slots are reserved before replaying the callee and filled at its return. -/
private def replay (source : MonoProgram) (p : Program) :
    Nat → MonoCode → IRLoc → VarMap → KontMode → Option Nat → ReplayM Nat
  | 0, _, _, _, _, _ => throw "replay fuel exhausted"
  | fuel + 1, code, loc, vars, kont, reuse => do
    match code with
    | .letBind dst rhs body =>
      if let .app fn args := rhs then
        if !LowerExtract.modeledPrimitive fn then
          if let some decl := findDecl source fn then
            if decl.params.length != args.length then throw "replay inline arity"
            let id ← node code loc vars .inline kont reuse
            let saved := vars.filter (fun q => q.1 != dst && LowerInline.stable q.2)
            let resumeId ← node body loc saved .ret kont
            let reps ← args.mapM (fun a => (atomRep vars a : Except String VarRep))
            let params := decl.params.zip reps
            let callee ← replay source p fuel decl.body loc params (.direct (some (resumeId, dst))) none
            link id [callee]
            let resume ← requireSome "missing replay resume" (← get)[resumeId]?
            let _ ← replay source p fuel body resume.irLoc resume.varMap kont (some resumeId)
            return id
      let (rule, rep, next) ← binding p vars loc rhs body
      let id ← node code loc vars rule kont reuse
      let retained := vars.filter (fun q => q.1 != dst)
      let vars := match rule, rep with
        | .syscall, .erased => retained
        | _, _ => (dst, rep) :: retained
      let succ ← replay source p fuel body next vars kont none
      link id [succ]
      return id
    | .cases discr alts dflt =>
      let id ← node code loc vars .control kont reuse
      match vars.lookup? discr with
      | some (.ctorTag tag fields) =>
        let (ps, body) ← match alts.find? (fun a => a.1 == tag) with
          | some (_, ps, body) => pure (ps, body)
          | none => do
            let body ← requireSome "missing static replay alternative" dflt
            pure ([], body)
        if ps.length != fields.length && !ps.isEmpty then throw "replay alternative arity"
        let vars := ps.zip fields ++ vars.filter (fun q => !ps.contains q.1)
        let succ ← replay source p fuel body loc vars kont none
        link id [succ]
        return id
      | some (.reg _) =>
        let blk ← blockAt p loc
        let some (_, yes, no, t, e) := LowerControl.branchShape alts dflt blk.term
          | throw "unsupported replay branch"
        let yesId ← replay source p fuel yes ⟨loc.helperLabel?, t.1, 0⟩ vars kont none
        let noId ← replay source p fuel no ⟨loc.helperLabel?, e.1, 0⟩ vars kont none
        link id [yesId, noId]
        return id
      | _ => throw "unsupported replay discriminant"
    | .ret v =>
      match kont with
      | .direct (some (resumeId, dst)) =>
        let rep ← requireSome "missing replay return value" (vars.lookup? v)
        modify fun ns => ns.modify resumeId fun n =>
          { n with irLoc := loc, varMap := (dst, rep) :: n.varMap.filter (fun q => q.1 != dst) }
        let id ← node code loc vars .inline kont reuse
        link id [resumeId]
        return id
      | _ => node code loc vars .ret kont reuse
    | _ => throw "unsupported replay control flow"

/-- Replay only the supplied final program, then run the independent whole-program checker.
    No node state exists during production lowering or any of its abandoned retries. -/
def emit (env : Lean.Environment) (entry : Lean.Name) (p : Program) : Except String LowerEvidence :=
  match LowerExtract.extractForLower env entry with
  | .error msg => .error msg
  | .ok (m, ro) =>
    match findDecl m entry with
    | none => .error "missing replay entry"
    | some d =>
      match d.params with
      | [arg] =>
        match (replay m p 512 d.body ⟨none, 0, 0⟩ [(arg, .reg 0)] (.direct none) none).run #[] with
        | .error msg => .error msg
        | .ok (root, nodes) =>
          let cert : LowerCert := ⟨nodes, root, #[]⟩
          if validateLowerProgram m ro p cert then .ok ⟨m, ro, cert⟩
          else .error "replayed lowering certificate rejected"
      | _ => .error "replay entry must be unary"

/-- Successful emission always passes the independent checker. -/
theorem emit_valid (env : Lean.Environment) (entry : Lean.Name) (p : Program)
    (ev : LowerEvidence) (h : emit env entry p = .ok ev) :
    validateLowerProgram ev.monoProg ev.rodata p ev.lowerCert = true := by
  unfold emit at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · split at h
        · cases h
        · dsimp only at h
          split at h
          · rename_i hv
            cases h
            exact hv
          · cases h
      · cases h

/-- Replay evidence is bound to this environment and entrypoint's extraction. -/
theorem emit_extracted (env : Lean.Environment) (entry : Lean.Name) (p : Program)
    (ev : LowerEvidence) (h : emit env entry p = .ok ev) :
    LowerExtract.extractForLower env entry = .ok (ev.monoProg, ev.rodata) := by
  unfold emit at h
  cases hx : LowerExtract.extractForLower env entry with
  | error msg =>
    rw [hx] at h
    cases h
  | ok pair =>
    rcases pair with ⟨m, ro⟩
    rw [hx] at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · split at h
        · cases h
        · split at h
          · cases h
            rfl
          · cases h
      · cases h

end LowerTrace

/-- Preserve production success or failure independently of certificate support. -/
def lowerEntrypointWithCert (env : Lean.Environment) (entry : Lean.Name) :
    Except String (Program × Except String LowerEvidence) :=
  (lowerEntrypoint env entry).map fun p => (p, LowerTrace.emit env entry p)

/-- Unconditional projection equality, including production compilation failures. -/
theorem lowerEntrypointWithCert_program (env : Lean.Environment) (entry : Lean.Name) :
    (lowerEntrypointWithCert env entry).map Prod.fst = lowerEntrypoint env entry := by
  unfold lowerEntrypointWithCert
  cases lowerEntrypoint env entry with
  | error e => rfl
  | ok p => rfl

namespace LowerTrace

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
private instance : Lean.ToExpr ByteArray where
  toTypeExpr := .const ``ByteArray []
  toExpr bytes := Lean.mkApp (.const ``ByteArray.mk []) (Lean.toExpr bytes.data)

deriving instance Lean.ToExpr for LeanSVM.SBPF.MemSize
deriving instance Lean.ToExpr for BinOp
deriving instance Lean.ToExpr for CmpOp
deriving instance Lean.ToExpr for Stmt
deriving instance Lean.ToExpr for Term
deriving instance Lean.ToExpr for Block
deriving instance Lean.ToExpr for Func
deriving instance Lean.ToExpr for RodataTable
deriving instance Lean.ToExpr for Program
deriving instance Lean.ToExpr for MonoLit
deriving instance Lean.ToExpr for MonoAtom
deriving instance Lean.ToExpr for MonoRhs
deriving instance Lean.ToExpr for MonoCode
deriving instance Lean.ToExpr for MonoDecl
deriving instance Lean.ToExpr for MonoProgram
deriving instance Lean.ToExpr for VarRep
deriving instance Lean.ToExpr for IRLoc
deriving instance Lean.ToExpr for LowerRule
deriving instance Lean.ToExpr for KontMode
deriving instance Lean.ToExpr for LowerNode
deriving instance Lean.ToExpr for HelperBinding
deriving instance Lean.ToExpr for LowerCert
deriving instance Lean.ToExpr for LowerEvidence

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

end LowerTrace
end LeanSVM.Compiler

#print axioms LeanSVM.Compiler.lowerEntrypointWithCert_program
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerTrace."
