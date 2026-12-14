/-
  Replay extracted source syntax against the final production IR. Certificate construction
  is downstream of lowering, including both rollback mechanisms and final zero-test folding.
-/
import LeanSVM.Compiler.Lower
import LeanSVM.Compiler.LowerExtract
import LeanSVM.Compiler.LowerStackAlloc
import LeanSVM.Compiler.LowerABIEndToEnd
import LeanSVM.Compiler.LowerHelperABI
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

private def returnsBoolPayload (dst : MonoVar) : MonoCode → Bool
  | .letBind ok (.ctor 0 [.var v, _]) (.ret ok') => v == dst && ok == ok'
  | .ret v => v == dst
  | _ => false

/-- True when `dst` reaches a Bool/SvmStep return directly or inside a branch/let body. -/
private def returnsBoolPayloadDeep (dst : MonoVar) : Nat → MonoCode → Bool
  | 0, _ => false
  | fuel + 1, code =>
    if returnsBoolPayload dst code then true
    else match code with
      | .letBind x _ body => x != dst && returnsBoolPayloadDeep dst fuel body
      | .jp _ ps jb body =>
        (!ps.contains dst && returnsBoolPayloadDeep dst fuel jb) ||
        returnsBoolPayloadDeep dst fuel body
      | .cases _ alts dflt =>
        alts.any (fun a => !a.2.1.contains dst && returnsBoolPayloadDeep dst fuel a.2.2) ||
        dflt.any (returnsBoolPayloadDeep dst fuel)
      | _ => false

/-- Scan only bindings that leave the IR cursor unchanged. Demand comes from the
    consumer's actual operand. Shadowing and materialization stop the scan. -/
private def consumerReg? (vars : VarMap) (dst : MonoVar) (body : MonoCode) (blk : Block)
    (ss : List Stmt) : Option VReg := do
  if returnsBoolPayload dst body && ss.isEmpty then
    if let .ret r := blk.term then return r
  if let .letBind x rhs rest := body then
    if x != dst then
      let rep? := match rhs with
        | .atom (.lit l) => some (literalRep l)
        | .atom (.var v) => vars.lookup? v
        | .ctor tag args => (args.mapM (fun a => (atomRep vars a).toOption)).map (.ctorTag tag)
        | .proj idx src => do
          let .ctorTag _ fields ← vars.lookup? src | none
          fields[idx]?
        | _ => none
      if let some rep := rep? then
        let materializes := match rhs, rep, ss with
          | .atom _, .constScalar c, .constImm _ w :: _ => w == c
          | .atom _, .reg r, .mov _ s :: _ => s == r
          | .ctor tag [], _, [.constImm r w] =>
            tag ≤ 1 && returnsBoolPayload x rest && blk.term == .ret r && w == UInt64.ofNat tag
          | _, _, _ => false
        if !materializes then
          return ← consumerReg? ((x, rep) :: vars.filter (fun q => q.1 != x)) dst rest blk ss
  let args ← match body with
    | .letBind _ (.externCall sym args) _ =>
      match ss with
      | .syscall _ actual _ :: _ => if sym == actual then some args else none
      | _ => none
    | .letBind _ (.app _ args) _ => some args
    | _ => none
  let regs ← match ss with
    | .syscall _ _ regs :: _ | .call _ _ regs :: _ => some regs.toList
    | .load _ _ base 0 :: _ => some [base]
    | .store _ base 0 value :: _ => some [base, value]
    | _ => none
  let args := match ss with
    | .call _ _ _ :: _ => args.filter (fun a => match atomRep vars a with
        | .ok .erased => false
        | _ => true)
    | _ => args
  ((args.zip regs).find? (fun q => match q.1 with
    | .var v => v == dst
    | _ => false)).map (·.2)

private def passesToJoin (dst : MonoVar) : Nat → MonoCode → Bool
  | 0, _ => false
  | fuel + 1, .letBind x _ body => if x == dst then false else passesToJoin dst fuel body
  | fuel + 1, .jp _ _ jb body => passesToJoin dst fuel body || passesToJoin dst fuel jb
  | fuel + 1, .cases _ alts dflt =>
    alts.any (fun (_, ps, b) => !ps.contains dst && passesToJoin dst fuel b) ||
      dflt.any (passesToJoin dst fuel)
  | _ + 1, .jmp _ args => args.any fun
    | .var v => v == dst
    | _ => false
  | _ + 1, _ => false

/-- Bindings use emitted destinations. Entry error literals stay static except at pending
    joined inline returns. Helper error payloads materialize before their output-slot stores. -/
private def binding (p : Program) (regFacts : LowerRegFacts.RegFactsCert) (vars : VarMap) (loc : IRLoc)
    (dst : MonoVar) (rhs : MonoRhs)
    (body : MonoCode) (jpMap : List (MonoVar × Nat)) (kont : KontMode) (depth : Option Nat) :
    Except String (LowerRule × VarRep × IRLoc) := do
  let blk ← blockAt p loc
  let ss := blk.stmts.toList.drop loc.stmtIdx
  match rhs with
  | .atom a =>
    let rep ← atomRep vars a
    let staticError := match body with
      | .letBind _ (.ctor 1 _) _ => true
      | _ => false
    match rep with
    | .constScalar c =>
      if kont.site.isSome then
        if let [.constImm rPay v, .constImm rTag 1] := ss then
          if let .jmp _ args := blk.term then
            if v == c && args == #[rTag, rPay] then
              return (.val, .reg rPay, advance loc 1)
      if !staticError || loc.helperLabel?.isSome then
        if let .constImm r v :: _ := ss then
          if v == c then return (.val, .reg r, advance loc 1)
      if !staticError || loc.helperLabel?.isSome then
        if let some r := consumerReg? vars dst body blk ss then
          if LowerRegFacts.RegFact.eqImm r c ∈ LowerRegFacts.atLoc p regFacts loc then
            return (.val, .reg r, loc)
      return (.val, rep, loc)
    | .reg t =>
      if let .mov r s :: _ := ss then
        if s == t then return (.val, .reg r, advance loc 1)
      return (.val, rep, loc)
    | _ => return (.val, rep, loc)
  | .ctor tag args =>
    let rep := VarRep.ctorTag tag (← args.mapM (atomRep vars))
    if loc.helperLabel?.isSome && args.isEmpty && tag ≤ 1 && returnsBoolPayload dst body then
      if let [.constImm r w] := ss then
        if blk.term == .ret r && w == UInt64.ofNat tag then
          return (.layout, rep, advance loc 1)
    if args.isEmpty && tag ≤ 1 && (kont.site.isSome || loc.helperLabel?.isSome) &&
        (returnsBoolPayloadDeep dst 16 body || passesToJoin dst 16 body) then
      if let .constImm r w :: rest := ss then
        if w == UInt64.ofNat tag &&
            !(loc.helperLabel?.isNone && rest.isEmpty && blk.term == .ret r) then
          return (.layout, .boolReg r, advance loc 1)
    return (.layout, rep, loc)
  | .proj idx src =>
    let some (.ctorTag _ fs) := vars.lookup? src | throw "nonstatic replay projection"
    let rep ← requireSome "missing replay field" fs[idx]?
    return (.layout, rep, loc)
  | .app fn args =>
    if fn == `LeanSVM.rawStackAlloc then
      let fs := LowerRegFacts.atLoc p regFacts loc
      match args, ss with
      | [sizeAtom, stateAtom], .stackAddr dst _ :: _ =>
        if LowerStackAlloc.allocErased vars stateAtom &&
            (LowerStackAlloc.allocSize? fs vars sizeAtom).isSome then
          return (.mem, .ctorTag 0 [.reg dst, .erased], advance loc 1)
        else throw "unsupported replay stack allocation"
      | _, _ => throw "unsupported replay stack allocation"
    let ctx : LowerCtx := ⟨⟨.anonymous, []⟩, [], p, ⟨#[], 0, #[]⟩⟩
    let n : LowerNode := ⟨0, .unreach, loc, vars, jpMap, depth, .mem, [], kont⟩
    if let some a := LowerMemory.access? ctx n then
      if fn == a.name then return (.mem, a.rep, advance loc 1)
    let fs := LowerRegFacts.atLoc p regFacts loc
    let candidates := LowerScalar.planWithFacts true fs vars fn args ++
      LowerScalar.planWithFacts false fs vars fn args
    let fitsSlice : (LowerScalar.Shape × VReg × VReg) → Bool := fun (sh, a, b) =>
      ss.take sh.len == sh.stmts a b (LowerScalar.slot ss 0) (LowerScalar.slot ss 1)
        (LowerScalar.slot ss 2) (LowerScalar.slot ss 3) (LowerScalar.slot ss (sh.len - 1))
    let ordinary := [LowerScalar.plan true vars fn args, LowerScalar.plan false vars fn args].filterMap id
    let matched := ordinary.find? fitsSlice <|> candidates.find? fitsSlice
    if matched.isNone then
      if let some m := LowerWidenZeroStep.widenMask? fn then
        if let [x] := args then
          if let some r := (LowerScalar.regsWithFacts fs vars x).find? (LowerRegFacts.hasMask fs · m) then
            return (.scalar, .reg r, loc)
    let some (sh, _, _) := matched
      | throw s!"unsupported replay application: {fn} {repr args}"
    let rd := LowerScalar.slot ss (sh.len - 1)
    return (.scalar, .reg rd, advance loc sh.len)
  | .externCall sym _ =>
    match ss with
    | .syscall dst actual _ :: _ =>
      if sym != actual then throw "replay syscall symbol mismatch"
      return (.syscall, dst.map VarRep.reg |>.getD .erased, advance loc 1)
    | _ => throw "missing replay syscall"

attribute [local instance] instDecidableEqVarRep instDecidableEqMonoCode

/-- All semantic replay inputs, excluding the search budget and the node's eventual rule. -/
private structure ReplayKey where
  code : MonoCode
  loc : IRLoc
  vars : VarMap
  jpMap : List (MonoVar × Nat)
  kont : KontMode
  depth : Option Nat
  deriving DecidableEq

/-- Pure location buckets avoid comparing syntax at unrelated IR cursors. -/
private abbrev IndexedMemo := List (IRLoc × List (ReplayKey × Nat))

private def memoBucket (memo : IndexedMemo) (loc : IRLoc) : List (ReplayKey × Nat) :=
  ((memo.find? (fun q => q.1 == loc)).map (·.2)).getD []

private def memoLookup (memo : IndexedMemo) (key : ReplayKey) : Option (ReplayKey × Nat) :=
  (memoBucket memo key.loc).find? (fun q => q.1 == key)

private def memoInsert : IndexedMemo → ReplayKey → Nat → IndexedMemo
  | [], key, id => [(key.loc, [(key, id)])]
  | (loc, entries) :: rest, key, id =>
    if loc == key.loc then (loc, (key, id) :: entries) :: rest
    else (loc, entries) :: memoInsert rest key id

private theorem memoLookup_insert (memo : IndexedMemo) (added key : ReplayKey) (id : Nat) :
    memoLookup (memoInsert memo added id) key =
      if added = key then some (added, id) else memoLookup memo key := by
  induction memo with
  | nil =>
    by_cases h : added = key
    · simp [memoInsert, memoLookup, memoBucket, h]
    · by_cases hl : added.loc = key.loc
      · simp [memoInsert, memoLookup, memoBucket, h, hl]
      · simp [memoInsert, memoLookup, memoBucket, h, hl]
  | cons bucket rest ih =>
    obtain ⟨loc, entries⟩ := bucket
    by_cases h : added = key
    · subst added
      by_cases hl : loc = key.loc
      · simp [memoInsert, memoLookup, memoBucket, hl]
      · simpa [memoInsert, memoLookup, memoBucket, hl] using ih
    · by_cases hl : loc = added.loc
      · subst loc
        by_cases hk : added.loc = key.loc
        · simp [memoInsert, memoLookup, memoBucket, h, hk]
        · simp [memoInsert, memoLookup, memoBucket, h, hk]
      · simp only [memoInsert, beq_iff_eq, ite_eq_right hl]
        by_cases hk : loc = key.loc
        · simp [memoLookup, memoBucket, h, hk]
        · simpa [memoLookup, memoBucket, h, hk] using ih

private def indexMemo : List (ReplayKey × Nat) → IndexedMemo
  | [] => []
  | (key, id) :: rest => memoInsert (indexMemo rest) key id

/-- Indexing preserves exactly the former flat full-key lookup, including first-hit priority. -/
theorem indexedMemo_lookup_eq (entries : List (ReplayKey × Nat)) (key : ReplayKey) :
    memoLookup (indexMemo entries) key = entries.find? (fun q => q.1 == key) := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨added, id⟩ := entry
    by_cases h : added = key
    · simp [indexMemo, memoLookup_insert, h]
    · simp [indexMemo, memoLookup_insert, ih, h]

/-- Replay register fact table using the shared indexed worklist inference engine.
    This is only a replay hint: the existing independent fact checker remains authoritative. -/
def replayRegFacts (p : Program) (budget : Option Nat := none) : LowerRegFacts.RegFactsCert :=
  LowerRegFacts.computeRegFactsBudget p budget

private structure ReplayState where
  nodes : Array LowerNode := #[]
  memo : IndexedMemo := []
  helpers : Array HelperBinding := #[]
  progress : Nat := 0
  joinAttempts : Nat := 0
  pruneJoins : Bool := true
  regFacts : LowerRegFacts.RegFactsCert := []
  inlineResumes : List (Nat × IRLoc) := []
  boolResumes : List Nat := []
  noScalarJoinLocs : List IRLoc := []
  usedScalarJoinLocs : List IRLoc := []
  scalarJoinRetriesLeft : Nat := 64
  lookedUpJps : List MonoVar := []
  matchedJps : List MonoVar := []
  failedBoolSlots : List (MonoVar × Nat) := []
  inDeadJp : Bool := false
  failedTailCalls : List (Lean.Name × IRLoc) := []

private def mergeVars (src dst : List MonoVar) : List MonoVar :=
  src.foldl (fun acc v => if v ∈ acc then acc else v :: acc) dst

private def mergeSlots (src dst : List (MonoVar × Nat)) : List (MonoVar × Nat) :=
  src.foldl (fun acc p => if p ∈ acc then acc else p :: acc) dst

private def restoreJpMembership (jp : MonoVar) (orig next : List MonoVar) : List MonoVar :=
  let stripped := next.filter (· != jp)
  if jp ∈ orig then jp :: stripped else stripped

private def restoreBoolSlots (jp : MonoVar) (orig next : List (MonoVar × Nat)) :
    List (MonoVar × Nat) :=
  next.filter (·.1 != jp) ++ orig.filter (·.1 == jp)

private abbrev ReplayM := EStateM String ReplayState

private instance : MonadLift (Except String) ReplayM where
  monadLift action := fun st => match action with
    | .ok result => .ok result st
    | .error msg => .error msg st

/-- Isolate join-tracking state across calls that reset `jpMap := []` so inner join IDs
    cannot collide with or pollute caller join observations. -/
private def withFreshJpScope (action : ReplayM α) : ReplayM α := fun st =>
  let fresh := { st with lookedUpJps := [], matchedJps := [], failedBoolSlots := [] }
  match EStateM.run action fresh with
  | .ok result next =>
    .ok result {
      next with
      lookedUpJps := st.lookedUpJps
      matchedJps := st.matchedJps
      failedBoolSlots := st.failedBoolSlots
    }
  | .error msg failed =>
    .error msg {
      failed with
      lookedUpJps := st.lookedUpJps
      matchedJps := st.matchedJps
      failedBoolSlots := st.failedBoolSlots
    }

/-- Public replay observations discard failed state. Speculation can inspect its progress. -/
private def ReplayM.run (action : ReplayM α) (st : ReplayState) :
    Except String (α × ReplayState) :=
  match EStateM.run action st with
  | .ok result next => .ok (result, next)
  | .error msg _ => .error msg

/-- A speculative rule restores nodes, memo, helpers, and replay cursors when its
    continuation fails, while preserving global retry budget and join observations. -/
private def attemptReplay (action : ReplayM α) : ReplayM (Option α) := fun st =>
  match EStateM.run action st with
  | .ok result next => .ok (some result) next
  | .error _ failed => .ok none {
      st with
      scalarJoinRetriesLeft := failed.scalarJoinRetriesLeft
      lookedUpJps := mergeVars failed.lookedUpJps st.lookedUpJps
      failedBoolSlots := mergeSlots failed.failedBoolSlots st.failedBoolSlots
    }

/-- Failed speculation restores the entire indexed memo as well as nodes, helpers, and resumes. -/
theorem indexedMemo_rollback (action : ReplayM α) (st : ReplayState) (msg : String)
    (h : action.run st = .error msg) :
    ((attemptReplay action).run st).map (fun (r, next) =>
      (r, next.nodes, next.memo, next.helpers, next.inlineResumes)) =
      .ok (none, st.nodes, st.memo, st.helpers, st.inlineResumes) := by
  cases ha : EStateM.run action st with
  | ok result next => simp [ReplayM.run, ha] at h
  | error cause failed =>
    simp only [ReplayM.run, EStateM.run, attemptReplay, Except.map]
    change action st = .error cause failed at ha
    rw [ha]

/-- Failed candidates restore reservations, memo and helpers. Only the deepest diagnostic
    and its high-water mark survive. Ties keep the first candidate in search order.
    Exact search pruning for `.jp jp`:
    - If `jp` was never looked up before failure (`!(jp ∈ failed.lookedUpJps)`), the candidate
      block was never observed, so no other candidate can avoid the failure.
    - If `jp` already matched a live `.jmp jp` edge (`jp ∈ failed.matchedJps`), the fixed IR
      terminator uniquely pins this block ID, so no other block can pass that `checkJmp`.
    In either case backtracking stops immediately, keeping nested `.jp` search linear. -/
private def chooseBlock (jp : MonoVar) (attempt : Block → ReplayM Nat) (blocks : List Block) :
    ReplayM Nat :=
  fun st => go blocks st none
where
  go : List Block → ReplayState → Option (String × Nat) → EStateM.Result String ReplayState Nat
    | [], st, best => .error (best.map (·.1) |>.getD "no checked replay join block")
        { st with progress := max st.progress (best.map (·.2) |>.getD 0) }
    | b :: bs, st, best =>
      let counted := {
        st with
        joinAttempts := st.joinAttempts + 1
        lookedUpJps := st.lookedUpJps.filter (· != jp)
        matchedJps := st.matchedJps.filter (· != jp)
        failedBoolSlots := st.failedBoolSlots.filter (·.1 != jp)
      }
      match EStateM.run (attempt b) counted with
      | .ok result next =>
        .ok result {
          next with
          lookedUpJps := restoreJpMembership jp st.lookedUpJps next.lookedUpJps
          matchedJps := restoreJpMembership jp st.matchedJps next.matchedJps
          failedBoolSlots := restoreBoolSlots jp st.failedBoolSlots next.failedBoolSlots
        }
      | .error cause failed =>
        let candidate := (s!"replay join block {b.id}: {cause}", failed.progress)
        let best := match best with
          | none => candidate
          | some prev => if candidate.2 > prev.2 then candidate else prev
        let wasLookedUp := jp ∈ failed.lookedUpJps
        let wasMatched := jp ∈ failed.matchedJps
        let outerLooked := mergeVars (failed.lookedUpJps.filter (· != jp)) st.lookedUpJps
        let outerSlots := mergeSlots (failed.failedBoolSlots.filter (·.1 != jp)) st.failedBoolSlots
        if !wasLookedUp || wasMatched then
          .error best.1 {
            st with
            joinAttempts := counted.joinAttempts
            progress := max st.progress best.2
            scalarJoinRetriesLeft := failed.scalarJoinRetriesLeft
            lookedUpJps := outerLooked
            matchedJps := mergeVars (failed.matchedJps.filter (· != jp)) st.matchedJps
            failedBoolSlots := outerSlots
          }
        else
          go bs {
            st with
            joinAttempts := counted.joinAttempts
            scalarJoinRetriesLeft := failed.scalarJoinRetriesLeft
            lookedUpJps := outerLooked
            failedBoolSlots := outerSlots
          } (some best)

private def context (source : MonoProgram) (p : Program) : ReplayM LowerCtx := do
  return ⟨source, [], p, ⟨(← get).nodes, 0, (← get).helpers⟩⟩

private def node (code : MonoCode) (loc : IRLoc) (vars : VarMap) (rule : LowerRule)
    (kont : KontMode) (jpMap : List (MonoVar × Nat)) (depth : Option Nat)
    (reuse : Option Nat := none) : ReplayM Nat := do
  let id := reuse.getD (← get).nodes.size
  let n : LowerNode := ⟨id, code, loc, vars, jpMap, depth, rule, [], kont⟩
  modify fun st =>
    let nodes := if reuse.isSome then st.nodes.set! id n else st.nodes.push n
    { st with nodes, progress := st.progress + 1 }
  return id

private def link (id : Nat) (succs : List Nat) : ReplayM Unit :=
  modify fun st => { st with nodes := st.nodes.modify id (fun n => { n with succs }) }

/-- Every return agrees on both the reserved resume cursor and its result representation. -/
private def inlineReturn (id dst : Nat) (loc : IRLoc) (rep : VarRep) : ReplayM Unit := do
  if let some (_, previous) := (← get).inlineResumes.find? (fun q => q.1 == id) then
    unless previous == loc do throw "replay inline returns disagree on resume location"
    let resume ← requireSome "missing replay inline resume" (← get).nodes[id]?
    unless resume.varMap.lookup? dst == some rep do
      throw "replay inline returns disagree on resume representation"
  else
    modify fun st => { st with inlineResumes := (id, loc) :: st.inlineResumes }
  modify fun st => { st with nodes := st.nodes.modify id fun n =>
    { n with irLoc := loc, varMap := (dst, rep) :: n.varMap.filter (fun q => q.1 != dst) } }

/-- Capture discovery uses the resume found by callee replay, before replaying the caller. -/
private def inlineCaptures (source : MonoProgram) (p : Program) (probe : LowerNode)
    (id dst : Nat) (vars : VarMap) : ReplayM LowerNode := do
  let ctx ← context source p
  let resume ← requireSome "missing replay inline resume" ctx.cert.nodes[id]?
  let saved := vars.filter (fun q => q.1 != dst && LowerInline.savedTo ctx probe resume q.2)
  let resume := { resume with varMap := resume.varMap.filter (fun q => q.1 == dst) ++ saved }
  modify fun st => { st with nodes := st.nodes.set! id resume }
  return resume

/-- Trivial tail destinations are finite even when their dynamic call stack is unbounded. -/
private def tailSites : Nat → MonoCode → List (Lean.Name × MonoVar)
  | 0, _ => []
  | fuel + 1, .letBind dst rhs body =>
    let here := match rhs, body with
      | .app fn _, .ret v => if v == dst then [(fn, dst)] else []
      | _, _ => []
    here ++ tailSites fuel body
  | fuel + 1, .cases _ alts dflt =>
    alts.flatMap (fun a => tailSites fuel a.2.2) ++ dflt.toList.flatMap (tailSites fuel)
  | fuel + 1, .jp _ _ jb body => tailSites fuel jb ++ tailSites fuel body
  | _ + 1, _ => []

/-- Loop destinations belong to the declaration whose recursive region is entered. -/
private def recursiveDests (d : MonoDecl) : List MonoVar :=
  ((tailSites 512 d.body).filter (fun q => q.1 == d.name)).map (·.2) |>.eraseDups

/-- Expand finite loop-unwind alternatives after replay. Helper returns cover the final graph
    because the saved hardware frame selects their actual successor dynamically. -/
private def finish (st : ReplayState) : ReplayState := Id.run do
  let mut nodes := st.nodes
  for n in st.nodes do
    if let .loop _ ds := n.kont then
      if let .ret v := n.srcCode then
        if let some rep := n.varMap.lookup? v then
          let ids := (List.range ds.length).map (nodes.size + ·)
          let succs := n.kont.site.toList.map (·.1) ++ ids
          nodes := nodes.modify n.id (fun q => { q with succs })
          for d in ds do
            nodes := nodes.push
              { n with id := nodes.size, srcCode := .ret d, varMap := [(d, rep)], jpMap := [], succs := succs }
  let returnSuccs := List.range nodes.size
  return { st with nodes := nodes.map fun n =>
    let hardwareReturn := match n.rule, n.kont, n.srcCode with
      | .inline, .loop none _, .ret _ => true
      | _, _, _ => false
    if n.rule == .helperRet || n.rule == .fallibleRet || hardwareReturn then
      { n with succs := returnSuccs }
    else n }

/-- The hidden output pointer receives a payload immediately before each constant return tag. -/
private def taggedHelper (hf : Func) (ptr : VReg) (extra : Nat) : Bool :=
  hf.blocks.any (fun b => match b.term with | .ret _ => true | _ => false) &&
    hf.blocks.all (fun b => match b.term with
      | .ret r => match b.stmts.toList.reverse with
        | .constImm tag t :: .store .b8 base off _ :: _ =>
          tag == r && base == ptr && (t == 0 || t == 1) &&
            off.toInt == Int.ofNat (8 * extra) + (if t == 1 then 8 else 0)
        | _ => false
      | _ => true)

/-- Replay may propose a scalarized success only when every exposed helper return is successful.
    The independent return checker still checks each constructor against its source node. -/
private def scalarizedOkHelper (nodes : Array LowerNode) (label : String) : Option Bool :=
  let returns := nodes.toList.filter fun n =>
    n.irLoc.helperLabel? == some label && match n.srcCode with
    | .ret _ => true
    | _ => false
  let payloads := returns.map fun n => match n.srcCode with
    | .ret v => n.varMap.lookup? v >>= LowerHelpers.okPayload?
    | _ => none
  let boolMode := payloads.any fun p => match p with
    | some (.ctorTag _ []) | some (.boolReg _) => true
    | _ => false
  if !returns.isEmpty && payloads.all (fun p => match p with
      | some (.reg _) => true
      | some (.constScalar w) => !boolMode || w == 0 || w == 1
      | some (.ctorTag t []) => boolMode && decide (t ≤ 1)
      | some (.boolReg _) => boolMode
      | _ => false) then some boolMode else none

/-- Recognize both the callee's hidden-slot ABI and the caller's exact error-word reload. -/
private def fallibleCall (p : Program) (loc : IRLoc) (blk : Block)
    (call : LowerHelperABI.CallSyntax) (pack : LowerHelperABI.Pack) (hf : Func) (ptr : VReg) : Bool := Id.run do
  unless taggedHelper hf ptr pack.stores.length && call.args.toList.getLast? == some pack.ptr do
    return false
  let some f := loc.func? p | return false
  let some tag := call.dst | return false
  let .brCmpImm .eq actual 0 _ _ err _ := blk.term | return false
  let some eb := findBlock? f.blocks.toList err | return false
  let some (Stmt.loadStack .b8 _ off) := eb.stmts[0]? | return false
  return tag == actual && blk.stmts.size == loc.stmtIdx + pack.stores.length + 2 &&
    off.toInt == pack.base.toInt + Int.ofNat (8 * pack.stores.length) + 8

/-- True when a callee body returns a tag-0 SvmStep carrying a nullary Bool constructor (`tag ≤ 1`). -/
private def hasBoolCtorReturn (bools okVars : List MonoVar) : Nat → MonoCode → Bool
  | 0, _ => false
  | fuel + 1, .letBind dst rhs body =>
    let b' := bools.filter (· != dst)
    let o' := okVars.filter (· != dst)
    match rhs with
    | .ctor tag [] =>
      hasBoolCtorReturn (if tag ≤ 1 then dst :: b' else b') o' fuel body
    | .ctor 0 [.var v, _] =>
      hasBoolCtorReturn b' (if v ∈ bools then dst :: o' else o') fuel body
    | .atom (.var v) =>
      hasBoolCtorReturn (if v ∈ bools then dst :: b' else b')
        (if v ∈ okVars then dst :: o' else o') fuel body
    | _ => hasBoolCtorReturn b' o' fuel body
  | fuel + 1, .jp _ ps jb body =>
    hasBoolCtorReturn (bools.filter (fun v => !ps.contains v))
      (okVars.filter (fun v => !ps.contains v)) fuel jb ||
    hasBoolCtorReturn bools okVars fuel body
  | fuel + 1, .cases _ alts dflt =>
    alts.any (fun a =>
      hasBoolCtorReturn (bools.filter (fun v => !a.2.1.contains v))
        (okVars.filter (fun v => !a.2.1.contains v)) fuel a.2.2) ||
    dflt.any (hasBoolCtorReturn bools okVars fuel)
  | _ + 1, .ret v => v ∈ okVars
  | _ + 1, _ => false

/-- Propose the actual two-register join. The independent exit rule checks its tag and payload. -/
private def joinedResume (p : Program) (facts : LowerRegFacts.RegFactsCert)
    (loc : IRLoc) (rep : VarRep) (wantsBool : Bool) : Option (IRLoc × VarRep) := do
  let .ctorTag k [payRep, .erased] := rep | none
  let f ← loc.func? p
  let b ← findBlock? f.blocks.toList loc.blockId
  let [.constImm _ _] := b.stmts.toList.drop loc.stmtIdx | none
  let .jmp tgt _ := b.term | none
  let tb ← findBlock? f.blocks.toList tgt
  let [tag, payload] := tb.params.toList | none
  let boolMode := match payRep with
    | .boolReg _ | .ctorTag _ [] => true
    | .reg _ => wantsBool && LowerRegFacts.RegFact.isBit payload ∈
        LowerRegFacts.atLoc p facts ⟨loc.helperLabel?, tgt, 0⟩
    | _ => false
  if tb.stmts.isEmpty then
    if let .jmp _ args := tb.term then
      if args.isEmpty then
        if let some z := (LowerFold.edgeLits f tb 0).bind LowerFold.agree? then
          if z == (k == 0) then
            return (⟨loc.helperLabel?, tgt, 0⟩,
              .ctorTag k [LowerHelpers.okResultRep boolMode payload, .erased])
  some (⟨loc.helperLabel?, tgt, 0⟩, .joinedStep tag payload)

/-- Recognize either arm of a 3-register pair-valued inline return join. -/
private def pairJoinedResume (p : Program) (loc : IRLoc) (rep : VarRep) : Option (IRLoc × VarRep) :=
  match LowerPairJoinReturn.pairOkArm? p loc rep with
  | some arm =>
    some (⟨loc.helperLabel?, arm.hdr.joinBlk, 0⟩,
      .joinedPair arm.hdr.tagParam arm.hdr.val1Param arm.hdr.val2Param)
  | none =>
    match LowerPairJoinReturn.pairErrArm? p loc rep with
    | some arm =>
      some (⟨loc.helperLabel?, arm.hdr.joinBlk, 0⟩,
        .joinedPair arm.hdr.tagParam arm.hdr.val1Param arm.hdr.val2Param)
    | none => none

/-- Prioritize join destinations with actual incoming IR edges. Preserve block order. -/
def joinCandidates (f : Func) (arity : Nat) : List Block :=
  let incoming := f.blocks.toList.flatMap (fun b => b.term.succs.toList)
  f.blocks.toList.filter (fun b => b.params.size == arity && incoming.contains b.id)

/-- A source join with no jumps still needs its independently checked body reservation. -/
private def usesJoin (j : MonoVar) : Nat → MonoCode → Bool
  | 0, _ => true
  | fuel + 1, .letBind _ _ body => usesJoin j fuel body
  | fuel + 1, .jp k _ jb body => usesJoin j fuel jb || (k != j && usesJoin j fuel body)
  | fuel + 1, .cases _ alts dflt => alts.any (fun a => usesJoin j fuel a.2.2) ||
      dflt.any (usesJoin j fuel)
  | _ + 1, .jmp k _ => k == j
  | _ + 1, _ => false

/-- Only erasure is inferred here. Register 0 stands for an unknown live result,
    never an actual register assignment. Incoming edges are independently checked. -/
private def primitiveJoinLayout (fn : Lean.Name) : Option VarRep :=
  if (storeOps.lookup fn).isSome then some (.ctorTag 0 [.erased, .erased])
  else if (loadOps.lookup fn).isSome || fn == `LeanSVM.rawStackAlloc ||
      fn == `LeanSVM.sysSecp256k1Recover || fn == `LeanSVM.sysCreateProgramAddress then
    some (.ctorTag 0 [.reg 0, .erased])
  else if let some (_, _, scalar) := LowerExtract.syscallModel? fn then
    some (.ctorTag 0 [if scalar then .reg 0 else .erased, .erased])
  else if fn == `LeanSVM.sysLog then some (.ctorTag 0 [.erased, .erased])
  else if fn == `Unit.unit || fn == `PUnit.unit then some .erased
  else none

private inductive JoinSlot where
  | erased
  | reg
  | boolReg
  deriving DecidableEq, BEq

private def joinSlotOfRep : VarRep → JoinSlot
  | .erased => .erased
  | .boolReg _ => .boolReg
  | _ => .reg

private def mergeSlot : JoinSlot → JoinSlot → JoinSlot
  | .erased, .erased => .erased
  | .boolReg, _ | _, .boolReg => .boolReg
  | .reg, _ | _, .reg => .reg

private def mergeMasks (a b : List (MonoVar × List JoinSlot)) : List (MonoVar × List JoinSlot) :=
  let mergedA := a.map fun (k, slotsA) =>
    match b.find? (fun q => q.1 == k) with
    | some (_, slotsB) =>
      if slotsA.length == slotsB.length then (k, (slotsA.zip slotsB).map fun p => mergeSlot p.1 p.2)
      else (k, slotsA)
    | none => (k, slotsA)
  mergedA ++ b.filter (fun p => !a.any (fun q => q.1 == p.1))

/-- Single-pass linear-time parameter-layout inference for join points.
    Collects known slot kinds (`erased`, `reg`, `boolReg`) for inner `.jp` binders as it descends
    into their `body`, propagating inferred layouts back into `jb` without exponential re-traversal.
    The checker independently verifies every incoming edge. -/
private def inferMasks (exact : Bool) :
    Nat → VarMap → MonoCode → List (MonoVar × List JoinSlot)
  | 0, _, _ => []
  | fuel + 1, vars, .letBind dst rhs body =>
    let rep : Option VarRep := match rhs with
      | .atom a => (atomRep vars a).toOption
      | .ctor tag [] =>
        if tag ≤ 1 && passesToJoin dst 16 body then some (.boolReg 0)
        else some (.ctorTag tag [])
      | .ctor tag args => some (.ctorTag tag (args.map fun a =>
          (atomRep vars a).toOption.getD (.reg 0)))
      | .proj idx src => match vars.lookup? src with
        | some (.ctorTag _ fs) => fs[idx]?
        | some (.joinedStep _ _) => if idx == 1 then some .erased else none
        | some (.joinedPair _ _ _) => if idx == 1 then some .erased else none
        | _ => none
      | .app fn _ => primitiveJoinLayout fn
      | _ => none
    let saved := vars.filter (fun q => q.1 != dst)
    inferMasks exact fuel (rep.toList.map (dst, ·) ++ saved) body
  | fuel + 1, vars, .jp k kps jb body =>
    let bodyMasks := inferMasks exact fuel vars body
    let jbVars := match bodyMasks.find? (fun p => p.1 == k) with
      | some (_, bs) =>
        if bs.length == kps.length then
          (kps.zip (bs.map fun
            | .erased => VarRep.erased
            | .boolReg => VarRep.boolReg 0
            | .reg => VarRep.reg 0)) ++
            vars.filter (fun q => !kps.contains q.1)
        else vars
      | none => vars
    let jbMasks := inferMasks exact fuel jbVars jb
    mergeMasks jbMasks (bodyMasks.filter (fun p => p.1 != k))
  | fuel + 1, vars, .cases discr alts dflt =>
    let isSvmStepCases :=
      match alts, dflt with
      | [(0, [_, _], _), (1, [_, _], _)], none => true
      | _, _ => false
    let armMasks := alts.foldl (init := []) fun acc (ctor, ps, body) =>
      let fields := match vars.lookup? discr with
        | some (.ctorTag _ fs) => fs
        | some (.joinedStep _ payload) => [.reg payload, .erased]
        | some (.joinedPair _ v1 v2) =>
          if ctor == 0 then [.ctorTag LowerSource.pairTag [.reg v1, .reg v2], .erased]
          else [.reg v1, .erased]
        | _ => if isSvmStepCases then [.reg 0, .erased] else []
      let armVars := ps.zip fields ++ vars.filter (fun q => !ps.contains q.1)
      mergeMasks acc (inferMasks exact fuel armVars body)
    match dflt with
    | some b => mergeMasks armMasks (inferMasks exact fuel vars b)
    | none => armMasks
  | _ + 1, vars, .jmp k args =>
    let m :=
      if exact then args.mapM fun a => (atomRep vars a).toOption.map joinSlotOfRep
      else some (args.map fun a => ((atomRep vars a).toOption.map joinSlotOfRep).getD .reg)
    match m with
    | some bs => [(k, bs)]
    | none => []
  | _ + 1, _, _ => []

private def incomingJoinMask (j : MonoVar) (exact : Bool)
    (fuel : Nat) (vars : VarMap) (body : MonoCode) : Option (List JoinSlot) :=
  (inferMasks exact fuel vars body).findSome? fun p => if p.1 == j then some p.2 else none

/-- Downgrade specific `.boolReg` slot indices to `.reg` after `checkJmp` reports a mismatch. -/
private def downgradeBoolSlots (bs : List JoinSlot) (badIdxs : List Nat) : List JoinSlot :=
  bs.zipIdx.map fun (s, i) =>
    match s with
    | .boolReg => if i ∈ badIdxs then .reg else .boolReg
    | other => other

/-- Assign registers only to live source positions, rejecting any leftover or missing slot. -/
private def joinReps : List JoinSlot → List VReg → Option (List VarRep)
  | [], [] => some []
  | .erased :: mask, regs => (joinReps mask regs).map (.erased :: ·)
  | .reg :: mask, r :: regs => (joinReps mask regs).map (.reg r :: ·)
  | .boolReg :: mask, r :: regs => (joinReps mask regs).map (.boolReg r :: ·)
  | _, _ => none

/-- Reserve before descending and memoize the complete semantic key. A repeated key can
    close an edge even at zero fuel. Inline resume slots are filled after callee replay. -/
private def replay (source : MonoProgram) (p : Program) :
    Nat → MonoCode → IRLoc → VarMap → List (MonoVar × Nat) → KontMode → Option Nat →
      Option Nat → ReplayM Nat
  | fuel, code, loc, vars, jpMap, kont, depth, reuse => do
    let key : ReplayKey := ⟨code, loc, vars, jpMap, kont, depth⟩
    if let some (_, id) := memoLookup (← get).memo key then
      if let some slot := reuse then
        let hit ← requireSome "missing replay memo node" (← get).nodes[id]?
        modify fun st => { st with nodes := st.nodes.set! slot { hit with id := slot } }
        return slot
      return id
    let fuel + 1 := fuel | throw "replay fuel exhausted"
    let reserved ← node code loc vars .control kont jpMap depth reuse
    modify fun st => { st with memo := memoInsert st.memo key reserved }
    let reuse := some reserved
    if let .direct _ := kont then
      if let some decl := source.decls.find? (fun d => d.body == code && !(recursiveDests d).isEmpty) then
        let blk ← blockAt p loc
        if loc.stmtIdx == blk.stmts.size then
          if let .jmp tgt irArgs := blk.term then
            let hdr ← blockAt p ⟨loc.helperLabel?, tgt, 0⟩
            let ps := decl.params
            let cm ← requireSome "replay recursive header parameters"
              (LowerInline.loopParams? vars ps (ps.map MonoAtom.var) hdr.params.toList irArgs.toList)
            let id ← node code loc vars .inline kont jpMap depth reuse
            let start ← withFreshJpScope (replay source p fuel code ⟨loc.helperLabel?, tgt, 0⟩ cm []
              (.loop kont.site (recursiveDests decl)) depth none)
            let first ← requireSome "missing replay recursive first binding" (← get).nodes[start]?
            link id first.succs
            let ctx ← context source p
            let n ← requireSome "missing replay recursive header" ctx.cert.nodes[id]?
            unless LowerInline.checkRecursiveHeader ctx n do throw "replay recursive header rejected"
            return id
    match code with
    | .letBind dst rhs body =>
      let foldedCtx ← context source p
      let foldedNode : LowerNode := ⟨0, code, loc, vars, jpMap, depth, .mem, [], kont⟩
      if LowerABIEndToEnd.Cursor.checkFoldedReturn foldedCtx foldedNode then
        return ← node code loc vars .mem kont jpMap depth reuse
      if let .atom _ := rhs then
        let blk ← blockAt p loc
        if loc.stmtIdx == blk.stmts.size then
          if let .jmp tgt args := blk.term then
            let hdr ← blockAt p ⟨loc.helperLabel?, tgt, 0⟩
            if args.isEmpty && hdr.params.isEmpty then
              let first ← replay source p fuel code ⟨loc.helperLabel?, tgt, 0⟩
                vars jpMap kont depth none
              let step ← requireSome "missing replay jump binding" (← get).nodes[first]?
              let id ← node code loc vars .inline kont jpMap depth reuse
              link id step.succs
              let ctx ← context source p
              let n ← requireSome "missing replay jump value" ctx.cert.nodes[id]?
              unless LowerInline.checkJumpValue ctx n do throw "replay jump value rejected"
              return id
      if let .app fn args := rhs then
        if !LowerExtract.modeledPrimitive fn then
          if let some decl := findDecl source fn then
            if decl.params.length != args.length then throw "replay inline arity"
            let blk ← blockAt p loc
            let ctx ← context source p
            let probe : LowerNode := ⟨reserved, code, loc, vars, jpMap, depth, .helperCall, [], kont⟩
            let tailKont? : Option KontMode :=
              if body == .ret dst && decl.params.Nodup then
                match kont with
                | .direct i => some (.loop i [dst])
                | .loop i ds => if dst ∈ ds then some (.loop i ds) else none
              else none
            let tryTailWrapperBody : ReplayM Nat := do
              let some nextKont := tailKont? | throw "missing tail wrapper kont"
              let reps ← args.mapM (fun a => (atomRep vars a : Except String VarRep))
              let id ← node code loc vars .inline kont jpMap depth reuse
              let callee ← withFreshJpScope (replay source p fuel decl.body loc (decl.params.zip reps) []
                nextKont depth none)
              link id [callee]
              let ctx ← context source p
              let n ← requireSome "missing tail wrapper node" ctx.cert.nodes[id]?
              unless LowerTailWrapper.checkTailWrapper ctx n do
                throw "replay tail wrapper rejected"
              return id
            let runWithTailFallback (action : ReplayM Nat) : ReplayM Nat := do
              if tailKont?.isNone then return ← action
              if (← get).failedTailCalls.contains (fn, loc) then
                throw "replay tail call failed"
              let saved ← get
              match EStateM.run action saved with
              | .ok result next =>
                set next
                return result
              | .error msg failed =>
                let seen := (fn, loc) :: failed.failedTailCalls
                let fallbackSt := {
                  saved with
                  failedTailCalls := seen
                  scalarJoinRetriesLeft := failed.scalarJoinRetriesLeft
                  lookedUpJps := mergeVars failed.lookedUpJps saved.lookedUpJps
                  failedBoolSlots := mergeSlots failed.failedBoolSlots saved.failedBoolSlots
                }
                match EStateM.run tryTailWrapperBody fallbackSt with
                | .ok result next =>
                  set next
                  return result
                | .error _ next =>
                  set {
                    failed with
                    failedTailCalls := next.failedTailCalls
                    scalarJoinRetriesLeft := next.scalarJoinRetriesLeft
                    lookedUpJps := mergeVars next.lookedUpJps failed.lookedUpJps
                    failedBoolSlots := mergeSlots next.failedBoolSlots failed.failedBoolSlots
                  }
                  throw msg
            if let some call := LowerHelperABI.callSyntax? ctx probe then
              if let some pack := call.pack then
                let abiCall : ReplayM Nat := do
                  let hf ← requireSome "missing replay ABI helper"
                    (ProgramRefinement.findHelper? p.helpers.toList call.label)
                  let cb ← blockAt p ⟨some call.label, 0, 0⟩
                  let zeros ← requireSome "invalid replay zero prefix" (zeroPrefix? hf cb.stmts.toList)
                  let ptr ← requireSome "missing replay pack parameter" hf.params.toList.getLast?
                  let unpacked ← requireSome "invalid replay unpack prefix"
                    (LowerHelperABI.unpackPrefix? ptr pack.stores.length 0 (cb.stmts.toList.drop zeros.length))
                  let packed := !pack.stores.isEmpty
                  let fallible := fallibleCall p loc blk call pack hf ptr
                  let payloadOff := pack.base.toInt + Int.ofNat (8 * pack.stores.length)
                  let sourceRegs := if packed then
                      call.args.toList.take 4 ++ pack.stores.map Prod.snd
                    else call.args.toList.dropLast
                  let calleeRegs := if packed then hf.params.toList.take 4 ++ unpacked
                    else hf.params.toList.dropLast
                  let rs ← requireSome "replay ABI arguments"
                    (LowerHelpers.Support.argumentReps vars args sourceRegs)
                  let sm ← requireSome "replay ABI parameters" (LowerHelpers.Support.bindReps [] decl.params rs)
                  let live := sm.reverse.filter (fun q => q.2 != .erased)
                  if live.length != calleeRegs.length then throw "replay ABI parameter arity"
                  let cm := sm.filter (fun q => q.2 == .erased) ++
                    (live.zip calleeRegs).map (fun (q, r) => (q.1, VarRep.reg r))
                  let rule := if packed then LowerRule.argPack else .helperCall
                  let id ← node code loc vars rule kont jpMap depth reuse
                  -- Reserve resumes before replaying the callee so its ABI mode is visible.
                  let saved := vars.filter (fun q => q.1 != dst)
                  let mut resumes := []
                  if fallible then
                    let .brCmpImm .eq _ 0 ok _ err _ := blk.term | throw "missing replay tagged branch"
                    let eb ← blockAt p ⟨loc.helperLabel?, err, 0⟩
                    let some (Stmt.loadStack .b8 er _) := eb.stmts[0]? | throw "missing replay error reload"
                    let ob ← blockAt p ⟨loc.helperLabel?, ok, 0⟩
                    let (value, start) := match ob.stmts[0]? with
                      | some (Stmt.loadStack .b8 r off) =>
                        if off.toInt == payloadOff then (VarRep.reg r, 1) else (.erased, 0)
                      | _ => (.erased, 0)
                    let oi ← node body ⟨loc.helperLabel?, ok, start⟩
                      ((dst, .ctorTag 0 [value, .erased]) :: saved) .control kont jpMap depth
                    let ei ← node body ⟨loc.helperLabel?, err, 1⟩
                      ((dst, .ctorTag 1 [.reg er, .erased]) :: saved) .control kont jpMap depth
                    resumes := [oi, ei]
                  else
                    let rd ← requireSome "missing replay packed destination" call.dst
                    let ri ← node body (advance loc (pack.stores.length + 2))
                      ((dst, .reg rd) :: saved) .control kont jpMap depth
                    resumes := [ri]
                  let callee ← node decl.body ⟨some call.label, 0, zeros.length + pack.stores.length⟩ cm .control
                    (.direct none) [] (depth.map (· + 1))
                  link id (callee :: resumes)
                  modify fun st => { st with helpers := st.helpers.push ⟨fn, call.label, callee⟩ }
                  let _ ← withFreshJpScope (replay source p fuel decl.body
                    ⟨some call.label, 0, zeros.length + pack.stores.length⟩ cm []
                    (.direct none) (depth.map (· + 1)) (some callee))
                  for ri in resumes do
                    let rn ← requireSome "missing replay ABI resume" (← get).nodes[ri]?
                    let _ ← replay source p fuel body rn.irLoc rn.varMap jpMap kont depth (some ri)
                  return id
                return ← runWithTailFallback abiCall
            if let some (.call rd lbl regs) := blk.stmts[loc.stmtIdx]? then
              let scalarCall : ReplayM Nat := do
                let hf ← requireSome "missing replay helper" (ProgramRefinement.findHelper? p.helpers.toList lbl)
                let cb ← blockAt p ⟨some lbl, 0, 0⟩
                let zeros ← requireSome "invalid replay zero prefix" (zeroPrefix? hf cb.stmts.toList)
                let rs ← requireSome "replay helper arguments"
                  (LowerHelpers.Support.argumentReps vars args regs.toList)
                let sm ← requireSome "replay helper parameters" (LowerHelpers.Support.bindReps [] decl.params rs)
                let live := sm.reverse.filter (fun q => q.2 != .erased)
                if live.length != hf.params.size then throw "replay helper parameter arity"
                let cm := sm.filter (fun q => q.2 == .erased) ++
                  (live.zip hf.params.toList).map (fun (q, r) => (q.1, VarRep.reg r))
                let id ← node code loc vars .helperCall kont jpMap depth reuse
                let callee ← withFreshJpScope (replay source p fuel decl.body
                  ⟨some lbl, 0, zeros.length⟩ cm [] (.direct none) (depth.map (· + 1)) none)
                modify fun st => { st with helpers := st.helpers.push ⟨fn, lbl, callee⟩ }
                let rd ← requireSome "replay scalar helper destination" rd
                let result := match scalarizedOkHelper (← get).nodes lbl with
                  | some boolMode => VarRep.ctorTag 0 [LowerHelpers.okResultRep boolMode rd, .erased]
                  | none => .reg rd
                let resume ← replay source p fuel body (advance loc 1)
                  ((dst, result) :: vars.filter (fun q => q.1 != dst)) jpMap kont depth none
                link id [callee, resume]
                return id
              return ← runWithTailFallback scalarCall
            if body != .ret dst && !(recursiveDests decl).isEmpty then
              if let .jmp tgt irArgs := blk.term then
                if loc.stmtIdx == blk.stmts.size then
                  let hdr ← blockAt p ⟨loc.helperLabel?, tgt, 0⟩
                  if let some cm := LowerInline.loopParams? vars decl.params args
                      hdr.params.toList irArgs.toList then
                    -- Both reservations precede descent into the recursive region.
                    let id ← node code loc vars .inline kont jpMap depth reuse
                    let resumeId ← node body loc [] .control kont [] depth
                    if hasBoolCtorReturn [] [] 64 decl.body then
                      modify fun st => { st with boolResumes := resumeId :: st.boolResumes }
                    let mode := KontMode.loop (some (resumeId, dst)) (recursiveDests decl)
                    let callee ← withFreshJpScope (replay source p fuel decl.body
                      ⟨loc.helperLabel?, tgt, 0⟩ cm [] mode depth none)
                    link id [callee]
                    let resume ← inlineCaptures source p probe resumeId dst vars
                    let _ ← withFreshJpScope (replay source p fuel body resume.irLoc resume.varMap []
                      kont depth (some resumeId))
                    let ctx ← context source p
                    let n ← requireSome "missing inline loop entry" ctx.cert.nodes[id]?
                    unless LowerInline.checkInlineLoopEntryWith LowerInline.savedTo ctx n do
                      throw "replay inline loop entry rejected"
                    return id
            if body == .ret dst then
              if let .loop _ _ := kont then
                if let .jmp tgt irArgs := blk.term then
                  if loc.stmtIdx == blk.stmts.size then
                    let hdr ← blockAt p ⟨loc.helperLabel?, tgt, 0⟩
                    if let some cm := LowerInline.loopParams? vars decl.params args
                        hdr.params.toList irArgs.toList then
                      let id ← node code loc vars .inline kont jpMap depth reuse
                      let callee ← withFreshJpScope (replay source p fuel decl.body
                        ⟨loc.helperLabel?, tgt, 0⟩ cm [] kont depth none)
                      link id [callee]
                      let ctx ← context source p
                      let n ← requireSome "missing tail replay node" ctx.cert.nodes[id]?
                      unless LowerInline.checkTailCall ctx n do throw "replay tail call rejected"
                      return id
            let runInline : ReplayM Nat := do
              let id ← node code loc vars .inline kont jpMap depth reuse
              let resumeId ← node body loc [] .ret kont [] depth
              if hasBoolCtorReturn [] [] 64 decl.body then
                modify fun st => { st with boolResumes := resumeId :: st.boolResumes }
              let reps ← args.mapM (fun a => (atomRep vars a : Except String VarRep))
              let params := decl.params.zip reps
              let callee ← withFreshJpScope (replay source p fuel decl.body loc params []
                (.direct (some (resumeId, dst))) depth none)
              link id [callee]
              let resume ← inlineCaptures source p probe resumeId dst vars
              let _ ← withFreshJpScope (replay source p fuel body resume.irLoc resume.varMap []
                kont depth (some resumeId))
              return id
            let saved ← get
            match EStateM.run runInline saved with
            | .ok id next =>
              set next
              return id
            | .error msg failed =>
              let addedCount := failed.usedScalarJoinLocs.length - saved.usedScalarJoinLocs.length
              if addedCount > 0 && failed.scalarJoinRetriesLeft > 0 then
                let newLocs := (failed.usedScalarJoinLocs.take addedCount).eraseDups
                let initQueue := (newLocs.map fun l => [l]) ++
                  (if newLocs.length > 1 then [newLocs] else [])
                let budget := min failed.scalarJoinRetriesLeft (max 32 (4 * newLocs.length))
                let mut retriesLeft := failed.scalarJoinRetriesLeft
                let mut seenLookedUp := mergeVars failed.lookedUpJps saved.lookedUpJps
                let mut seenSlots := mergeSlots failed.failedBoolSlots saved.failedBoolSlots
                let mut queue := initQueue
                let mut visited : List (List IRLoc) := []
                let mut bestMsg := msg
                let mut bestSt := failed
                for _ in List.range budget do
                  if retriesLeft == 0 then break
                  match queue with
                  | [] => break
                  | drop :: rest =>
                    queue := rest
                    let seen := visited.any fun v =>
                      v.length == drop.length && drop.all (· ∈ v)
                    if !seen then
                      visited := drop :: visited
                      retriesLeft := retriesLeft - 1
                      let retryState := {
                        saved with
                        noScalarJoinLocs := drop ++ saved.noScalarJoinLocs
                        scalarJoinRetriesLeft := retriesLeft
                      }
                      match EStateM.run runInline retryState with
                      | .ok id next =>
                        set {
                          next with
                          lookedUpJps := mergeVars seenLookedUp next.lookedUpJps
                          failedBoolSlots := mergeSlots seenSlots next.failedBoolSlots
                        }
                        return id
                      | .error msg2 failed2 =>
                        retriesLeft := failed2.scalarJoinRetriesLeft
                        seenLookedUp := mergeVars failed2.lookedUpJps seenLookedUp
                        seenSlots := mergeSlots failed2.failedBoolSlots seenSlots
                        let improved := failed2.progress > bestSt.progress
                        if improved then
                          bestMsg := msg2
                          bestSt := failed2
                        let extraCount := failed2.usedScalarJoinLocs.length - saved.usedScalarJoinLocs.length
                        if extraCount > 0 then
                          let extraLocs := (failed2.usedScalarJoinLocs.take extraCount).eraseDups
                          let more := extraLocs.filterMap fun l =>
                            if l ∈ drop then none else some (l :: drop)
                          queue := if improved then more ++ queue else queue ++ more
                set {
                  bestSt with
                  scalarJoinRetriesLeft := retriesLeft
                  lookedUpJps := seenLookedUp
                  matchedJps := saved.matchedJps
                  failedBoolSlots := seenSlots
                }
                throw bestMsg
              else
                set failed
                throw msg
      if let .app fn _ := rhs then
        if let some _ := LowerArithmetic.arithTable.find? (fun t => t.1 == fn) then
          let blk ← blockAt p loc
          let some (_, nz, _, _) := LowerArithmetic.zeroGuard? blk.term
            | throw "missing replay arithmetic guard"
          let nb ← blockAt p ⟨loc.helperLabel?, nz, 0⟩
          let .jmp join _ := nb.term | throw "missing replay arithmetic join"
          let jb ← blockAt p ⟨loc.helperLabel?, join, 0⟩
          let some out := jb.params[0]? | throw "missing replay arithmetic result"
          let id ← node code loc vars .arithDiamond kont jpMap depth reuse
          let succ ← replay source p fuel body ⟨loc.helperLabel?, join, 0⟩
            ((dst, .reg out) :: vars.filter (fun q => q.1 != dst)) jpMap kont depth none
          link id [succ]
          let ctx ← context source p
          let n ← requireSome "missing replay arithmetic node" ctx.cert.nodes[id]?
          unless LowerArithmetic.checkArithmeticDiamond ctx n do throw "replay arithmetic diamond rejected"
          return id
      let (rule, rep, next) ← binding p (← get).regFacts vars loc dst rhs body jpMap kont depth
      let continueBinding (rule : LowerRule) (rep : VarRep) (next : IRLoc) : ReplayM Nat := do
        let id ← node code loc vars rule kont jpMap depth reuse
        let retained := vars.filter (fun q => q.1 != dst)
        let vars := match rule, rep with
          | .syscall, .erased => retained
          | _, _ => (dst, rep) :: retained
        let succ ← replay source p fuel body next vars jpMap kont depth none
        link id [succ]
        if let .app `LeanSVM.rawStackAlloc _ := rhs then
          let ctx ← context source p
          let n ← requireSome "missing replay allocation node" ctx.cert.nodes[id]?
          let regFacts := (← get).regFacts
          unless LowerStackAlloc.checkStackAllocNodeWithFacts
              (LowerRegFacts.atLoc p regFacts n.irLoc) ctx n do
            throw "replay stack allocation rejected"
        return id
      continueBinding rule rep next
    | .cases discr alts dflt =>
      let id ← node code loc vars .control kont jpMap depth reuse
      let replayStatic tag fields : ReplayM Nat := do
        let (ps, body) ← match alts.find? (fun a => a.1 == tag) with
          | some (_, ps, body) => pure (ps, body)
          | none => do
            let body ← requireSome "missing static replay alternative" dflt
            pure ([], body)
        if ps.length != fields.length && !ps.isEmpty then throw "replay alternative arity"
        let vars := ps.zip fields ++ vars.filter (fun q => !ps.contains q.1)
        let succ ← replay source p fuel body loc vars jpMap kont depth none
        link id [succ]
        return id
      if let some (.ctorTag tag [payload, .erased]) := vars.lookup? discr then
        let blk ← blockAt p loc
        if let .jmp tgt args := blk.term then
          if blk.params.size == 2 && blk.stmts.isEmpty && loc.stmtIdx == 0 && args.isEmpty then
            if let some (_, ps, body) := alts.find? (fun a => a.1 == tag) then
              if ps.length == 2 then
                let armVars := ps.zip [payload, .erased] ++ vars.filter (fun q => !ps.contains q.1)
                let succ ← replay source p fuel body ⟨loc.helperLabel?, tgt, 0⟩ armVars jpMap kont depth none
                link id [succ]
                let ctx ← context source p
                let n ← requireSome "missing folded joined replay node" ctx.cert.nodes[id]?
                unless LowerControl.checkFoldedJoinedStepCases ctx n ||
                    LowerControl.checkFoldedBoolJoinedStepCases ctx n do
                  throw "replay folded joined cases rejected"
                return id
      -- An inline return resumes at this location, which may hold the caller's jump.
      -- Prefer the static case before speculating that this jump belongs to a fold.
      let blk ← blockAt p loc
      let plausibleFold := match blk.term with
        | .jmp _ args => args.isEmpty && loc.stmtIdx == blk.stmts.size
        | _ => false
      let mut staticFailure : Option (String × Nat × List MonoVar) := none
      if kont.site.isSome then
        if let some (.ctorTag tag fields) := vars.lookup? discr then
          if !plausibleFold then return ← replayStatic tag fields
          let saved ← get
          match EStateM.run (replayStatic tag fields) saved with
          | .ok result next =>
            set next
            return result
          | .error msg failed =>
            set {
              saved with
              scalarJoinRetriesLeft := failed.scalarJoinRetriesLeft
              lookedUpJps := mergeVars failed.lookedUpJps saved.lookedUpJps
              failedBoolSlots := mergeSlots failed.failedBoolSlots saved.failedBoolSlots
            }
            staticFailure := some (msg, failed.progress, failed.matchedJps)
      if let some rep := vars.lookup? discr then
        let blk ← blockAt p loc
        if let .jmp tgt args := blk.term then
          if args.isEmpty && loc.stmtIdx == blk.stmts.size then
            let bodies : List MonoCode := match rep with
              | .reg _ => alts.filterMap (fun a => if a.2.1.isEmpty then some a.2.2 else none) ++ dflt.toList
              | _ => (LowerFold.resolveBody rep alts dflt).toList
            for body in bodies do
              let accepted ← attemptReplay do
                let _ ← node code loc vars .zeroFold kont jpMap depth reuse
                let succ ← replay source p fuel body ⟨loc.helperLabel?, tgt, 0⟩ vars jpMap kont depth none
                link id [succ]
                let ctx ← context source p
                let n ← requireSome "missing replay zero fold" ctx.cert.nodes[id]?
                unless LowerFold.checkZeroFold ctx n do throw "replay zero fold rejected"
                return id
              if let some result := accepted then return result
      if let some (msg, progress, matched) := staticFailure then
        modify fun st => {
          st with
          progress := max st.progress progress
          matchedJps := mergeVars matched st.matchedJps
        }
        throw msg
      match vars.lookup? discr with
      | some (.ctorTag tag fields) => replayStatic tag fields
      | some (.joinedStep tag payload) =>
        let blk ← blockAt p loc
        let .brCmpImm .eq r imm ok ys err ns := blk.term
          | throw s!"missing joined replay branch at {loc.helperLabel?}:{loc.blockId}:{loc.stmtIdx}"
        unless r == tag && imm == 0 && ys.isEmpty && ns.isEmpty do throw "invalid joined replay branch"
        let mut succs := []
        for (ctor, tgt) in [(0, ok), (1, err)] do
          let some (_, ps, body) := alts.find? (fun a => a.1 == ctor)
            | throw "missing joined replay alternative"
          unless ps.length == 2 do throw "joined replay field arity"
          let fields := ps.zip [.reg payload, .erased]
          let armVars := fields ++ vars.filter (fun q => !ps.contains q.1)
          let arm ← replay source p fuel body ⟨loc.helperLabel?, tgt, 0⟩ armVars jpMap kont depth none
          succs := succs ++ [arm]
        link id succs
        return id
      | some (.joinedPair tag v1 v2) =>
        let blk ← blockAt p loc
        let .brCmpImm .eq r imm ok ys err ns := blk.term
          | throw s!"missing joined pair replay branch at {loc.helperLabel?}:{loc.blockId}:{loc.stmtIdx}"
        unless r == tag && imm == 0 && ys.isEmpty && ns.isEmpty do
          throw "invalid joined pair replay branch"
        let mut succs := []
        for (ctor, tgt, reps) in ([
            (0, ok, [VarRep.ctorTag LowerSource.pairTag [.reg v1, .reg v2], VarRep.erased]),
            (1, err, [VarRep.reg v1, VarRep.erased])] : List (Nat × BlockId × List VarRep)) do
          let some (_, ps, body) := alts.find? (fun a => a.1 == ctor)
            | throw "missing joined pair replay alternative"
          unless ps.length == 2 do throw "joined pair replay field arity"
          let fields := ps.zip reps
          let armVars := fields ++ vars.filter (fun q => !ps.contains q.1)
          let arm ← replay source p fuel body ⟨loc.helperLabel?, tgt, 0⟩ armVars jpMap kont depth none
          succs := succs ++ [arm]
        link id succs
        return id
      | some (.reg r) | some (.boolReg r) =>
        let blk ← blockAt p loc
        if let some (_, yes, no, t, e) := LowerControl.branchShape alts dflt blk.term then
          let yesId ← replay source p fuel yes ⟨loc.helperLabel?, t.1, 0⟩ vars jpMap kont depth none
          let noId ← replay source p fuel no ⟨loc.helperLabel?, e.1, 0⟩ vars jpMap kont depth none
          link id [yesId, noId]
          return id
        let f ← requireSome "missing replay switch function" (loc.func? p)
        let some arms := LowerControl.switchChain? f r alts dflt blk.term
          | throw (s!"unsupported replay branch at {loc.helperLabel?}:{loc.blockId}:{loc.stmtIdx}, " ++
              s!"alts={alts.length}, term={repr blk.term}")
        let mut succs := []
        for (body, tgt) in arms do
          let succ ← replay source p fuel body ⟨loc.helperLabel?, tgt, 0⟩ vars jpMap kont depth none
          succs := succs ++ [succ]
        link id succs
        return id
      | _ => throw "unsupported replay discriminant"
    | .jp j ps jb body =>
      let id := reserved
      let f ← requireSome "missing replay join function" (loc.func? p)
      let mask := incomingJoinMask j true 512 vars body <|> incomingJoinMask j false 512 vars body
      let liveArity := mask.map (fun bs => (bs.filter (· != .erased)).length)
      let prune := (← get).pruneJoins && usesJoin j 512 body
      let ordered (arity : Nat) : List Block :=
        let compatible := f.blocks.toList.filter (fun b => b.params.size == arity)
        if prune then
          let inc := joinCandidates f arity
          inc ++ compatible.filter (fun b => !(inc.any (·.id == b.id)))
        else compatible
      let candidates := ordered ps.length ++ match liveArity with
        | some arity => if arity < ps.length then ordered arity else []
        | none => []
      chooseBlock j (fun blk => do
        let tryReps (reps : List VarRep) : ReplayM Nat := do
          let captured := vars.filter (fun q => !ps.contains q.1)
          let entryVars := ps.zip reps ++ captured
          let entryLoc : IRLoc := ⟨loc.helperLabel?, blk.id, 0⟩
          let key : ReplayKey := ⟨jb, entryLoc, entryVars, jpMap, kont, depth⟩
          let entry ← match memoLookup (← get).memo key with
            | some (_, entry) => pure entry
            | none => node jb entryLoc entryVars .control kont jpMap depth
          let succ ← replay source p fuel body loc vars ((j, entry) :: jpMap.filter (fun q => q.1 != j)) kont depth none
          let prevDead := (← get).inDeadJp
          let isDead := !(j ∈ (← get).matchedJps)
          modify fun st => {
            st with
            lookedUpJps := mergeVars [j] st.lookedUpJps
            inDeadJp := prevDead || isDead
          }
          let _ ← replay source p fuel jb entryLoc entryVars jpMap kont depth (some entry)
          modify fun st => { st with inDeadJp := prevDead }
          link id [succ]
          let ctx ← context source p
          let n ← requireSome "missing replay join node" ctx.cert.nodes[id]?
          unless LowerControl.checkJp ctx n j ps jb body do throw "replay join rejected"
          return id
        match mask with
        | some bs =>
          if bs.length == ps.length && (bs.filter (· != .erased)).length == blk.params.size then
            let boolCount := (bs.filter (· == .boolReg)).length
            if boolCount == 0 then
              let reps ← requireSome "replay join erased arity" (joinReps bs blk.params.toList)
              tryReps reps
            else
              let saved ← get
              let mut curMask := bs
              let mut curSt := saved
              let mut bestErr : Option (String × ReplayState) := none
              for _ in List.range (boolCount + 1) do
                let reps ← requireSome "replay join erased arity" (joinReps curMask blk.params.toList)
                let attemptSt := {
                  curSt with
                  failedBoolSlots := curSt.failedBoolSlots.filter (·.1 != j)
                }
                match EStateM.run (tryReps reps) attemptSt with
                | .ok res next =>
                  set next
                  return res
                | .error msg failed =>
                  bestErr := match bestErr with
                    | none => some (msg, failed)
                    | some (pm, pf) =>
                      if failed.progress > pf.progress then some (msg, failed) else some (pm, pf)
                  let badIdxs := failed.failedBoolSlots.filterMap fun q =>
                    if q.1 == j then some q.2 else none
                  curSt := {
                    saved with
                    scalarJoinRetriesLeft := failed.scalarJoinRetriesLeft
                    lookedUpJps := mergeVars failed.lookedUpJps curSt.lookedUpJps
                    failedBoolSlots := mergeSlots
                      (failed.failedBoolSlots.filter (·.1 != j)) curSt.failedBoolSlots
                  }
                  if badIdxs.isEmpty then break
                  let nextMask := downgradeBoolSlots curMask badIdxs
                  if nextMask == curMask then break
                  curMask := nextMask
              match bestErr with
              | some (msg, failed) =>
                set {
                  failed with
                  scalarJoinRetriesLeft := curSt.scalarJoinRetriesLeft
                  lookedUpJps := mergeVars curSt.lookedUpJps failed.lookedUpJps
                  failedBoolSlots := mergeSlots curSt.failedBoolSlots failed.failedBoolSlots
                }
                throw msg
              | none => throw "replay join erased arity"
          else if blk.params.size == ps.length then
            tryReps (blk.params.toList.map VarRep.reg)
          else
            throw "replay join erased arity"
        | none =>
          if blk.params.size == ps.length then
            tryReps (blk.params.toList.map VarRep.reg)
          else
            throw "missing replay join erasure mask") candidates
    | .jmp j args =>
      let some (_, entry) := jpMap.find? (fun q => q.1 == j) | throw "missing replay join"
      modify fun st => { st with lookedUpJps := mergeVars [j] st.lookedUpJps }
      link reserved [entry]
      let ctx ← context source p
      let n ← requireSome "missing replay jump node" ctx.cert.nodes[reserved]?
      unless LowerControl.checkJmp ctx n j args do
        if let some en := ctx.cert.nodes[entry]? then
          let paramReps := en.varMap.take args.length
          if paramReps.length == args.length then
            let mismatched := (args.zip paramReps).zipIdx.filterMap fun ((a, (_, pRep)), idx) =>
              match pRep with
              | .boolReg _ =>
                match (atomRep vars a).toOption with
                | some (.boolReg _) => none
                | some _ => some (j, idx)
                | none => none
              | _ => none
            if !mismatched.isEmpty then
              modify fun st => { st with failedBoolSlots := mergeSlots mismatched st.failedBoolSlots }
        throw "replay jump rejected"
      modify fun st => {
        st with
        progress := st.progress + 1
        matchedJps := if st.inDeadJp then st.matchedJps else mergeVars [j] st.matchedJps
      }
      return reserved
    | .ret v =>
      match kont with
      | .direct (some (resumeId, dst)) =>
        let rep ← requireSome "missing replay return value" (vars.lookup? v)
        let st ← get
        let wantsBool := resumeId ∈ st.boolResumes
        let (resumeLoc, resumeRep) ←
          if !(loc ∈ st.noScalarJoinLocs) then
            match LowerScalarJoin.scalarJoin? p loc rep with
            | some res =>
              modify fun s => { s with usedScalarJoinLocs := loc :: s.usedScalarJoinLocs }
              pure res
            | none =>
              pure ((joinedResume p st.regFacts loc rep wantsBool <|>
                pairJoinedResume p loc rep).getD (loc, rep))
          else
            pure ((joinedResume p st.regFacts loc rep wantsBool <|>
              pairJoinedResume p loc rep).getD (loc, rep))
        inlineReturn resumeId dst resumeLoc resumeRep
        let id ← node code loc vars .inline kont jpMap depth reuse
        link id [resumeId]
        return id
      | .loop site _ =>
        if let some (resumeId, dst) := site then
          let rep ← requireSome "missing replay loop return" (vars.lookup? v)
          let wantsBool := resumeId ∈ (← get).boolResumes
          let (resumeLoc, resumeRep) :=
            (joinedResume p (← get).regFacts loc rep wantsBool <|>
              pairJoinedResume p loc rep).getD (loc, rep)
          inlineReturn resumeId dst resumeLoc resumeRep
        node code loc vars .inline kont jpMap depth reuse
      | _ =>
        let rule := if loc.helperLabel?.isSome then
          match vars.lookup? v with
          | some (.ctorTag _ _) => LowerRule.fallibleRet
          | _ => .helperRet
        else .ret
        node code loc vars rule kont jpMap depth reuse
    | _ => throw "unsupported replay control flow"

/-- Replay the extracted source against the final program before independent validation. -/
def emitRaw (entry : Lean.Name) (p : Program) (m : MonoProgram)
    (ro : LowerSemantics.MonoRodata) (prune : Bool := true) : Except String LowerEvidence :=
  match findDecl m entry with
  | none => .error "missing replay entry"
  | some d =>
    match d.params with
    | [arg] =>
      match (replay m p 512 d.body ⟨none, 0, 0⟩ [(arg, .reg 0)] []
          (.direct none)
          (some 0) none).run { pruneJoins := prune, regFacts := replayRegFacts p } with
      | .error msg => .error msg
      | .ok (root, st) => .ok ⟨m, ro, ⟨(finish st).nodes, root, st.helpers⟩⟩
    | _ => .error "replay entry must be unary"

/-- Diagnostic count of actual block attempts, optionally using the former arity-only search.
    Failed choices retain only this counter. Transactional replay still restores the whole state. -/
def joinSearchAttempts (entry : Lean.Name) (p : Program) (m : MonoProgram)
    (prune : Bool := true) : Except String Nat := do
  let d ← requireSome "missing replay entry" (findDecl m entry)
  let [arg] := d.params | throw "replay entry must be unary"
  let facts := replayRegFacts p
  let (_, st) ← (replay m p 512 d.body ⟨none, 0, 0⟩ [(arg, .reg 0)] []
    (.direct none) (some 0) none).run { pruneJoins := prune, regFacts := facts }
  return st.joinAttempts

/-- Replay only the supplied final program, then run the independent whole-program checker.
    No node state exists during production lowering or any of its abandoned retries. -/
def emit (env : Lean.Environment) (entry : Lean.Name) (p : Program) : Except String LowerEvidence := do
  let (m, ro) ← LowerExtract.extractForLower env entry
  let ev ← emitRaw entry p m ro
  if LowerABIEndToEnd.validateLowerProgramABI ev.monoProg ev.rodata p ev.lowerCert then return ev
  else throw "replayed lowering certificate rejected"

/-- Successful emission always passes the independent checker. -/
theorem emit_valid (env : Lean.Environment) (entry : Lean.Name) (p : Program)
    (ev : LowerEvidence) (h : emit env entry p = .ok ev) :
    LowerABIEndToEnd.validateLowerProgramABI ev.monoProg ev.rodata p ev.lowerCert = true := by
  unfold emit at h
  cases hx : LowerExtract.extractForLower env entry with
  | error msg => simp [hx, bind, Except.bind] at h
  | ok pair =>
    simp only [hx, bind, Except.bind] at h
    cases hr : emitRaw entry p pair.1 pair.2 with
    | error msg => simp [hr] at h
    | ok raw =>
      simp only [hr] at h
      split at h
      · cases h
        assumption
      · cases h

/-- Raw replay preserves its supplied source and rodata. -/
theorem emitRaw_extracted (entry : Lean.Name) (p : Program) (m : MonoProgram)
    (ro : LowerSemantics.MonoRodata) (ev : LowerEvidence) (h : emitRaw entry p m ro = .ok ev) :
    ev.monoProg = m ∧ ev.rodata = ro := by
  unfold emitRaw at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · cases h
        exact ⟨rfl, rfl⟩
    · cases h

/-- Replay evidence is bound to this environment and entrypoint's extraction. -/
theorem emit_extracted (env : Lean.Environment) (entry : Lean.Name) (p : Program)
    (ev : LowerEvidence) (h : emit env entry p = .ok ev) :
    LowerExtract.extractForLower env entry = .ok (ev.monoProg, ev.rodata) := by
  unfold emit at h
  cases hx : LowerExtract.extractForLower env entry with
  | error msg => simp [hx, bind, Except.bind] at h
  | ok pair =>
    rcases pair with ⟨m, ro⟩
    simp only [hx, bind, Except.bind] at h
    cases hr : emitRaw entry p m ro with
    | error msg => simp [hr] at h
    | ok raw =>
      simp only [hr] at h
      split at h
      · cases h
        obtain ⟨hm, hro⟩ := emitRaw_extracted entry p m ro ev hr
        rw [hm, hro]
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

/-- A join body uses two ordered parameters and the captured entry pointer. -/
def capturedJoinBody : MonoCode :=
  .letBind 4 (.app ``UInt64.add [.var 2, .var 3])
    (.letBind 5 (.externCall "sol_set_return_data" [.var 0, .var 4])
      (.letBind 6 (.ctor 0 []) (.ret 6)))

def capturedJoinJump : MonoCode := .jmp 10 [.var 0, .var 1]

/-- Both branch edges share the same IR cursor and source continuation. -/
def capturedJoinCode : MonoCode :=
  .letBind 1 (.atom (.lit (.uint64 7)))
    (.jp 10 [2, 3] capturedJoinBody
      (.cases 0 [(0, [], capturedJoinJump), (1, [], capturedJoinJump)] none))

def capturedJoinSource : MonoProgram :=
  ⟨`capturedJoin, [⟨`capturedJoin, [0], capturedJoinCode⟩]⟩

def capturedJoinTarget : Program :=
  { entry := { name := "capturedJoin", params := #[0], isEntry := true, blocks := #[
      { id := 0, stmts := #[.constImm 1 7], term := .br 0 1 #[] 1 #[] },
      { id := 1, term := .jmp 2 #[0, 1] },
      { id := 2, params := #[2, 3], stmts := #[
          .binOp .add64 4 2 3, .syscall none "sol_set_return_data" #[0, 4], .constImm 6 0],
        term := .ret 6 }] }
    rodata := ByteArray.empty }

open Lean Elab Term in
elab "captured_join_certificate" : term => do
  let result := replay capturedJoinSource capturedJoinTarget 32 capturedJoinCode
    ⟨none, 0, 0⟩ [(0, .reg 0)] [] (.direct none) (some 0) none
  match result.run {} with
  | .error msg => throwError "captured join replay: {msg}"
  | .ok (root, st) => return toExpr (LowerCert.mk st.nodes root #[])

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


/-- A reserved graph header can be revisited with no remaining expansion budget. -/
private def memoBackEdge : ReplayM Nat := do
  let code : MonoCode := .jmp 10 []
  let loc : IRLoc := ⟨none, 0, 0⟩
  let jps := [(10, 0)]
  let id ← node code loc [] .control (.direct none) jps (some 0)
  let key : ReplayKey := ⟨code, loc, [], jps, .direct none, some 0⟩
  modify fun st => { st with memo := memoInsert [] key id }
  let back ← replay capturedJoinSource capturedJoinTarget 0 code loc [] jps (.direct none) (some 0) none
  link id [back]
  return id

/-- Graph construction closes a finite back-edge without allocating a duplicate header. -/
theorem replay_reserved_backEdge :
    (memoBackEdge.run {}).toOption.map (fun (root, st) =>
      (root, st.nodes.size, st.nodes[0]?.map (·.succs))) = some (0, 1, some [0]) := by
  simp only [memoBackEdge, replay]
  cbv

private def replayKeyProbe : ReplayM Nat := do
  let code : MonoCode := .ret 0
  let loc : IRLoc := ⟨none, 0, 0⟩
  let vars : VarMap := [(0, .reg 0)]
  let _ ← replay capturedJoinSource capturedJoinTarget 1 code loc vars [] (.direct none) (some 0) none
  let _ ← replay capturedJoinSource capturedJoinTarget 0 code loc vars [] (.direct none) (some 0) none
  let _ ← replay capturedJoinSource capturedJoinTarget 1 (.ret 1) loc vars [] (.direct none) (some 0) none
  let _ ← replay capturedJoinSource capturedJoinTarget 1 code ⟨none, 1, 0⟩ vars [] (.direct none) (some 0) none
  let _ ← replay capturedJoinSource capturedJoinTarget 1 code loc [] [] (.direct none) (some 0) none
  let _ ← replay capturedJoinSource capturedJoinTarget 1 code loc vars [(10, 0)] (.direct none) (some 0) none
  let _ ← replay capturedJoinSource capturedJoinTarget 1 code loc vars [] (.loop none [1]) (some 0) none
  replay capturedJoinSource capturedJoinTarget 1 code loc vars [] (.direct none) none none

/-- Equality reuses a node at zero fuel. Changing any of the six key fields reserves a new node. -/
theorem replay_key_fields :
    (replayKeyProbe.run {}).toOption.map (fun (last, st) => (last, st.nodes.size)) = some (6, 7) := by
  simp only [replayKeyProbe, replay]
  cbv

private def replayFlowProbe : ReplayM Nat :=
  replay capturedJoinSource capturedJoinTarget 2
    (.letBind 1 (.atom (.lit (.uint64 7))) (.ret 1)) ⟨none, 0, 0⟩ [(0, .reg 0)]
    [(10, 7)] (.loop none [8]) (some 3) none

/-- Nonzero depth, join maps and nontrivial continuation modes survive an ordinary binding. -/
theorem replay_flow_fields :
    (replayFlowProbe.run {}).toOption.map (fun (_, st) =>
      st.nodes.toList.map (fun n => (n.jpMap, n.kont, n.callDepth?))) =
        some [([(10, 7)], .loop none [8], some 3), ([(10, 7)], .loop none [8], some 3)] := by
  cbv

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
  let result := replay source target 32 code
    ⟨none, 0, 0⟩ [(0, .reg 0)] [] (.direct none) (some 0) none
  match result.run {} with
  | .error msg => throwError "inline regression replay: {msg}"
  | .ok (root, st) => return toExpr (LowerCert.mk st.nodes root #[])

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

end LowerTrace
end LeanSVM.Compiler

#print axioms LeanSVM.Compiler.lowerEntrypointWithCert_program
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerTrace."

#print axioms LeanSVM.Compiler.LowerTrace.indexedMemo_lookup_eq
#print axioms LeanSVM.Compiler.LowerTrace.indexedMemo_rollback
#print axioms LeanSVM.Compiler.LowerTrace.replay_reserved_backEdge
#print axioms LeanSVM.Compiler.LowerTrace.replay_key_fields
#print axioms LeanSVM.Compiler.LowerTrace.replay_flow_fields
