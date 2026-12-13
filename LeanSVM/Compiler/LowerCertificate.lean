/-
  LeanSVM.Compiler.LowerCertificate
  Step 6 of the compiler-verification chain (`aeyakovenko/lean-svm#69`): shared compositional
  lowering-certificate data structures (`VarRep`, `VarMap`, `IRLoc`, `LowerRule`, `LowerNode`,
  `HelperBinding`, `LowerCert`, `LowerCtx`), the state-correspondence relation `StateRel`
  (parameterized by an explicit call-frame stack `KontRel`, an IR cursor stack and a join-point
  correspondence `JpEnvRel`), the per-node obligation `NodeSimulation`, the executable link checker
  `checkNodeLinks` with its soundness theorem, the balanced IR stack execution `StackSegs`
  (lifted to `IRSegs` through `IRStep.call`), and the graph-composition theorem
  `simulation_compose` which turns per-node simulations into `LowerRefines`, together with an
  end-to-end non-vacuity witness. Steps 7-20 plug in per-rule checkers via `RuleSound`.
-/
import LeanSVM.Compiler.LowerObservation
import LeanSVM.Compiler.LowerSource
import LeanSVM.Compiler.LowerSemantics
import LeanSVM.Compiler.LowerIRBridge
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler.LowerCertificate

open LeanSVM
open LeanSVM.SBPF
open LeanSVM.Compiler
open LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.LowerIRBridge


/-! ## 1. Certificate data structures -/

/-- How a source variable is represented at an IR cursor. -/
inductive VarRep where
  | reg (r : VReg)
  | boolReg (r : VReg)
  /-- Zero selects ok, nonzero selects err. Both carry a scalar payload and an erased state. -/
  | joinedStep (tag payload : VReg)
  /-- Zero selects ok with pair `(v1, v2)`, nonzero selects err with scalar `v1`. -/
  | joinedPair (tag v1 v2 : VReg)
  | constScalar (v : UInt64)
  | constNat (n : Nat)
  | erased
  | ctorTag (tag : Nat) (fields : List VarRep)

/-- Pure finite association list from source variables to their IR representation. -/
abbrev VarMap := List (MonoVar × VarRep)

/-- First representation recorded for `v`. -/
def VarMap.lookup? (m : VarMap) (v : MonoVar) : Option VarRep :=
  (m.find? (fun p => p.1 == v)).map (·.2)

/-- Static IR program point: `none` is the entry function, `some l` the helper whose
    `Func.labelPrefix` is `l` (exactly what `IRStep.call` resolves through `findHelper?`). -/
structure IRLoc where
  helperLabel? : Option String
  blockId      : BlockId
  stmtIdx      : Nat
  deriving DecidableEq

/-- Lowering rule applying at a certificate node. -/
inductive LowerRule where
  | val | layout | scalar | arith | mem | syscall | rodata | control | ret
  | zeroFold | inline | helperCall | helperRet | argPack | fallibleRet | arithDiamond
  deriving DecidableEq, Repr

/-- Exact resume-node index and source destination of an exposed inline frame. -/
abbrev InlineSite := Option (Nat × MonoVar)

/-- Finite continuation shape, independent of the hardware call depth. -/
inductive KontMode where
  | direct (site : InlineSite)
  | loop (site : InlineSite) (dsts : List MonoVar)
  deriving DecidableEq

def KontMode.site : KontMode → InlineSite
  | .direct i | .loop i _ => i

/-- One certificate node: a source code point related to an IR program point.
    `jpMap` lists the active source join points (variable ↦ certificate node of the join body),
    `callDepth? = some d` pins the number of pending hardware call frames at this node.
    `kont` records inline returns and arbitrarily many trivial source tail frames. -/
structure LowerNode where
  id         : Nat
  srcCode    : MonoCode
  irLoc      : IRLoc
  varMap     : VarMap
  jpMap      : List (MonoVar × Nat)
  callDepth? : Option Nat
  rule       : LowerRule
  succs      : List Nat
  kont       : KontMode := .direct none

/-- Binds a source declaration to a target helper (by `Func.labelPrefix`) and its entry node. -/
structure HelperBinding where
  declName    : Lean.Name
  helperLabel : String
  entryNode   : Nat

/-- A lowering certificate: a graph of nodes with an entry and helper bindings. -/
structure LowerCert where
  nodes   : Array LowerNode
  entry   : Nat
  helpers : Array HelperBinding

/-- Everything a certificate talks about. -/
structure LowerCtx where
  source : MonoProgram
  rodata : MonoRodata
  target : Program
  cert   : LowerCert

/-- One pending source call frame: the certificate node the callee returns to and the caller's
    destination register of the matching IR `.call`. -/
structure CallFrameRel where
  retNode : Nat
  dst?    : Option VReg

/-! ## 2. Static IR resolution -/

/-- Function designated by an IR location (helpers are found by label, as `IRStep.call` does). -/
def IRLoc.func? (p : Program) (l : IRLoc) : Option Func :=
  match l.helperLabel? with
  | none => some p.entry
  | some lbl => findHelper? p.helpers.toList lbl

/-- Block designated by an IR location with an in-bounds statement index. -/
def IRLoc.Resolves (p : Program) (l : IRLoc) : Prop :=
  ∃ f blk, l.func? p = some f ∧ findBlock? f.blocks.toList l.blockId = some blk ∧
    l.stmtIdx ≤ blk.stmts.size

/-- Executable counterpart of `IRLoc.Resolves`. -/
def checkIRLoc (p : Program) (l : IRLoc) : Bool :=
  match l.func? p with
  | none => false
  | some f =>
    match findBlock? f.blocks.toList l.blockId with
    | none => false
    | some blk => decide (l.stmtIdx ≤ blk.stmts.size)

theorem checkIRLoc_sound (p : Program) (l : IRLoc) (h : checkIRLoc p l = true) :
    l.Resolves p := by
  unfold checkIRLoc at h
  cases hf : l.func? p with
  | none => simp [hf] at h
  | some f =>
    cases hb : findBlock? f.blocks.toList l.blockId with
    | none => simp [hf, hb] at h
    | some blk =>
      simp only [hf, hb, decide_eq_true_eq] at h
      exact ⟨f, blk, hf, hb, h⟩

/-- Every source rodata table is embedded byte-for-byte in the target `.rodata` pool at the span
    recorded by one of the target's table certificates. -/
def RodataBound (ro : MonoRodata) (p : Program) : Prop :=
  ∀ t ∈ ro, ∃ tb ∈ p.rodataTables.toList, tb.byteLen = t.2.size ∧
    tb.roOff.toNat + tb.byteLen ≤ p.rodata.size ∧
    ∀ i, i < tb.byteLen → p.rodata.data[tb.roOff.toNat + i]? = t.2.data[i]?

instance (ro : MonoRodata) (p : Program) : Decidable (RodataBound ro p) := by
  unfold RodataBound
  infer_instance

/-! ## 3. State correspondence -/

mutual
/-- A variable representation matches a runtime value under IR state `st`. -/
def VarRep.Matches (st : IRState) : VarRep → MonoVal → Prop
  | .joinedStep tag payload, v =>
    v = .ctor (if st.vregs tag = 0 then 0 else 1) [.scalar (st.vregs payload), .erased]
  | .joinedPair tag v1 v2, v =>
    if st.vregs tag = 0 then
      v = .ctor 0 [.ctor LowerSource.pairTag [.scalar (st.vregs v1), .scalar (st.vregs v2)], .erased]
    else
      v = .ctor 1 [.scalar (st.vregs v1), .erased]
  | .boolReg r, .scalar v => st.vregs r = v ∧ (v = 0 ∨ v = 1)
  | .boolReg r, .ctor t fs => fs = [] ∧ t ≤ 1 ∧ st.vregs r = UInt64.ofNat t
  | .reg r, .scalar v => st.vregs r = v
  | .constScalar a, .scalar v => a = v
  | .constNat a, .nat b => a = b
  | .erased, .erased => True
  | .ctorTag t fs, .ctor t' vs => t = t' ∧ VarRep.MatchesList st fs vs
  | _, _ => False

/-- Pointwise `VarRep.Matches` over field lists. -/
def VarRep.MatchesList (st : IRState) : List VarRep → List MonoVal → Prop
  | [], [] => True
  | r :: rs, v :: vs => VarRep.Matches st r v ∧ VarRep.MatchesList st rs vs
  | _, _ => False
end

/-- Innermost-first lookup in a captured join-point environment. -/
def findJpIn (jps : List (MonoVar × MonoJp)) (j : MonoVar) : Option MonoJp :=
  (jps.find? (fun p => p.1 == j)).map (·.2)

/-- Join-point correspondence, recursive through the captured environments: every active join
    point resolves to a source closure whose body is the srcCode of its certificate node, whose
    parameters are represented by the leading entries of that node's `varMap` in order, whose
    captured variables match under `st`, and whose captured join points `jp.jps` are in turn
    related to that node's `jpMap`. -/
inductive JpEnvRel (ctx : LowerCtx) :
    List (MonoVar × Nat) → List (MonoVar × MonoJp) → IRState → Prop
  | mk {jpMap : List (MonoVar × Nat)} {jps : List (MonoVar × MonoJp)} {st : IRState} :
      (∀ q ∈ jpMap, ∃ jp n', findJpIn jps q.1 = some jp ∧ ctx.cert.nodes[q.2]? = some n' ∧
        n'.srcCode = jp.body ∧ (n'.varMap.take jp.params.length).map Prod.fst = jp.params ∧
        ∀ e ∈ n'.varMap, e.1 ∉ jp.params → ∃ val, jp.vars e.1 = some val ∧ e.2.Matches st val) →
      (∀ q ∈ jpMap, ∀ jp n', findJpIn jps q.1 = some jp → ctx.cert.nodes[q.2]? = some n' →
        JpEnvRel ctx n'.jpMap jp.jps st) →
      JpEnvRel ctx jpMap jps st

theorem JpEnvRel.nil (ctx : LowerCtx) (jps : List (MonoVar × MonoJp)) (st : IRState) :
    JpEnvRel ctx [] jps st :=
  .mk (fun _ hq => absurd hq (by simp)) (fun _ hq => absurd hq (by simp))

mutual
/-- Registers recursively occurring in constructor representations must also survive. -/
def avoids (r : VReg) : VarRep → Bool
  | .joinedStep tag payload => r != tag && r != payload
  | .joinedPair tag v1 v2 => r != tag && r != v1 && r != v2
  | .reg s | .boolReg s => r != s
  | .ctorTag _ fs => avoidsFields r fs
  | _ => true
def avoidsFields (r : VReg) : List VarRep → Bool
  | [] => true
  | f :: fs => avoids r f && avoidsFields r fs
end

@[simp] theorem avoidsFields_eq (r : VReg) (fs : List VarRep) :
    avoidsFields r fs = fs.all (avoids r) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [avoidsFields, ih]

/-- Compute a finite join-point closure, retaining cycles without recursive unfolding. -/
def jpClosure (ctx : LowerCtx) (roots : List (MonoVar × Nat)) : List Nat :=
  Nat.repeat (fun ids => (ids ++ ids.flatMap (fun i =>
    match ctx.cert.nodes[i]? with
    | none => []
    | some n => n.jpMap.map Prod.snd)).eraseDups) ctx.cert.nodes.size (roots.map Prod.snd)

/-- A closed finite set of join nodes whose captured representations avoid the write. -/
def jpProtected (ctx : LowerCtx) (r : VReg) (roots : List (MonoVar × Nat)) : Prop :=
  let ids := jpClosure ctx roots
  (∀ q ∈ roots, q.2 ∈ ids) ∧ ∀ i ∈ ids, ∃ n, ctx.cert.nodes[i]? = some n ∧
    (∀ p ∈ n.varMap, avoids r p.2 = true) ∧ ∀ q ∈ n.jpMap, q.2 ∈ ids

instance (ctx : LowerCtx) (r : VReg) (roots : List (MonoVar × Nat)) :
    Decidable (jpProtected ctx r roots) := by
  unfold jpProtected
  infer_instance

/-- Local execution with opaque hardware calls. Callee registers have a separate scope. -/
inductive InlineFuture (p : Program) : IRCursor → IRCursor → Prop
  | refl (c) : InlineFuture p c c
  | step {a b c} : IRStep p a b → InlineFuture p b c → InlineFuture p a c
  | call {c dst lbl args rest rv mem host} :
      c.stmts = .call dst lbl args :: rest →
      InlineFuture p c { c with stmts := rest, st := hostResult c.st dst rv mem, env := host }
  | trans {a b c} : InlineFuture p a b → InlineFuture p b c → InlineFuture p a c

theorem InlineFuture.of_segs {p a b} (h : IRSegs p a b) : InlineFuture p a b :=
  match h with
  | .refl c => .refl c
  | .step hs tail => .step hs (InlineFuture.of_segs tail)

/-- A static resume location matches the cursor after any incoming parameter writes. -/
def IRLoc.AtCursor (loc : IRLoc) (p : Program) (c : IRCursor) : Prop :=
  loc.func? p = some c.func ∧ c.bid = loc.blockId ∧
    ∃ blk, findBlock? c.func.blocks.toList c.bid = some blk ∧
      c.stmts = blk.stmts.toList.drop loc.stmtIdx

/-- Execution in one register scope stops on first reaching the matching resume cursor.
A jump into the resume block still executes its incoming parameter writes. -/
inductive InlineFutureTo (p : Program) (resume : IRLoc) : IRCursor → IRCursor → Prop
  | refl (c) : InlineFutureTo p resume c c
  | step {a b c} : ¬ resume.AtCursor p a → IRStep p a b →
      InlineFutureTo p resume b c → InlineFutureTo p resume a c
  | call {c dst lbl args rest rv mem host} :
      ¬ resume.AtCursor p c → c.stmts = .call dst lbl args :: rest →
      InlineFutureTo p resume c
        { c with stmts := rest, st := hostResult c.st dst rv mem, env := host }
  | trans {a b c} : InlineFutureTo p resume a b → InlineFutureTo p resume b c →
      InlineFutureTo p resume a c

/-- Forgetting the stopping condition yields an ordinary local execution. -/
theorem InlineFutureTo.toFuture {p resume a b} (h : InlineFutureTo p resume a b) :
    InlineFuture p a b := by
  induction h with
  | refl c => exact .refl c
  | step _ hs _ ih => exact .step hs ih
  | call _ hs => exact .call hs
  | trans _ _ ih ih' => exact .trans ih ih'

/-- Once the matching cursor is reached, even transitive execution cannot step past it. -/
theorem InlineFutureTo.eq_of_atResume {p resume a b} (h : InlineFutureTo p resume a b)
    (ha : resume.AtCursor p a) : b = a := by
  induction h with
  | refl => rfl
  | step hn _ _ => exact False.elim (hn ha)
  | call hn _ => exact False.elim (hn ha)
  | trans _ _ ih ih' =>
    have hb := ih ha
    have hc := ih' (hb ▸ ha)
    exact hc.trans hb

/-- All resume locations suspended in a source-only continuation chain. -/
inductive Pending (ctx : LowerCtx) : Option (Nat × MonoVar) → IRLoc → Prop
  | head {j dst t} : ctx.cert.nodes[j]? = some t → Pending ctx (some (j, dst)) t.irLoc
  | parent {j dst t l} : ctx.cert.nodes[j]? = some t → Pending ctx t.kont.site l →
      Pending ctx (some (j, dst)) l

/-- Local execution stops before departing any suspended inline resume location. -/
def GuardedFuture (ctx : LowerCtx) (site : Option (Nat × MonoVar)) (a b : IRCursor) : Prop :=
  InlineFuture ctx.target a b ∧ ∀ l, Pending ctx site l → InlineFutureTo ctx.target l a b

theorem GuardedFuture.refl {ctx site} (a : IRCursor) : GuardedFuture ctx site a a :=
  ⟨.refl a, fun _ _ => .refl a⟩

theorem GuardedFuture.single {ctx site a b}
    (hn : ∀ l, Pending ctx site l → ¬ l.AtCursor ctx.target a) (hs : IRStep ctx.target a b) :
    GuardedFuture ctx site a b :=
  ⟨.step hs (.refl b), fun l hl => .step (hn l hl) hs (.refl b)⟩

theorem GuardedFuture.call {ctx site c dst lbl args rest rv mem host}
    (hn : ∀ l, Pending ctx site l → ¬ l.AtCursor ctx.target c)
    (hs : c.stmts = .call dst lbl args :: rest) :
    GuardedFuture ctx site c
      { c with stmts := rest, st := hostResult c.st dst rv mem, env := host } :=
  ⟨.call hs, fun l hl => .call (hn l hl) hs⟩

theorem GuardedFuture.trans {ctx site a b c}
    (hab : GuardedFuture ctx site a b) (hbc : GuardedFuture ctx site b c) :
    GuardedFuture ctx site a c :=
  ⟨.trans hab.1 hbc.1, fun l hl => .trans (hab.2 l hl) (hbc.2 l hl)⟩

theorem GuardedFuture.pop {ctx j dst t a b} (ht : ctx.cert.nodes[j]? = some t)
    (h : GuardedFuture ctx (some (j, dst)) a b) : GuardedFuture ctx t.kont.site a b :=
  ⟨h.1, fun l hl => h.2 l (.parent ht hl)⟩

/-- Compare resolved cursor shapes rather than labels or possibly aliased statement indices. -/
def locationsApart (p : Program) (a b : IRLoc) : Bool :=
  match a.func? p, b.func? p with
  | some f, some g =>
    match findBlock? f.blocks.toList a.blockId, findBlock? g.blocks.toList b.blockId with
    | some ab, some bb => decide (f.blocks ≠ g.blocks ∨ a.blockId ≠ b.blockId ∨
        ab.stmts.toList.drop a.stmtIdx ≠ bb.stmts.toList.drop b.stmtIdx)
    | _, _ => false
  | _, _ => false

theorem locationsApart_sound {p a b c} (h : locationsApart p a b = true)
    (hb : b.AtCursor p c) : ¬ a.AtCursor p c := by
  intro ha
  obtain ⟨haf, hab, ab, hablk, has⟩ := ha
  obtain ⟨hbf, hbb, bb, hbblk, hbs⟩ := hb
  have hablk' : findBlock? c.func.blocks.toList a.blockId = some ab := hab ▸ hablk
  have hbblk' : findBlock? c.func.blocks.toList b.blockId = some bb := hbb ▸ hbblk
  simp only [locationsApart, haf, hbf, hablk', hbblk', ne_eq, not_true_eq_false,
    false_or, decide_eq_true_eq] at h
  exact h.elim (fun hn => hn (hab.symm.trans hbb)) (fun hn => hn (has.symm.trans hbs))

/-- Fuel bounds traversal even for malformed cyclic certificates. -/
def pendingNotAtAux (ctx : LowerCtx) : Nat → Option (Nat × MonoVar) → IRLoc → Bool
  | 0, _, _ => false
  | _ + 1, none, _ => true
  | fuel + 1, some (j, _), loc => match ctx.cert.nodes[j]? with
    | none => false
    | some t => locationsApart ctx.target t.irLoc loc && pendingNotAtAux ctx fuel t.kont.site loc

/-- Check every suspended resume, rejecting missing nodes and cyclic chains. -/
def pendingNotAt (ctx : LowerCtx) (site : Option (Nat × MonoVar)) (loc : IRLoc) : Bool :=
  pendingNotAtAux ctx (ctx.cert.nodes.size + 1) site loc

theorem pendingNotAtAux_sound {ctx fuel site loc c} (h : pendingNotAtAux ctx fuel site loc = true)
    (hc : loc.AtCursor ctx.target c) : ∀ l, Pending ctx site l → ¬ l.AtCursor ctx.target c := by
  induction fuel generalizing site with
  | zero => simp [pendingNotAtAux] at h
  | succ fuel ih =>
    intro l hl
    cases hl with
    | head ht =>
      have hh := Bool.and_eq_true_iff.mp (by simpa only [pendingNotAtAux, ht] using h)
      exact locationsApart_sound hh.1 hc
    | parent ht hp =>
      have hh := Bool.and_eq_true_iff.mp (by simpa only [pendingNotAtAux, ht] using h)
      exact ih hh.2 l hp

/-- A successful check covers every location in the inductive pending chain. -/
theorem pendingNotAt_sound {ctx site loc c} (h : pendingNotAt ctx site loc = true)
    (hc : loc.AtCursor ctx.target c) : ∀ l, Pending ctx site l → ¬ l.AtCursor ctx.target c :=
  pendingNotAtAux_sound h hc

/-- Construct a guarded single step from the executable full-chain check. -/
theorem GuardedFuture.single_checked {ctx site loc a b}
    (hn : pendingNotAt ctx site loc = true) (hloc : loc.AtCursor ctx.target a)
    (hs : IRStep ctx.target a b) : GuardedFuture ctx site a b :=
  .single (pendingNotAt_sound hn hloc) hs

/-- Hardware return effects stay in the caller register scope. -/
theorem GuardedFuture.call_checked {ctx site loc c dst lbl args rest rv mem host}
    (hn : pendingNotAt ctx site loc = true) (hloc : loc.AtCursor ctx.target c)
    (hs : c.stmts = .call dst lbl args :: rest) :
    GuardedFuture ctx site c
      { c with stmts := rest, st := hostResult c.st dst rv mem, env := host } :=
  .call (pendingNotAt_sound hn hloc) hs

/-- Saved captures are required only up to the matching inline resume location. -/
def InlineSavedTo (ctx : LowerCtx) (resume : IRLoc) (c : IRCursor) (r : VarRep) (v : MonoVal) : Prop :=
  ∀ c', InlineFutureTo ctx.target resume c c' → r.Matches c'.st v

/-- Scoped captures transport along an execution that has not passed their own resume. -/
theorem InlineSavedTo.transport {ctx resume a b r v}
    (h : InlineSavedTo ctx resume a r v) (hr : InlineFutureTo ctx.target resume a b) :
    InlineSavedTo ctx resume b r v := by
  intro c hc
  exact h c (.trans hr hc)

/-- A saved value remains valid after every possible future execution in this register scope. -/
def InlineSaved (ctx : LowerCtx) (c : IRCursor) (r : VarRep) (v : MonoVal) : Prop :=
  ∀ c', InlineFuture ctx.target c c' → r.Matches c'.st v

/-- Continuation correspondence: the source frame stack `k`, the certificate frame records `ks`
    and the waiting caller cursors `cs` have the same shape, each frame resumes at a certificate
    node whose source code is the frame body, located right after the caller's pending `.call`
    statement, and whose saved variables (all but the call destination) match the frame's
    captured environment and whose saved join points are related to the node's `jpMap`. -/
inductive KontRel (ctx : LowerCtx) (x : Input) :
    IRCursor → KontMode → MonoKont → List CallFrameRel → List IRCursor → Prop
  | nil {ic} : KontRel ctx x ic (.direct none) [] [] []
  | cons {dst : MonoVar} {body : MonoCode} {e0 : MonoEnv} {k : MonoKont} {fr : CallFrameRel}
      {ks : List CallFrameRel} {c : IRCursor} {cs : List IRCursor} {l : String}
      {a : Array VReg} {rest : List Stmt} {n' : LowerNode} {ic : IRCursor} :
      c.stmts = .call fr.dst? l a :: rest → ctx.cert.nodes[fr.retNode]? = some n' →
      n'.srcCode = body → n'.irLoc.func? ctx.target = some c.func →
      n'.irLoc.blockId = c.bid →
      (∃ blk, findBlock? c.func.blocks.toList c.bid = some blk ∧
        rest = blk.stmts.toList.drop n'.irLoc.stmtIdx) →
      c.st.stackPtr = x.initStackSp + UInt64.ofNat (4096 * ks.length) →
      c.st.rodataBytes = ctx.target.rodata →
      (∀ p ∈ n'.varMap, p.1 ≠ dst → ∃ val, e0.vars p.1 = some val ∧ p.2.Matches c.st val) →
      JpEnvRel ctx n'.jpMap e0.jps c.st →
      -- Return compatibility is finite syntax, independent of simulation or execution.
      (∀ d, n'.callDepth? = some d → ks.length = d) →
      (∀ p ∈ n'.varMap, p.1 = dst → ∃ r, fr.dst? = some r ∧ p.2 = .reg r) →
      (∀ r, fr.dst? = some r →
        (∀ p ∈ n'.varMap, p.1 ≠ dst → avoids r p.2 = true) ∧ jpProtected ctx r n'.jpMap) →
      KontRel ctx x c n'.kont k ks cs →
      KontRel ctx x ic (.direct none) (.call dst body e0 :: k) (fr :: ks) (c :: cs)
  | inline {j : Nat} {dst : MonoVar} {body : MonoCode} {e0 : MonoEnv}
      {k : MonoKont} {ks : List CallFrameRel} {cs : List IRCursor} {t : LowerNode} {ic : IRCursor} :
      ctx.cert.nodes[j]? = some t → t.srcCode = body → t.jpMap = [] →
      (∀ d, t.callDepth? = some d → ks.length = d) →
      (∀ p ∈ t.varMap, p.1 ≠ dst →
        ∃ v, e0.vars p.1 = some v ∧ InlineSaved ctx ic p.2 v) →
      KontRel ctx x ic t.kont k ks cs →
      KontRel ctx x ic (.direct (some (j, dst))) (.call dst body e0 :: k) ks cs
  | lift {i : InlineSite} {ds : List MonoVar} {k : MonoKont}
      {ks : List CallFrameRel} {cs : List IRCursor} {ic : IRCursor} :
      KontRel ctx x ic (.direct i) k ks cs → KontRel ctx x ic (.loop i ds) k ks cs
  | tail {i : InlineSite} {ds : List MonoVar} {dst : MonoVar} {e0 : MonoEnv}
      {k : MonoKont} {ks : List CallFrameRel} {cs : List IRCursor} {ic : IRCursor} :
      dst ∈ ds → KontRel ctx x ic (.loop i ds) k ks cs →
      KontRel ctx x ic (.loop i ds) (.call dst (.ret dst) e0 :: k) ks cs

theorem KontRel.transport {ctx x a b m k ks cs}
    (h : KontRel ctx x a m k ks cs) (hr : InlineFuture ctx.target a b) :
    KontRel ctx x b m k ks cs := by
  induction h with
  | nil => exact .nil
  | cons h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 =>
    exact .cons h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  | inline ht hb hj hd hv _ ih =>
    refine .inline ht hb hj hd ?_ (ih hr)
    intro p hp hn
    obtain ⟨v, he, hm⟩ := hv p hp hn
    exact ⟨v, he, fun c hc => hm c (.trans hr hc)⟩
  | lift _ ih => exact .lift (ih hr)
  | tail hd _ ih => exact .tail hd (ih hr)

/-- Ordinary edges preserve continuation mode and may forget the hardware depth. -/
abbrev Flow (n s : LowerNode) : Prop :=
  s.kont = n.kont ∧ (s.callDepth? = none ∨ s.callDepth? = n.callDepth?)

theorem Flow.move {n s : LowerNode} {ctx : LowerCtx} {x : Input}
    {k : MonoKont} {ks : List CallFrameRel} {cs : List IRCursor} {a b : IRCursor}
    (h : Flow n s) (hk : KontRel ctx x a n.kont k ks cs)
    (hr : IRSegs ctx.target a b := by first | exact .refl _ | assumption) :
    KontRel ctx x b s.kont k ks cs := by
  rw [h.1]
  exact hk.transport (.of_segs hr)

theorem Flow.depth {n s : LowerNode} {ks : List CallFrameRel}
    (h : Flow n s) (hd : ∀ d, n.callDepth? = some d → ks.length = d) :
    ∀ d, s.callDepth? = some d → ks.length = d := by
  intro d hs
  rcases h.2 with he | he
  · simp [he] at hs
  · exact hd d (he ▸ hs)

theorem KontRel.start {ctx : LowerCtx} {x : Input} {m : KontMode} {i : InlineSite}
    {k : MonoKont} {ks : List CallFrameRel} {cs : List IRCursor} {ic : IRCursor}
    (he : m.site = i) (h : KontRel ctx x ic (.direct i) k ks cs) :
    KontRel ctx x ic m k ks cs := by
  subst i
  cases m with
  | direct => exact h
  | loop => exact .lift h

/-- Continuation protocol, including the current node and IR state. -/
abbrev KontSpec :=
  LowerCtx → LowerNode → Input → IRCursor →
    MonoKont → List CallFrameRel → List IRCursor → Prop

/-- The existing continuation protocol, including the node continuation mode. -/
abbrev PlainK : KontSpec :=
  fun ctx n x ic => KontRel ctx x ic n.kont

/-- An empty source continuation has no saved IR callers. -/
def EmptyOK (K : KontSpec) : Prop :=
  ∀ {ctx n x ic ks cs}, K ctx n x ic [] ks cs → ks = [] ∧ cs = []

/-- State correspondence at node `n`: the source runs exactly `n.srcCode` with continuation
    related to the call-frame stack `ks` / caller cursors `cs`, the IR cursor `ic` sits at
    `n.irLoc`, memory agrees outside the compiler-private region, host metadata and rodata image agree, the
    IR hardware call-frame pointer is exactly `initStackSp + 4096 * ks.length` (decoupled from the
    source-level `mc.sp`), every `varMap` entry matches, and the join points correspond. -/
def StateRelWith (K : KontSpec) (ctx : LowerCtx) (n : LowerNode) (ks : List CallFrameRel) (x : Input)
    (ms : MonoState) (ic : IRCursor) (cs : List IRCursor) : Prop :=
  ∃ code env k mc, ms = .running code env k mc ∧ code = n.srcCode ∧
    K ctx n x ic k ks cs ∧ (∀ d, n.callDepth? = some d → ks.length = d) ∧
    n.irLoc.func? ctx.target = some ic.func ∧ ic.bid = n.irLoc.blockId ∧
    (∃ blk, findBlock? ic.func.blocks.toList ic.bid = some blk ∧
      ic.stmts = blk.stmts.toList.drop n.irLoc.stmtIdx) ∧
    MemAgreeOutside x.privateRegion mc.mem ic.st.mem ∧ ic.env = mc.host ∧
    ic.st.stackPtr = x.initStackSp + UInt64.ofNat (4096 * ks.length) ∧
    ic.st.rodataBytes = ctx.target.rodata ∧
    (∀ p ∈ n.varMap, ∃ val, env.vars p.1 = some val ∧ p.2.Matches ic.st val) ∧
    JpEnvRel ctx n.jpMap env.jps ic.st

/-- Allocation state is separate from the fixed hardware frame pointer. Source allocation
updates its frontier and host cursor, while `stackAddr` leaves the host cursor unchanged. -/
structure AllocationCursor where
  sourceFrontier : UInt64
  sourceHostCursor : UInt64
  hostCursor : UInt64

/-- Every cursor component is tied to the operational state. All other host fields agree
exactly, so cursor normalization alone cannot justify a syscall simulation. -/
def AllocationCursor.Rel (c : AllocationCursor) (mc : MonoMach) (ic : IRCursor) : Prop :=
  c.sourceFrontier = mc.sp ∧ c.sourceHostCursor = mc.host.stackSp ∧
  c.hostCursor = ic.env.stackSp ∧ { mc.host with stackSp := c.hostCursor } = ic.env

/-- Definitionally `StateRelWith PlainK`, with the body expanded so existing `rw` proofs
    still see `n.kont` after destructing the state relation. -/
abbrev StateRel (ctx : LowerCtx) (n : LowerNode) (ks : List CallFrameRel) (x : Input)
    (ms : MonoState) (ic : IRCursor) (cs : List IRCursor) : Prop :=
  ∃ code env k mc, ms = .running code env k mc ∧ code = n.srcCode ∧
    KontRel ctx x ic n.kont k ks cs ∧ (∀ d, n.callDepth? = some d → ks.length = d) ∧
    n.irLoc.func? ctx.target = some ic.func ∧ ic.bid = n.irLoc.blockId ∧
    (∃ blk, findBlock? ic.func.blocks.toList ic.bid = some blk ∧
      ic.stmts = blk.stmts.toList.drop n.irLoc.stmtIdx) ∧
    MemAgreeOutside x.privateRegion mc.mem ic.st.mem ∧ ic.env = mc.host ∧
    ic.st.stackPtr = x.initStackSp + UInt64.ofNat (4096 * ks.length) ∧
    ic.st.rodataBytes = ctx.target.rodata ∧
    (∀ p ∈ n.varMap, ∃ val, env.vars p.1 = some val ∧ p.2.Matches ic.st val) ∧
    JpEnvRel ctx n.jpMap env.jps ic.st

theorem stateRel_plain : StateRel = StateRelWith PlainK := rfl

/-! ## 4. Balanced IR stack execution -/

/-- Bottom (outermost caller) cursor of the stack `c :: cs`. -/
def bottom : IRCursor → List IRCursor → IRCursor
  | c, [] => c
  | _, c1 :: cs => bottom c1 cs

/-- Initial cursor of the callee that `IRStep.call` starts from caller cursor `c`. -/
def calleeInit (c : IRCursor) (hf : Func) (blk0 : Block) (args : Array VReg) : IRCursor :=
  { func := hf, bid := 0, stmts := blk0.stmts.toList
    st := initFuncIRState hf (args.toList.map c.st.vregs) c.st.mem (c.st.stackPtr + 4096)
      c.st.rodataBase c.st.rodataBytes
    env := c.env }

/-- Caller cursor after the callee returned `rv`, `m`, `e`. -/
def callRet (c : IRCursor) (dst? : Option VReg) (rest : List Stmt) (rv : UInt64)
    (m : UInt64 → UInt8) (e : SvmMeta) : IRCursor :=
  { c with stmts := rest, st := hostResult c.st dst? rv m, env := e }

/-- Caller `c` is at a `.call` whose callee, started from its initial cursor, reached `ce`. -/
def CallsInto (p : Program) (c ce : IRCursor) (dst? : Option VReg) (rest : List Stmt) : Prop :=
  ∃ lbl args hf blk0, c.stmts = .call dst? lbl args :: rest ∧
    findHelper? p.helpers.toList lbl = some hf ∧ (args.size == hf.params.size) = true ∧
    findBlock? hf.blocks.toList 0 = some blk0 ∧ IRSegs p (calleeInit c hf blk0 args) ce

/-- Invariant of an IR stack: every callee cursor is reachable from its caller's call. -/
def StackGood (p : Program) : List IRCursor → Prop
  | [] => True
  | [_] => True
  | ce :: c :: cs => (∃ dst? rest, CallsInto p c ce dst? rest) ∧ StackGood p (c :: cs)

/-- One stack step: a local segment of the current cursor, entering a callee, or returning. -/
inductive StackStep (p : Program) : List IRCursor → List IRCursor → Prop
  | local {c c' : IRCursor} {cs : List IRCursor} :
      IRStep p c c' → StackStep p (c :: cs) (c' :: cs)
  | push {c : IRCursor} {cs : List IRCursor} {dst? : Option VReg} {lbl : String}
      {args : Array VReg} {rest : List Stmt} {hf : Func} {blk0 : Block} :
      c.stmts = .call dst? lbl args :: rest → findHelper? p.helpers.toList lbl = some hf →
      (args.size == hf.params.size) = true → findBlock? hf.blocks.toList 0 = some blk0 →
      StackStep p (c :: cs) (calleeInit c hf blk0 args :: c :: cs)
  | pop {ce c : IRCursor} {cs : List IRCursor} {dst? : Option VReg} {lbl : String}
      {args : Array VReg} {rest : List Stmt} {rv : UInt64} {m : UInt64 → UInt8} {e : SvmMeta} :
      c.stmts = .call dst? lbl args :: rest → ce.Ret rv m e →
      StackStep p (ce :: c :: cs) (callRet c dst? rest rv m e :: cs)

/-- Reflexive-transitive closure of `StackStep`. -/
inductive StackSegs (p : Program) : List IRCursor → List IRCursor → Prop
  | refl (s : List IRCursor) : StackSegs p s s
  | step {a b c : List IRCursor} : StackStep p a b → StackSegs p b c → StackSegs p a c

theorem StackSegs.trans {p : Program} {a b c : List IRCursor} (h1 : StackSegs p a b)
    (h2 : StackSegs p b c) : StackSegs p a c :=
  match h1 with
  | .refl _ => h2
  | .step s r => .step s (StackSegs.trans r h2)

/-- Local `IRSegs` of the current cursor lift to the stack. -/
theorem StackSegs.of_segs {p : Program} {c c' : IRCursor} (h : IRSegs p c c')
    (cs : List IRCursor) : StackSegs p (c :: cs) (c' :: cs) :=
  match h with
  | .refl _ => .refl _
  | .step s r => .step (.local s) (StackSegs.of_segs r cs)

theorem StackStep.right_cons {p : Program} {s s' : List IRCursor} (h : StackStep p s s') :
    ∃ c cs, s' = c :: cs := by
  cases h with
  | «local» _ => exact ⟨_, _, rfl⟩
  | push _ _ _ _ => exact ⟨_, _, rfl⟩
  | pop _ _ => exact ⟨_, _, rfl⟩

/-- A stack step preserves `StackGood` and induces an `IRSegs` between bottom cursors. -/
theorem StackStep.good_bottom {p : Program} {s s' : List IRCursor} (h : StackStep p s s')
    (hg : StackGood p s) :
    StackGood p s' ∧ ∀ c cs c' cs', s = c :: cs → s' = c' :: cs' →
      IRSegs p (bottom c cs) (bottom c' cs') := by
  cases h with
  | «local» hst =>
    rename_i c c' cs
    refine ⟨?_, ?_⟩
    · cases cs with
      | nil => exact True.intro
      | cons c1 cs1 =>
        obtain ⟨⟨dst?, rest, lbl, args, hf, blk0, h1, h2, h3, h4, h5⟩, hg2⟩ := hg
        exact ⟨⟨dst?, rest, lbl, args, hf, blk0, h1, h2, h3, h4, h5.trans (IRSegs.single hst)⟩,
          hg2⟩
    · intro c0 cs0 c1 cs1 e1 e2
      cases e1
      cases e2
      cases cs with
      | nil => exact IRSegs.single hst
      | cons _ _ => exact IRSegs.refl _
  | push hs hH hSz hB =>
    rename_i c cs dst? lbl args rest hf blk0
    refine ⟨⟨⟨dst?, rest, lbl, args, hf, blk0, hs, hH, hSz, hB, IRSegs.refl _⟩, hg⟩, ?_⟩
    intro c0 cs0 c1 cs1 e1 e2
    cases e1
    cases e2
    exact IRSegs.refl _
  | pop hs hRet =>
    rename_i ce c cs dst? lbl args rest rv m e
    obtain ⟨⟨dst2?, rest2, lbl2, args2, hf, blk0, h1, h2, h3, h4, h5⟩, hg2⟩ := hg
    rw [hs] at h1
    injection h1 with h1a h1b
    injection h1a with ha hb hc
    subst ha
    subst hb
    subst hc
    subst h1b
    have hCall : IRStep p c (callRet c dst? rest rv m e) :=
      IRStep.call (c := c) hs h2 h3 h4 h5 hRet
    refine ⟨?_, ?_⟩
    · cases cs with
      | nil => exact True.intro
      | cons c1 cs1 =>
        obtain ⟨⟨dst3?, rest3, lbl3, args3, hf3, blk3, k1, k2, k3, k4, k5⟩, hg3⟩ := hg2
        exact ⟨⟨dst3?, rest3, lbl3, args3, hf3, blk3, k1, k2, k3, k4,
          k5.trans (IRSegs.single hCall)⟩, hg3⟩
    · intro c0 cs0 c1 cs1 e1 e2
      cases e1
      cases e2
      cases cs with
      | nil => exact IRSegs.single hCall
      | cons _ _ => exact IRSegs.refl _

/-- Balanced stack runs preserve `StackGood` and lift to `IRSegs` between the bottom cursors. -/
theorem StackSegs.good_bottom {p : Program} {s t : List IRCursor} (h : StackSegs p s t)
    (hg : StackGood p s) :
    StackGood p t ∧ ∀ c cs c' cs', s = c :: cs → t = c' :: cs' →
      IRSegs p (bottom c cs) (bottom c' cs') := by
  induction h with
  | refl s =>
    refine ⟨hg, ?_⟩
    intro c cs c' cs' e1 e2
    rw [e1] at e2
    injection e2 with h1 h2
    subst h1
    subst h2
    exact IRSegs.refl _
  | @step a b c hst _ ih =>
    obtain ⟨hgb, hbot⟩ := hst.good_bottom hg
    obtain ⟨hgc, hbot2⟩ := ih hgb
    refine ⟨hgc, ?_⟩
    intro c0 cs0 c1 cs1 e1 e2
    obtain ⟨cb, csb, eb⟩ := hst.right_cons
    exact (hbot c0 cs0 cb csb e1 eb).trans (hbot2 cb csb c1 cs1 eb e2)

/-! ### Frame-depth and nested join-point regression lemmas -/

theorem bindParallelVals_stackPtr (st : IRState) (l : List (VReg × UInt64)) :
    (bindParallelVals st l).stackPtr = st.stackPtr := by
  induction l generalizing st with
  | nil => rfl
  | cons a l ih => exact (ih _).trans rfl

/-- Entering a callee advances the hardware call-frame pointer by exactly one frame. -/
theorem calleeInit_stackPtr (c : IRCursor) (hf : Func) (blk0 : Block) (args : Array VReg) :
    (calleeInit c hf blk0 args).st.stackPtr = c.st.stackPtr + 4096 := by
  simp [calleeInit, initFuncIRState]

/-- Pushing a call frame at frame depth `d` reaches frame depth `d + 1`. -/
theorem calleeInit_depth (c : IRCursor) (hf : Func) (blk0 : Block) (args : Array VReg)
    (x : Input) (d : Nat) (h : c.st.stackPtr = x.initStackSp + UInt64.ofNat (4096 * d)) :
    (calleeInit c hf blk0 args).st.stackPtr = x.initStackSp + UInt64.ofNat (4096 * (d + 1)) := by
  rw [calleeInit_stackPtr, h, Nat.mul_succ, UInt64.ofNat_add, UInt64.add_assoc]
  rfl

/-- Regression: from depth `0` (empty frame stack) the callee starts at `initStackSp + 4096`. -/
theorem calleeInit_depth_one (c : IRCursor) (hf : Func) (blk0 : Block) (args : Array VReg)
    (x : Input) (h : c.st.stackPtr = x.initStackSp + UInt64.ofNat (4096 * 0)) :
    (calleeInit c hf blk0 args).st.stackPtr = x.initStackSp + 4096 := by
  rw [calleeInit_depth c hf blk0 args x 0 h]
  rfl

/-- Pure lookup/`bindAll` facts used by the join-point preservation lemma. -/
theorem bindAll_jps (e : MonoEnv) (ps : List MonoVar) (xs : List MonoVal) (e' : MonoEnv)
    (h : bindAll e ps xs = some e') : e'.jps = e.jps := by
  induction ps generalizing e xs with
  | nil =>
    cases xs with
    | nil =>
      simp only [bindAll, Option.some.injEq] at h
      subst h
      rfl
    | cons _ _ => simp [bindAll] at h
  | cons p ps ih =>
    cases xs with
    | nil => simp [bindAll] at h
    | cons x xs =>
      exact (ih _ _ h).trans rfl

/-- Jumping to a related join point preserves `JpEnvRel` for the target node and the captured
    join-point environment (the nested correspondence closes across `jmpTarget`). -/
theorem JpEnvRel.jmp {ctx : LowerCtx} {jpMap : List (MonoVar × Nat)} {env : MonoEnv}
    {st : IRState} (hR : JpEnvRel ctx jpMap env.jps st) {q : MonoVar × Nat} (hq : q ∈ jpMap)
    {args : List MonoAtom} {e' : MonoEnv} {b : MonoCode} {n' : LowerNode}
    (hJ : jmpTarget env q.1 args = some (e', b)) (hn : ctx.cert.nodes[q.2]? = some n') :
    JpEnvRel ctx n'.jpMap e'.jps st := by
  cases hR with
  | mk h1 h2 =>
    unfold jmpTarget at hJ
    cases hf : env.findJp q.1 with
    | none => simp [hf] at hJ
    | some jp =>
      cases hev : evalAtoms env args with
      | none => simp [hf, hev] at hJ
      | some xs =>
        simp only [hf, hev, Option.map_eq_some_iff] at hJ
        obtain ⟨e1, hb, hpair⟩ := hJ
        have he' : e' = e1 := (Prod.mk.inj hpair).1.symm
        subst he'
        have hjps := bindAll_jps _ _ _ _ hb
        have hf' : findJpIn env.jps q.1 = some jp := hf
        rw [hjps]
        exact h2 q hq jp n' hf' hn

/-! ## 5. Per-node obligation -/

/-- Per-node simulation obligation (what each lowering-rule checker must establish). A halting
    step is only possible with an empty source continuation, which `StateRel` ties to an empty
    frame / caller stack (`StateRel.halt_nil`), a running step is matched by balanced IR stack
    steps (`push`/`pop` for `letCall`/`retFrame`) to a successor node with its own frame stack. -/
def StepSimWith (K : KontSpec) (ctx : LowerCtx) (n : LowerNode) : Prop :=
  ∀ (ks : List CallFrameRel) (x : Input) (ms : MonoState) (ic : IRCursor) (cs : List IRCursor),
    StateRelWith K ctx n ks x ms ic cs →
    (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
      ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧
        ObsEq x y z) ∧
    (∀ code env k mc, MonoStep ctx.source ctx.rodata ms (.running code env k mc) →
      ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
        StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
        StateRelWith K ctx n' ks' x (.running code env k mc) ic' cs')

/-- Per-step simulation with the existing continuation protocol. -/
abbrev StepSim := StepSimWith PlainK

/-- Definitionally `StepSim`, retaining the legacy head for `.toFor` field notation. -/
def NodeSimulation (ctx : LowerCtx) (n : LowerNode) : Prop :=
  ∀ (ks : List CallFrameRel) (x : Input) (ms : MonoState) (ic : IRCursor) (cs : List IRCursor),
    StateRel ctx n ks x ms ic cs →
    (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
      ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧
        ObsEq x y z) ∧
    (∀ code env k mc, MonoStep ctx.source ctx.rodata ms (.running code env k mc) →
      ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
        StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
        StateRel ctx n' ks' x (.running code env k mc) ic' cs')

theorem nodeSimulation_plain : NodeSimulation = StepSim := rfl

/-- Per-node simulation under an explicit source-state invariant. -/
def NodeSimulationWith (K : KontSpec) (P : Input → MonoState → Prop) (ctx : LowerCtx) (n : LowerNode) : Prop :=
  ∀ (ks : List CallFrameRel) (x : Input) (ms : MonoState) (ic : IRCursor) (cs : List IRCursor),
    StateRelWith K ctx n ks x ms ic cs → P x ms →
    (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
      ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧
        ObsEq x y z) ∧
    (∀ code env k mc, MonoStep ctx.source ctx.rodata ms (.running code env k mc) →
      ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
        StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
        StateRelWith K ctx n' ks' x (.running code env k mc) ic' cs')

/-- Backwards-compatible invariant-aware scalar simulation. -/
abbrev NodeSimulationFor := NodeSimulationWith PlainK

theorem NodeSimulation.toFor {ctx : LowerCtx} {n : LowerNode}
    (h : NodeSimulation ctx n) (P : Input → MonoState → Prop) : NodeSimulationFor P ctx n :=
  fun ks x ms ic cs hr _ => h ks x ms ic cs hr

/-- A rule checker is sound when every node it accepts is simulated. -/
def RuleSoundWith (K : KontSpec) (check : LowerCtx → LowerNode → Bool) : Prop :=
  ∀ ctx n, check ctx n = true → StepSimWith K ctx n

/-- Backwards-compatible rule soundness. -/
abbrev RuleSound (check : LowerCtx → LowerNode → Bool) : Prop :=
  ∀ ctx n, check ctx n = true → NodeSimulation ctx n

theorem ruleSound_plain : RuleSound = RuleSoundWith PlainK := rfl

theorem KontRel.nil_left {ctx : LowerCtx} {x : Input}
    {ks : List CallFrameRel} {cs : List IRCursor} {m : KontMode} {ic : IRCursor}
    (h : KontRel ctx x ic m [] ks cs) : ks = [] ∧ cs = [] := by
  cases h with
  | nil => exact ⟨rfl, rfl⟩
  | lift h =>
    cases h
    exact ⟨rfl, rfl⟩

theorem plain_empty : EmptyOK PlainK :=
  fun h => KontRel.nil_left h

/-- Empty-stack consequence for any continuation protocol satisfying `EmptyOK`. -/
theorem halt_nil_with {K : KontSpec} (h0 : EmptyOK K)
    {ctx : LowerCtx} {n : LowerNode} {ks : List CallFrameRel} {x : Input}
    {ms : MonoState} {ic : IRCursor} {cs : List IRCursor} {y : Output}
    (hRel : StateRelWith K ctx n ks x ms ic cs)
    (hStep : MonoStep ctx.source ctx.rodata ms (.halted y)) : ks = [] ∧ cs = [] := by
  rcases hRel with ⟨code, env, k, mc, hms, _, hK, _⟩
  subst hms
  cases hStep
  exact h0 hK

/-- A related state that halts has an empty continuation, hence an empty frame and caller stack. -/
theorem StateRel.halt_nil {ctx : LowerCtx} {n : LowerNode} {ks : List CallFrameRel} {x : Input}
    {ms : MonoState} {ic : IRCursor} {cs : List IRCursor} {y : Output}
    (hRel : StateRel ctx n ks x ms ic cs) (hStep : MonoStep ctx.source ctx.rodata ms (.halted y)) :
    ks = [] ∧ cs = [] := by
  rcases hRel with ⟨code, env, k, mc, hms, _, hK, _⟩
  subst hms
  cases hStep
  exact KontRel.nil_left hK

/-! ## 6. Link checker -/

/-- Only full, aligned words inside the allocated hardware frame can be initialized. -/
def zeroSlot (f : Func) (off : Int16) : Prop :=
  off.toInt % 8 = 0 ∧ -(Int.ofNat f.stackAllocBytes) ≤ off.toInt ∧
    -4096 ≤ off.toInt ∧ off.toInt + 8 ≤ 0

instance (f : Func) (off : Int16) : Decidable (zeroSlot f off) := by
  unfold zeroSlot
  infer_instance

/-- Parse the maximal initial zero-store prefix. Malformed immediate stores fail closed. -/
def zeroPrefix? (f : Func) : List Stmt → Option (List Int16)
  | .storeStackImm width off value :: rest => do
    if width ≠ .b8 ∨ value ≠ 0 ∨ ¬ zeroSlot f off then none else do
      let tail ← zeroPrefix? f rest
      pure (off :: tail)
  | _ => some []

/-- The exact instruction sequence certified by the prefix parser. -/
def zeroPrefix (offsets : List Int16) : List Stmt :=
  offsets.map (fun off => .storeStackImm .b8 off 0)

/-- Parsing certifies both the instruction sequence and every signed frame bound. -/
theorem zeroPrefix_shape {f : Func} {stmts : List Stmt} {offsets : List Int16}
    (h : zeroPrefix? f stmts = some offsets) :
    stmts = zeroPrefix offsets ++ stmts.drop offsets.length ∧ ∀ off ∈ offsets, zeroSlot f off := by
  induction stmts generalizing offsets with
  | nil =>
    cases h
    exact ⟨rfl, by simp⟩
  | cons stmt rest ih =>
    cases stmt
    all_goals try
      solve
      | simp only [zeroPrefix?, Option.some.injEq] at h
        subst offsets
        exact ⟨rfl, by simp⟩
    case storeStackImm width off value =>
      simp only [zeroPrefix?] at h
      split at h
      next => contradiction
      next hg =>
        simp only [not_or, ne_eq, Decidable.not_not] at hg
        obtain ⟨rfl, rfl, hslot⟩ := hg
        cases ht : zeroPrefix? f rest with
        | none => simp [ht] at h
        | some tail =>
          simp only [ht, Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at h
          subst offsets
          obtain ⟨hs, hp⟩ := ih ht
          constructor
          · simpa [zeroPrefix] using congrArg (List.cons (.storeStackImm .b8 off 0)) hs
          · intro a ha
            rcases List.mem_cons.mp ha with rfl | ha
            · exact hslot
            · exact hp a ha

/-- Executable check of one helper binding: the declaration exists, the label resolves through
    `findHelper?`, and the entry node sits at block `0`, statement `0` of that helper. -/
def checkHelper (ctx : LowerCtx) (b : HelperBinding) : Bool :=
  (findDecl ctx.source b.declName).isSome &&
  match findHelper? ctx.target.helpers.toList b.helperLabel with
  | none => false
  | some f =>
    match ctx.cert.nodes[b.entryNode]? with
    | none => false
    | some n => decide (n.irLoc = ⟨some b.helperLabel, 0, 0⟩) &&
        (findBlock? f.blocks.toList 0).isSome

theorem checkHelper_sound (ctx : LowerCtx) (b : HelperBinding) (h : checkHelper ctx b = true) :
    (∃ d, findDecl ctx.source b.declName = some d) ∧
    (∃ f, findHelper? ctx.target.helpers.toList b.helperLabel = some f ∧
      (∃ blk, findBlock? f.blocks.toList 0 = some blk) ∧
      ∃ n, ctx.cert.nodes[b.entryNode]? = some n ∧ n.irLoc = ⟨some b.helperLabel, 0, 0⟩) := by
  unfold checkHelper at h
  simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨hd, hr⟩ := h
  refine ⟨hd, ?_⟩
  cases hf : findHelper? ctx.target.helpers.toList b.helperLabel with
  | none => simp [hf] at hr
  | some f =>
    simp only [hf] at hr
    cases hn : ctx.cert.nodes[b.entryNode]? with
    | none => simp [hn] at hr
    | some n =>
      simp only [hn, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at hr
      exact ⟨f, rfl, hr.2, n, rfl, hr.1⟩

/-- Structural validity of a certificate against its source and target programs. -/
structure NodeLinksValid (ctx : LowerCtx) : Prop where
  entry_lt : ctx.cert.entry < ctx.cert.nodes.size
  succs_lt : ∀ n ∈ ctx.cert.nodes.toList, ∀ k ∈ n.succs, k < ctx.cert.nodes.size
  jps_lt : ∀ n ∈ ctx.cert.nodes.toList, ∀ q ∈ n.jpMap, q.2 < ctx.cert.nodes.size
  locs : ∀ n ∈ ctx.cert.nodes.toList, n.irLoc.Resolves ctx.target
  helpers : ∀ b ∈ ctx.cert.helpers.toList,
    (∃ d, findDecl ctx.source b.declName = some d) ∧
    (∃ f, findHelper? ctx.target.helpers.toList b.helperLabel = some f ∧
      (∃ blk, findBlock? f.blocks.toList 0 = some blk) ∧
      ∃ n, ctx.cert.nodes[b.entryNode]? = some n ∧ n.irLoc = ⟨some b.helperLabel, 0, 0⟩)
  rodata : RodataBound ctx.rodata ctx.target

/-- Executable link checker. -/
def checkNodeLinks (ctx : LowerCtx) : Bool :=
  decide (ctx.cert.entry < ctx.cert.nodes.size) &&
  ctx.cert.nodes.toList.all (fun n =>
    n.succs.all (fun k => decide (k < ctx.cert.nodes.size)) &&
    n.jpMap.all (fun q => decide (q.2 < ctx.cert.nodes.size)) && checkIRLoc ctx.target n.irLoc) &&
  ctx.cert.helpers.toList.all (checkHelper ctx) &&
  decide (RodataBound ctx.rodata ctx.target)

theorem checkNodeLinks_sound (ctx : LowerCtx) (h : checkNodeLinks ctx = true) :
    NodeLinksValid ctx := by
  simp only [checkNodeLinks, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨hEntry, hNodes⟩, hHelpers⟩, hRo⟩
  refine ⟨hEntry, ?_, ?_, ?_, ?_, hRo⟩
  · intro n hn k hk
    exact (hNodes n hn).1.1 k hk
  · intro n hn q hq
    exact (hNodes n hn).1.2 q hq
  · intro n hn
    exact checkIRLoc_sound _ _ (hNodes n hn).2
  · intro b hb
    exact checkHelper_sound ctx b (hHelpers b hb)

/-! ## 7. Graph composition -/

/-- Generalized induction: a halting source run from a related state is matched by an IR run from
    the bottom cursor of the (balanced, well-formed) IR stack. -/
theorem simulation_star (ctx : LowerCtx)
    (hSim : ∀ n ∈ ctx.cert.nodes.toList, NodeSimulation ctx n) :
    ∀ {ms t : MonoState}, MonoStepStar ctx.source ctx.rodata ms t →
      ∀ (y : Output), t = .halted y → ∀ (n : LowerNode) (ks : List CallFrameRel) (x : Input)
        (ic : IRCursor) (cs : List IRCursor),
        n ∈ ctx.cert.nodes.toList → StateRel ctx n ks x ms ic cs →
        StackGood ctx.target (ic :: cs) →
        ∃ ic' z, IRSegs ctx.target (bottom ic cs) ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧
          ObsEq x y z := by
  intro ms t hStar
  induction hStar with
  | refl s =>
    intro y hs n ks x ic cs _ hRel _
    rcases hRel with ⟨code, env, k, mc, hms, _⟩
    rw [hms] at hs
    cases hs
  | @step a b c hStep hRest ih =>
    intro y hc n ks x ic cs hn hRel hGood
    have hN := hSim n hn ks x a ic cs hRel
    cases b with
    | halted o =>
      have hEq : o = y := by
        cases hRest with
        | refl => injection hc
        | step h _ => cases h
      subst hEq
      obtain ⟨_, hcs⟩ := hRel.halt_nil hStep
      subst hcs
      exact hN.1 o hStep
    | trapped =>
      cases hRest with
      | refl => cases hc
      | step h _ => cases h
    | running code env k mc =>
      rcases hN.2 code env k mc hStep with ⟨j, _, n', ks', ic', cs', hn', hSegs, hRel'⟩
      have hMem : n' ∈ ctx.cert.nodes.toList := by
        rw [Array.mem_toList_iff]
        exact Array.mem_of_getElem? hn'
      obtain ⟨hGood', hBot⟩ := hSegs.good_bottom hGood
      rcases ih y hc n' ks' x ic' cs' hMem hRel' hGood' with ⟨ic'', z, hS2, hRet, hObs⟩
      exact ⟨ic'', z, (hBot ic cs ic' cs' rfl rfl).trans hS2, hRet, hObs⟩

/-- Induction along the source run, threading its reachable-state invariant. -/
theorem simulation_star_with {K : KontSpec} (h0 : EmptyOK K) (P : Input → MonoState → Prop) (ctx : LowerCtx)
    (hSim : ∀ n ∈ ctx.cert.nodes.toList, NodeSimulationWith K P ctx n) :
    ∀ {ms t : MonoState}, MonoStepStar ctx.source ctx.rodata ms t →
      ∀ (y : Output), t = .halted y → ∀ (n : LowerNode) (ks : List CallFrameRel) (x : Input)
        (ic : IRCursor) (cs : List IRCursor),
        n ∈ ctx.cert.nodes.toList → StateRelWith K ctx n ks x ms ic cs →
        StackGood ctx.target (ic :: cs) →
        (∀ s, MonoStepStar ctx.source ctx.rodata ms s → P x s) →
        ∃ ic' z, IRSegs ctx.target (bottom ic cs) ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧
          ObsEq x y z := by
  intro ms t hStar
  induction hStar with
  | refl s =>
    intro y hs n ks x ic cs _ hRel _ _
    rcases hRel with ⟨code, env, k, mc, hms, _⟩
    rw [hms] at hs
    cases hs
  | @step a b c hStep hRest ih =>
    intro y hc n ks x ic cs hn hRel hGood hInv
    have hN := hSim n hn ks x a ic cs hRel (hInv a (.refl _))
    cases b with
    | halted o =>
      have hEq : o = y := by
        cases hRest with
        | refl => injection hc
        | step h _ => cases h
      subst hEq
      obtain ⟨_, hcs⟩ := halt_nil_with h0 hRel hStep
      subst hcs
      exact hN.1 o hStep
    | trapped =>
      cases hRest with
      | refl => cases hc
      | step h _ => cases h
    | running code env k mc =>
      rcases hN.2 code env k mc hStep with ⟨j, _, n', ks', ic', cs', hn', hSegs, hRel'⟩
      have hMem : n' ∈ ctx.cert.nodes.toList := by
        rw [Array.mem_toList_iff]
        exact Array.mem_of_getElem? hn'
      obtain ⟨hGood', hBot⟩ := hSegs.good_bottom hGood
      rcases ih y hc n' ks' x ic' cs' hMem hRel' hGood'
          (fun s hs => hInv s (.step hStep hs)) with ⟨ic'', z, hS2, hRet, hObs⟩
      exact ⟨ic'', z, (hBot ic cs ic' cs' rfl rfl).trans hS2, hRet, hObs⟩

theorem simulation_star_for (P : Input → MonoState → Prop) (ctx : LowerCtx)
    (hSim : ∀ n ∈ ctx.cert.nodes.toList, NodeSimulationFor P ctx n) :
    ∀ {ms t : MonoState}, MonoStepStar ctx.source ctx.rodata ms t →
      ∀ (y : Output), t = .halted y → ∀ (n : LowerNode) (ks : List CallFrameRel) (x : Input)
        (ic : IRCursor) (cs : List IRCursor),
        n ∈ ctx.cert.nodes.toList → StateRel ctx n ks x ms ic cs →
        StackGood ctx.target (ic :: cs) →
        (∀ s, MonoStepStar ctx.source ctx.rodata ms s → P x s) →
        ∃ ic' z, IRSegs ctx.target (bottom ic cs) ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧
          ObsEq x y z := by
  exact simulation_star_with plain_empty P ctx hSim

/-- Entry correspondence: whenever the source starts running, the entry node relates the initial
    source state (empty continuation, empty frame stack) to the initial IR cursor (empty caller
    stack). -/
def EntryRelWith (K : KontSpec) (ctx : LowerCtx) : Prop :=
  ∀ x code env k mc, MonoState.init ctx.source x = .running code env k mc →
    ∃ blk, findBlock? ctx.target.entry.blocks.toList 0 = some blk ∧
      ∃ n, ctx.cert.nodes[ctx.cert.entry]? = some n ∧
        StateRelWith K ctx n [] x (.running code env k mc) (initCursor ctx.target x blk) []

/-- Backwards-compatible scalar entry correspondence. -/
abbrev EntryRel := EntryRelWith PlainK

/-- Key theorem: a valid certificate whose entry relates the initial states and whose every node
    is simulated proves `LowerRefines`. -/
theorem simulation_compose (ctx : LowerCtx) (hLinks : checkNodeLinks ctx = true)
    (hEntry : EntryRel ctx)
    (hSim : ∀ n ∈ ctx.cert.nodes.toList, NodeSimulation ctx n) :
    LowerRefines ctx.source ctx.rodata ctx.target := by
  have _hValid := checkNodeLinks_sound ctx hLinks
  intro x y hHalts
  unfold MonoHalts at hHalts
  have hNotHalted : ∀ o, MonoState.init ctx.source x ≠ .halted o := by
    intro o hEq
    unfold MonoState.init at hEq
    split at hEq
    · split at hEq
      · cases hEq
      · cases hEq
    · cases hEq
  generalize hInit : MonoState.init ctx.source x = s0 at hHalts
  cases s0 with
  | halted o => exact absurd hInit (hNotHalted o)
  | trapped =>
    cases hHalts with
    | step h _ => cases h
  | running code env k mc =>
    rcases hEntry x code env k mc hInit with ⟨blk, hBlk, n, hn, hRel⟩
    have hMem : n ∈ ctx.cert.nodes.toList := by
      rw [Array.mem_toList_iff]
      exact Array.mem_of_getElem? hn
    rcases simulation_star ctx hSim hHalts y rfl n [] x _ [] hMem hRel True.intro with
      ⟨ic', z, hS, hRet, hObs⟩
    exact ⟨z, (irRun_iff_evalIRProg ctx.target x z).mp ⟨blk, hBlk, ic', hS, hRet⟩, hObs⟩

/-- Composition with an invariant at every reachable source state. -/
theorem simulation_compose_with
    {K : KontSpec} (h0 : EmptyOK K) (P : Input → MonoState → Prop) (ctx : LowerCtx)
    (hEntry : EntryRelWith K ctx)
    (hSim : ∀ n ∈ ctx.cert.nodes.toList, NodeSimulationWith K P ctx n) :
    ∀ x y, MonoHalts ctx.source ctx.rodata x y →
      (∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s → P x s) →
      ∃ z, IRHalts ctx.target x z ∧ ObsEq x y z := by
  intro x y hHalts hInv
  unfold MonoHalts at hHalts
  have hNotHalted : ∀ o, MonoState.init ctx.source x ≠ .halted o := by
    intro o hEq
    unfold MonoState.init at hEq
    split at hEq
    · split at hEq
      · cases hEq
      · cases hEq
    · cases hEq
  generalize hInit : MonoState.init ctx.source x = s0 at hHalts hInv
  cases s0 with
  | halted o => exact absurd hInit (hNotHalted o)
  | trapped =>
    cases hHalts with
    | step h _ => cases h
  | running code env k mc =>
    rcases hEntry x code env k mc hInit with ⟨blk, hBlk, n, hn, hRel⟩
    have hMem : n ∈ ctx.cert.nodes.toList := by
      rw [Array.mem_toList_iff]
      exact Array.mem_of_getElem? hn
    rcases simulation_star_with h0 P ctx hSim hHalts y rfl n [] x _ [] hMem hRel True.intro hInv with
      ⟨ic', z, hS, hRet, hObs⟩
    exact ⟨z, (irRun_iff_evalIRProg ctx.target x z).mp ⟨blk, hBlk, ic', hS, hRet⟩, hObs⟩

theorem simulation_compose_for (P : Input → MonoState → Prop) (ctx : LowerCtx) (hLinks : checkNodeLinks ctx = true)
    (hEntry : EntryRel ctx)
    (hSim : ∀ n ∈ ctx.cert.nodes.toList, NodeSimulationFor P ctx n) :
    ∀ x y, MonoHalts ctx.source ctx.rodata x y →
      (∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s → P x s) →
      ∃ z, IRHalts ctx.target x z ∧ ObsEq x y z := by
  have _hValid := checkNodeLinks_sound ctx hLinks
  exact simulation_compose_with plain_empty P ctx hEntry hSim

/-! ## 8. End-to-end non-vacuity witness -/

/-! ## 8. End-to-end non-vacuity witness -/

/-- Target block `0`: compute `v1 := 42`, then return `v1`. -/
def witnessBlk : Block :=
  { id := 0, stmts := #[.constImm 1 42], term := .ret 1 }

/-- Target: a single entry function holding `witnessBlk`. -/
def witnessTarget : Program :=
  { entry := { name := "cert_witness", params := #[0], blocks := #[witnessBlk] }
    rodata := ByteArray.empty }

/-- Source: `entry(p) := let x := 42, return x`. -/
def witnessSource : MonoProgram :=
  { entry := `entry
    decls := [{ name := `entry, params := [0]
                body := .letBind 1 (.atom (.lit (.uint64 42))) (.ret 1) }] }

/-- Node `0`: the `let` (IR statement `0`). -/
def witnessNode0 : LowerNode :=
  { id := 0, srcCode := .letBind 1 (.atom (.lit (.uint64 42))) (.ret 1)
    irLoc := ⟨none, 0, 0⟩, varMap := [], jpMap := [], callDepth? := some 0
    rule := .val, succs := [1] }

/-- Node `1`: the `ret` (IR terminator, `v1` holds the value). -/
def witnessNode1 : LowerNode :=
  { id := 1, srcCode := .ret 1, irLoc := ⟨none, 0, 1⟩, varMap := [(1, .reg 1)]
    jpMap := [], callDepth? := some 0, rule := .ret, succs := [] }

/-- Cursor after executing the IR statement `v1 := 42`. -/
def witnessAfter (ic : IRCursor) : IRCursor :=
  { ic with stmts := [], st := ic.st.setVReg 1 42 }

/-- Two-node certificate. -/
def witnessCert : LowerCert :=
  { nodes := #[witnessNode0, witnessNode1], entry := 0, helpers := #[] }

def witnessCtx : LowerCtx :=
  { source := witnessSource, rodata := [], target := witnessTarget, cert := witnessCert }

/-- Witness 1: a valid two-node certificate passes the link checker. -/
theorem witness_links_ok : checkNodeLinks witnessCtx = true := by decide

/-- Witness 2: a dangling successor index is rejected. -/
theorem witness_dangling_succ_rejected :
    checkNodeLinks { witnessCtx with cert := { witnessCert with nodes := #[
      { id := 0, srcCode := .ret 0, irLoc := ⟨none, 0, 0⟩, varMap := [], jpMap := []
        callDepth? := none, rule := .val, succs := [99] }] } } = false := by decide

/-- Witness 3: a statement index beyond the block is rejected. -/
theorem witness_bad_stmt_idx_rejected :
    checkNodeLinks { witnessCtx with cert := { witnessCert with nodes := #[
      { id := 0, srcCode := .ret 0, irLoc := ⟨none, 0, 5⟩, varMap := [], jpMap := []
        callDepth? := none, rule := .val, succs := [] }] } } = false := by decide

/-- Witness 3b: a nonexistent block is rejected. -/
theorem witness_bad_block_rejected :
    checkNodeLinks { witnessCtx with cert := { witnessCert with nodes := #[
      { id := 0, srcCode := .ret 0, irLoc := ⟨none, 7, 0⟩, varMap := [], jpMap := []
        callDepth? := none, rule := .val, succs := [] }] } } = false := by decide

/-- Witness 4: a helper bound by `Func.name` instead of an existing `labelPrefix` is rejected. -/
theorem witness_bad_helper_rejected :
    checkNodeLinks { witnessCtx with cert := { witnessCert with
      helpers := #[⟨`entry, "no_such_fn_", 0⟩] } } = false := by decide

/-- Witness 5: a dangling join-point node index is rejected. -/
theorem witness_bad_jp_rejected :
    checkNodeLinks { witnessCtx with cert := { witnessCert with nodes := #[
      { id := 0, srcCode := .ret 0, irLoc := ⟨none, 0, 0⟩, varMap := [], jpMap := [(3, 42)]
        callDepth? := none, rule := .val, succs := [] }] } } = false := by decide

/-- Witness 6: a source rodata table absent from the target pool is rejected. -/
theorem witness_unbound_rodata_rejected :
    checkNodeLinks { witnessCtx with rodata := [(0, ByteArray.mk #[1, 2])] } = false := by
  decide

/-- Witness 7: the entry correspondence holds (empty continuation, empty frame stack). -/
theorem witness_entry : EntryRel witnessCtx := by
  intro x code env k mc hInit
  have hI : MonoState.init witnessCtx.source x =
      .running (.letBind 1 (.atom (.lit (.uint64 42))) (.ret 1))
        (MonoEnv.empty.bind 0 (.scalar x.ptr)) []
        ⟨x.initMem, x.hostState, x.initStackSp⟩ := rfl
  rw [hI] at hInit
  cases hInit
  refine ⟨witnessBlk, rfl, witnessNode0, rfl, ?_⟩
  refine ⟨_, _, _, _, rfl, rfl, KontRel.nil, ?_, rfl, rfl, ⟨witnessBlk, rfl, rfl⟩, ?_, rfl, ?_, rfl,
    ?_, ?_⟩
  · intro d hd
    cases hd
    rfl
  · intro a _
    rfl
  · exact (by simp : x.initStackSp = x.initStackSp + UInt64.ofNat (4096 * ([] : List CallFrameRel).length))
  · intro p hp
    cases hp
  · exact JpEnvRel.nil _ _ _

/-- Witness 8: node `0` (`let x := 42`) is simulated by the IR statement `v1 := 42`. -/
theorem witness_node0 : NodeSimulation witnessCtx witnessNode0 := by
  intro ks x ms ic cs hRel
  obtain ⟨code, env, k, mc, hms, hcode, hK, hD, hF, hB, ⟨blk, hBlk, hSt⟩, hMem, hEnv, hSp,
    hRo, hVars, hJp⟩ := hRel
  subst hms
  subst hcode
  refine ⟨?_, ?_⟩
  · intro y hy
    cases hy
  · intro code' env' k' mc' hStep
    cases hStep with
    | letVal hE =>
      have hE' : evalRhs witnessCtx.source witnessCtx.rodata env mc
          (.atom (.lit (.uint64 42))) = .val (.scalar 42) mc := rfl
      rw [hE'] at hE
      cases hE
      have hf : ic.func = witnessTarget.entry := (Option.some.inj hF).symm
      have hb : ic.bid = 0 := hB
      have hBlk' := hBlk
      rw [hf, hb] at hBlk'
      have hBlk0 : findBlock? witnessTarget.entry.blocks.toList 0 = some witnessBlk := rfl
      rw [hBlk0] at hBlk'
      have hbk : witnessBlk = blk := Option.some.inj hBlk'
      subst hbk
      have hs : ic.stmts = [.constImm 1 42] := hSt
      refine ⟨1, (by simp [witnessNode0]), witnessNode1, ks, witnessAfter ic, cs, rfl, ?_, ?_⟩
      · refine .step (.local (IRStep.plain (s := .constImm 1 42) (rest := []) hs rfl rfl))
          (.refl _)
      · refine ⟨_, _, _, _, rfl, rfl, ?_, hD, hF, hB, ⟨witnessBlk, hBlk, rfl⟩, hMem, hEnv, hSp,
          hRo, ?_, ?_⟩
        · exact hK.transport (.step (IRStep.plain hs rfl rfl) (.refl _))
        · intro p hp
          have hp1 : p = (1, .reg 1) := List.mem_singleton.mp hp
          subst hp1
          exact ⟨.scalar 42, by simp [MonoEnv.bind], by simp [VarRep.Matches, witnessAfter]⟩
        · exact JpEnvRel.nil _ _ _
    | letCall hE =>
      have hE' : evalRhs witnessCtx.source witnessCtx.rodata env mc
          (.atom (.lit (.uint64 42))) = .val (.scalar 42) mc := rfl
      rw [hE'] at hE
      cases hE

/-- Witness 9: node `1` (`return x`) is simulated by the IR terminator `ret v1`. -/
theorem witness_node1 : NodeSimulation witnessCtx witnessNode1 := by
  intro ks x ms ic cs hRel
  obtain ⟨code, env, k, mc, hms, hcode, hK, hD, hF, hB, ⟨blk, hBlk, hSt⟩, hMem, hEnv, hSp,
    hRo, hVars, hJp⟩ := hRel
  subst hms
  subst hcode
  have hf : ic.func = witnessTarget.entry := (Option.some.inj hF).symm
  have hb : ic.bid = 0 := hB
  have hBlk' := hBlk
  rw [hf, hb] at hBlk'
  have hBlk0 : findBlock? witnessTarget.entry.blocks.toList 0 = some witnessBlk := rfl
  rw [hBlk0] at hBlk'
  have hbk : witnessBlk = blk := Option.some.inj hBlk'
  subst hbk
  have hs : ic.stmts = [] := hSt
  refine ⟨?_, ?_⟩
  · intro y hy
    cases hy with
    | retTop hr =>
      obtain ⟨val, hv, hm⟩ := hVars (1, .reg 1) (List.mem_singleton.mpr rfl)
      rw [hv] at hr
      cases val with
      | scalar v =>
        have hv1 : ic.st.vregs 1 = v := hm
        have hvr : v = _ := Option.some.inj hr
        refine ⟨ic, ⟨_, ic.st.mem, ic.env⟩, .refl _, ⟨hs, witnessBlk, hBlk, ?_, rfl, rfl⟩,
          rfl, hEnv.symm, hMem⟩
        show IRTermResult.ret (ic.st.vregs 1) = IRTermResult.ret _
        rw [hv1, hvr]
      | nat _ => exact absurd hm (by simp [VarRep.Matches])
      | ctor _ _ => exact absurd hm (by simp [VarRep.Matches])
      | erased => exact absurd hm (by simp [VarRep.Matches])
  · intro code' env' k' mc' hStep
    cases hStep with
    | retFrame hx =>
      have hks : ks = [] := List.length_eq_zero_iff.mp (hD 0 rfl)
      subst hks
      cases hK

/-- Every node of the witness certificate is simulated. -/
theorem witness_sim : ∀ n ∈ witnessCtx.cert.nodes.toList, NodeSimulation witnessCtx n := by
  intro n hn
  have h : n = witnessNode0 ∨ n = witnessNode1 := by
    simpa [witnessCtx, witnessCert] using hn
  rcases h with rfl | rfl
  · exact witness_node0
  · exact witness_node1

/-- END-TO-END non-vacuity: `simulation_compose` applied to the concrete witness certificate
    (valid links, entry correspondence, every node simulated) yields `LowerRefines`. -/
theorem witness_simulation_compose :
    LowerRefines witnessSource [] witnessTarget :=
  simulation_compose witnessCtx witness_links_ok witness_entry witness_sim

/-- The witness source halts with exit code `42`. -/
theorem witness_halts (x : Input) :
    MonoHalts witnessSource [] x ⟨42, x.initMem, x.hostState⟩ :=
  .step (.letVal rfl) (.step (.retTop rfl) (.refl _))

/-- Consequence: the lowered witness provably returns `42` (the refinement is not vacuous). -/
theorem witness_target_returns (x : Input) :
    ∃ z, IRHalts witnessTarget x z ∧ z.retCode = 42 := by
  obtain ⟨z, hz, hObs⟩ := witness_simulation_compose x _ (witness_halts x)
  exact ⟨z, hz, hObs.1.symm⟩

/-! ## 9. Nested join-point regression witness (`inner` jumps to `outer`) -/

/-- Outer join point `1`: body `return v1`, nothing captured. -/
def nestedOuter : MonoJp := ⟨[], .ret 1, fun _ => none, []⟩

/-- Inner join point `2`: body `jmp 1`, capturing the outer join point. -/
def nestedInner : MonoJp := ⟨[], .jmp 1 [], fun _ => none, [(1, nestedOuter)]⟩

/-- Environment with `inner` (innermost) and `outer` both active. -/
def nestedEnv : MonoEnv := ⟨fun _ => none, [(2, nestedInner), (1, nestedOuter)]⟩

/-- Certificate node `0` for the outer join body. -/
def nestedNodeOuter : LowerNode :=
  { id := 0, srcCode := .ret 1, irLoc := ⟨none, 0, 0⟩, varMap := [], jpMap := []
    callDepth? := none, rule := .control, succs := [] }

/-- Certificate node `1` for the inner join body: it jumps to node `0`'s join point. -/
def nestedNodeInner : LowerNode :=
  { id := 1, srcCode := .jmp 1 [], irLoc := ⟨none, 0, 0⟩, varMap := [], jpMap := [(1, 0)]
    callDepth? := none, rule := .control, succs := [0] }

def nestedCtx : LowerCtx :=
  { witnessCtx with cert := { witnessCert with nodes := #[nestedNodeOuter, nestedNodeInner] } }

theorem nested_outer_rel (st : IRState) :
    JpEnvRel nestedCtx [(1, 0)] [(1, nestedOuter)] st := by
  refine .mk ?_ ?_
  · intro q hq
    have hq' : q = (1, 0) := List.mem_singleton.mp hq
    subst hq'
    exact ⟨nestedOuter, nestedNodeOuter, rfl, rfl, rfl, rfl,
      fun e he => absurd he (by simp [nestedNodeOuter])⟩
  · intro q hq jp n' hf hn
    have hq' : q = (1, 0) := List.mem_singleton.mp hq
    subst hq'
    have hn' : nestedNodeOuter = n' := Option.some.inj hn
    have hj : nestedOuter = jp := Option.some.inj hf
    subst hn'
    subst hj
    exact JpEnvRel.nil _ _ _

/-- Both active join points of `nestedEnv` correspond, including `inner`'s captured `outer`. -/
theorem nested_env_rel (st : IRState) :
    JpEnvRel nestedCtx [(2, 1), (1, 0)] nestedEnv.jps st := by
  refine .mk ?_ ?_
  · intro q hq
    rcases List.mem_cons.mp hq with h | h
    · subst h
      exact ⟨nestedInner, nestedNodeInner, rfl, rfl, rfl, rfl,
        fun e he => absurd he (by simp [nestedNodeInner])⟩
    · have h' : q = (1, 0) := List.mem_singleton.mp h
      subst h'
      exact ⟨nestedOuter, nestedNodeOuter, rfl, rfl, rfl, rfl,
        fun e he => absurd he (by simp [nestedNodeOuter])⟩
  · intro q hq jp n' hf hn
    rcases List.mem_cons.mp hq with h | h
    · subst h
      have hn' : nestedNodeInner = n' := Option.some.inj hn
      have hj : nestedInner = jp := Option.some.inj hf
      subst hn'
      subst hj
      exact nested_outer_rel st
    · have h' : q = (1, 0) := List.mem_singleton.mp h
      subst h'
      have hn' : nestedNodeOuter = n' := Option.some.inj hn
      subst hn'
      exact JpEnvRel.nil _ _ _

/-- The jump `jmp inner` from the nested environment succeeds. -/
theorem nested_jmp_inner :
    jmpTarget nestedEnv 2 [] = some (⟨nestedInner.vars, nestedInner.jps⟩, .jmp 1 []) := rfl

/-- Regression for `jp_break`: jumping to `inner` preserves `JpEnvRel` for the inner node's
    `jpMap` against the captured `inner.jps`, and the subsequent jump to `outer` succeeds too. -/
theorem nested_jmp_preserves (st : IRState) :
    JpEnvRel nestedCtx nestedNodeInner.jpMap (⟨nestedInner.vars, nestedInner.jps⟩ : MonoEnv).jps
        st ∧
      jmpTarget ⟨nestedInner.vars, nestedInner.jps⟩ 1 [] =
        some (⟨nestedOuter.vars, nestedOuter.jps⟩, .ret 1) :=
  ⟨JpEnvRel.jmp (nested_env_rel st) (q := (2, 1)) (List.mem_cons_self) nested_jmp_inner rfl,
    rfl⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerCertificate."

end LeanSVM.Compiler.LowerCertificate

#print axioms LeanSVM.Compiler.LowerCertificate.InlineFutureTo.toFuture
#print axioms LeanSVM.Compiler.LowerCertificate.InlineSavedTo.transport

#print axioms LeanSVM.Compiler.LowerCertificate.InlineFutureTo.eq_of_atResume

#print axioms LeanSVM.Compiler.LowerCertificate.GuardedFuture.refl
#print axioms LeanSVM.Compiler.LowerCertificate.GuardedFuture.single
#print axioms LeanSVM.Compiler.LowerCertificate.GuardedFuture.call
#print axioms LeanSVM.Compiler.LowerCertificate.GuardedFuture.trans
#print axioms LeanSVM.Compiler.LowerCertificate.GuardedFuture.pop
#print axioms LeanSVM.Compiler.LowerCertificate.locationsApart_sound
#print axioms LeanSVM.Compiler.LowerCertificate.pendingNotAtAux_sound
#print axioms LeanSVM.Compiler.LowerCertificate.pendingNotAt_sound

#print axioms LeanSVM.Compiler.LowerCertificate.GuardedFuture.single_checked
#print axioms LeanSVM.Compiler.LowerCertificate.GuardedFuture.call_checked
