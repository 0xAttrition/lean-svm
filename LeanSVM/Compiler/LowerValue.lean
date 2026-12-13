import LeanSVM.Compiler.LowerCertificate
import LeanSVM.Compiler.LowerRegFacts
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler.LowerValue

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.LowerCertificate

/- Structural equality keeps the syntax checks computable for these nested inductives. -/
mutual
private def repEq : VarRep → VarRep → Bool
  | .joinedStep a b, .joinedStep c d => a == c && b == d
  | .joinedPair a b c, .joinedPair d e f => a == d && b == e && c == f
  | .reg a, .reg b => a == b
  | .boolReg a, .boolReg b => a == b
  | .constScalar a, .constScalar b => a == b
  | .constNat a, .constNat b => a == b
  | .erased, .erased => true
  | .ctorTag a xs, .ctorTag b ys => a == b && repsEq xs ys
  | _, _ => false
private def repsEq : List VarRep → List VarRep → Bool
  | [], [] => true
  | x :: xs, y :: ys => repEq x y && repsEq xs ys
  | _, _ => false
end
local instance : BEq VarRep := ⟨repEq⟩
theorem rep_beq (a : VarRep) : ∀ b, repEq a b = true ↔ a = b := by
  induction a using VarRep.rec
    (motive_2 := fun xs => ∀ ys, repsEq xs ys = true ↔ xs = ys)
  all_goals intros
  all_goals rename_i b
  all_goals cases b
  all_goals simp_all [repEq, repsEq, and_assoc]

local instance : LawfulBEq VarRep where
  eq_of_beq := (rep_beq _ _).mp
  rfl := (rep_beq _ _).mpr rfl

instance : DecidableEq VarRep := fun a b => decidable_of_iff _ (rep_beq a b)

local instance : BEq MonoAtom := ⟨fun a b => decide (a = b)⟩
local instance : LawfulBEq MonoAtom where
  eq_of_beq := of_decide_eq_true
  rfl := decide_eq_true rfl

local instance : BEq MonoRhs := ⟨fun a b => decide (a = b)⟩
local instance : LawfulBEq MonoRhs where
  eq_of_beq := of_decide_eq_true
  rfl := decide_eq_true rfl

mutual
private def codeEq : MonoCode → MonoCode → Bool
  | .letBind a r c, .letBind b s d => a == b && r == s && codeEq c d
  | .jp a ps c d, .jp b qs e f => a == b && ps == qs && codeEq c e && codeEq d f
  | .jmp a xs, .jmp b ys => a == b && xs == ys
  | .cases a xs d, .cases b ys e => a == b && altsEq xs ys && defaultEq d e
  | .ret a, .ret b => a == b
  | .unreach, .unreach => true
  | _, _ => false
private def altsEq : List (Nat × List MonoVar × MonoCode) → List (Nat × List MonoVar × MonoCode) → Bool
  | [], [] => true
  | (a, ps, c) :: xs, (b, qs, d) :: ys => a == b && ps == qs && codeEq c d && altsEq xs ys
  | _, _ => false
private def defaultEq : Option MonoCode → Option MonoCode → Bool
  | none, none => true
  | some c, some d => codeEq c d
  | _, _ => false
end
local instance : BEq MonoCode := ⟨codeEq⟩

theorem code_beq (a : MonoCode) : ∀ b, codeEq a b = true ↔ a = b := by
  induction a using MonoCode.rec
    (motive_2 := fun xs => ∀ ys, altsEq xs ys = true ↔ xs = ys)
    (motive_3 := fun x => ∀ y, defaultEq x y = true ↔ x = y)
    (motive_4 := fun x => ∀ y, (x.1 == y.1 && x.2.1 == y.2.1 && codeEq x.2.2 y.2.2) = true ↔ x = y)
    (motive_5 := fun x => ∀ y, (x.1 == y.1 && codeEq x.2 y.2) = true ↔ x = y)
  all_goals intros
  all_goals rename_i b
  all_goals cases b
  all_goals simp_all [codeEq, altsEq, defaultEq, and_assoc]

local instance : LawfulBEq MonoCode where
  eq_of_beq := (code_beq _ _).mp
  rfl := (code_beq _ _).mpr rfl

instance : DecidableEq MonoCode := fun a b => decidable_of_iff _ (code_beq a b)

/-- Computable equality exported for subsequent per-rule validators. -/
def varRepDecidableEq : DecidableEq VarRep := inferInstance

def monoCodeDecidableEq : DecidableEq MonoCode := inferInstance

/-- Exact compile-time representation of a source literal. -/
def literalRep : MonoLit → VarRep
  | .nat n => .constNat n
  | .uint8 v => .constScalar v.toUInt64
  | .uint16 v => .constScalar v.toUInt64
  | .uint32 v => .constScalar v.toUInt64
  | .uint64 v => .constScalar v
  | .bool b => .constScalar (if b then 1 else 0)
  | .unit => .erased

/-- Static atom correspondence extending `VarRep.Matches` to variable references. -/
def ValueRel (m : VarMap) (a : MonoAtom) (rep : VarRep) : Prop :=
  match a with
  | .var x => (x, rep) ∈ m
  | .lit l => rep = literalRep l
  | .erased => rep = .erased

instance (m : VarMap) (a : MonoAtom) (rep : VarRep) : Decidable (ValueRel m a rep) := by
  cases a
  all_goals simp only [ValueRel]
  all_goals infer_instance

export LeanSVM.Compiler.LowerCertificate (avoids jpClosure jpProtected)

/-- A local value action. Saved caller cursors are untouched by all three actions. -/
inductive Action where
  | zero
  | imm (r : VReg) (v : UInt64)
  | mov (rd rs : VReg)

def Action.write : Action → Option VReg
  | .zero => none
  | .imm r _ | .mov r _ => some r

def Action.input : Action → VarRep
  | .zero => .erased
  | .imm _ v => .constScalar v
  | .mov _ s => .reg s

def Action.apply (a : Action) (st : IRState) : IRState :=
  match a with
  | .zero => st
  | .imm r v => st.setVReg r v
  | .mov r s => st.setVReg r (st.vregs s)

/-- Resolve exactly the next statement, or recognize a zero-instruction binding. -/
def action? (ctx : LowerCtx) (n s : LowerNode) : Option Action := do
  if s.irLoc = n.irLoc then return .zero
  if s.irLoc ≠ { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 1 } then none else do
    let f ← n.irLoc.func? ctx.target
    let b ← findBlock? f.blocks.toList n.irLoc.blockId
    match b.stmts.toList.drop n.irLoc.stmtIdx with
    | .constImm r v :: _ => some (.imm r v)
    | .mov r t :: _ => some (.mov r t)
    | _ => none

/-- Validate only finite syntax and representation data, never a simulation proposition. -/
def checkValue (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .val && match n.srcCode, n.succs with
  | .letBind dst (.atom atom) body, [j] =>
    match ctx.cert.nodes[j]? with
    | none => false
    | some s =>
      match action? ctx n s with
      | none => false
      | some act =>
        decide (∃ p ∈ s.varMap, p.1 = dst) && decide (s.srcCode = body) &&
        decide (Flow n s) &&
        decide (∀ q ∈ s.jpMap, q ∈ n.jpMap) &&
        (match act.write with
        | none => true
        | some r => decide (ValueRel n.varMap atom act.input) && decide (jpProtected ctx r s.jpMap)) &&
        s.varMap.all (fun p =>
          if p.1 = dst then
            match act.write with
            | none => decide (ValueRel n.varMap atom p.2)
            | some r => decide (p.2 = .reg r)
          else decide (p ∈ n.varMap) &&
            match act.write with
            | none => true
            | some r => avoids r p.2)
  | _, _ => false

theorem value_sound {m : VarMap} {env : MonoEnv} {st : IRState}
    (hm : ∀ p ∈ m, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    {a : MonoAtom} {rep : VarRep} (h : ValueRel m a rep) :
    ∃ v, evalAtom env a = some v ∧ rep.Matches st v := by
  cases a with
  | var x => exact hm (x, rep) h
  | lit l =>
    subst rep
    refine ⟨litVal l, rfl, ?_⟩
    cases l
    all_goals simp [literalRep, litVal, VarRep.Matches]
  | erased =>
    subst rep
    exact ⟨.erased, rfl, True.intro⟩

theorem matches_write (r : VReg) (w : UInt64) (st : IRState) (rep : VarRep) :
    ∀ v, avoids r rep = true → rep.Matches st v → rep.Matches (st.setVReg r w) v := by
  induction rep using VarRep.rec
    (motive_2 := fun fs => ∀ vs, fs.all (avoids r) = true →
      VarRep.MatchesList st fs vs → VarRep.MatchesList (st.setVReg r w) fs vs)
  all_goals intros
  case joinedStep t p v ha hm =>
    have hn : r ≠ t ∧ r ≠ p := by simpa [avoids] using ha
    simpa [VarRep.Matches, IRState.setVReg, Ne.symm hn.1, Ne.symm hn.2] using hm
  case joinedPair t x y v ha hm =>
    have hn : r ≠ t ∧ r ≠ x ∧ r ≠ y := by simpa [avoids, Bool.and_eq_true, and_assoc] using ha
    simpa [VarRep.Matches, IRState.setVReg, Ne.symm hn.1, Ne.symm hn.2.1, Ne.symm hn.2.2] using hm
  case boolReg s v ha hm =>
    cases v
    all_goals simp_all [avoids, VarRep.Matches, IRState.setVReg, Ne.symm]
  case reg s v ha hm =>
    cases v
    all_goals simp_all [avoids, VarRep.Matches, IRState.setVReg, Ne.symm]
  case constScalar v x ha hm =>
    cases x
    all_goals exact hm
  case constNat v x ha hm =>
    cases x
    all_goals exact hm
  case erased x ha hm =>
    cases x
    all_goals exact hm
  case ctorTag t fs ih v ha hm =>
    cases v
    all_goals simp_all [avoids, VarRep.Matches]
  case nil vs ha hm =>
    cases vs
    all_goals simp_all [VarRep.MatchesList]
  case cons f fs ih ihs vs ha hm =>
    cases vs
    all_goals simp_all [VarRep.MatchesList, List.all_eq_true]

theorem jp_write {ctx : LowerCtx} {r : VReg} {roots : List (MonoVar × Nat)}
    (hp : jpProtected ctx r roots) {jps : List (MonoVar × MonoJp)} {st : IRState}
    (h : JpEnvRel ctx roots jps st) (w : UInt64) : JpEnvRel ctx roots jps (st.setVReg r w) := by
  obtain ⟨hr, hc⟩ := hp
  generalize he : jpClosure ctx roots = ids at hr hc
  clear he
  induction h with
  | @mk jm js st hv hj ih =>
    refine .mk ?_ ?_
    · intro q hq
      obtain ⟨jp, n, hfind, hn, hb, hparams, hvars⟩ := hv q hq
      obtain ⟨n', hn', hs, _⟩ := hc _ (hr q hq)
      have he : n' = n := Option.some.inj (hn'.symm.trans hn)
      subst n'
      refine ⟨jp, n, hfind, hn, hb, hparams, ?_⟩
      intro p hpm hnot
      obtain ⟨v, he, hm⟩ := hvars p hpm hnot
      exact ⟨v, he, matches_write r w st p.2 v (hs p hpm) hm⟩
    · intro q hq jp n hf hn
      obtain ⟨n', hn', _, hs⟩ := hc _ (hr q hq)
      have he : n' = n := Option.some.inj (hn'.symm.trans hn)
      subst n'
      exact ih q hq jp n hf hn hs

theorem action_run {ctx : LowerCtx} {n s : LowerNode} {act : Action}
    (ha : action? ctx n s = some act) (ic : IRCursor) (blk : Block)
    (hf : n.irLoc.func? ctx.target = some ic.func) (hb : ic.bid = n.irLoc.blockId)
    (hblk : findBlock? ic.func.blocks.toList ic.bid = some blk)
    (hs : ic.stmts = blk.stmts.toList.drop n.irLoc.stmtIdx) :
    s.irLoc.func? ctx.target = some ic.func ∧ ic.bid = s.irLoc.blockId ∧
    IRSegs ctx.target ic
      { ic with stmts := blk.stmts.toList.drop s.irLoc.stmtIdx, st := act.apply ic.st } := by
  unfold action? at ha
  by_cases he : s.irLoc = n.irLoc
  · simp [he] at ha
    subst act
    exact ⟨he ▸ hf, he ▸ hb, by simpa [he, Action.apply, ← hs] using IRSegs.refl ic⟩
  · have hg : s.irLoc = { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 1 } := by
      by_cases hn : s.irLoc = { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 1 }
      · exact hn
      · simp [he, hn] at ha
    rw [ite_eq_right he, ite_eq_right (not_not_intro hg)] at ha
    simp only [hf] at ha
    dsimp only [Bind.bind, Option.bind] at ha
    rw [← hb, hblk] at ha
    dsimp only [Bind.bind, Option.bind] at ha
    cases hd : blk.stmts.toList.drop n.irLoc.stmtIdx with
    | nil => simp [hd] at ha
    | cons stmt rest =>
      cases stmt
      all_goals simp only [hd] at ha
      all_goals try contradiction
      all_goals injection ha with heq
      all_goals subst act
      all_goals refine ⟨?_, ?_, ?_⟩
      all_goals try simpa [hg, IRLoc.func?] using hf
      all_goals try simpa [hg] using hb
      all_goals
        have hrest : blk.stmts.toList.drop s.irLoc.stmtIdx = rest := by
          simp [hg, List.drop_add_one_eq_tail_drop, hd]
        rw [hrest]
        exact IRSegs.single (IRStep.plain (hs.trans hd) rfl rfl)

theorem action_matches (act : Action) (st : IRState) (r : VReg) (v : MonoVal)
    (hr : act.write = some r) (hv : act.input.Matches st v) :
    (VarRep.reg r).Matches (act.apply st) v := by
  cases act
  all_goals cases v
  all_goals simp_all [Action.write, Action.input, Action.apply, VarRep.Matches, IRState.setVReg]

theorem action_preserves (act : Action) (st : IRState) (rep : VarRep) (v : MonoVal)
    (h : match act.write with | none => True | some r => avoids r rep = true)
    (hm : rep.Matches st v) : rep.Matches (act.apply st) v := by
  cases act with
  | zero => exact hm
  | imm r w => exact matches_write r w st rep v h hm
  | mov r s => exact matches_write r (st.vregs s) st rep v h hm

theorem jp_subset {ctx : LowerCtx} {a b : List (MonoVar × Nat)} {jps} {st}
    (h : ∀ q ∈ a, q ∈ b) (hr : JpEnvRel ctx b jps st) : JpEnvRel ctx a jps st := by
  cases hr with
  | mk hv hj => exact .mk (fun q hq => hv q (h q hq)) (fun q hq => hj q (h q hq))

/-- Every accepted value node simulates one source step with zero or one local IR step. -/
theorem checkValue_sound : RuleSound checkValue := by
  intro ctx n h
  simp only [checkValue, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  next dst atom body j hcode hsucc =>
    split at h
    next => contradiction
    next s hn =>
      split at h
      next => contradiction
      next act ha =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨⟨⟨_, hbody⟩, hdepth⟩, hjps⟩, hwrite⟩, hvars⟩ := h
        intro ks x ms ic cs hrel
        obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩,
          hm, hh, hsp, hro, hv, hj⟩ := hrel
        subst ms
        rw [hc, hcode]
        refine ⟨?_, ?_⟩
        · intro y hstep
          cases hstep
        · intro code' env' k' mc' hstep
          cases hstep with
          | letVal heval =>
            rename_i val
            have hatom : evalAtom env atom = some val := by
              cases he : evalAtom env atom with
              | none => simp [evalRhs, he] at heval
              | some v =>
                simp only [evalRhs, he, RhsOut.val.injEq] at heval
                obtain ⟨rfl, rfl⟩ := heval
                rfl
            have hmc : mc' = mc := by
              simpa [evalRhs, hatom] using heval.symm
            subst mc'
            obtain ⟨hf', hb', hseg⟩ := action_run ha ic blk hf hb hblk hstmts
            refine ⟨j, by simp [hsucc], s, ks, _, cs, hn, StackSegs.of_segs hseg cs, ?_⟩
            refine ⟨body, env.bind dst val, k, mc, rfl, hbody.symm, hdepth.move hk, hdepth.depth hd, hf', hb',
              ⟨blk, hblk, rfl⟩, ?_, hh, ?_, ?_, ?_, ?_⟩
            · cases act
              all_goals exact hm
            · cases act
              all_goals exact hsp
            · cases act
              all_goals exact hro
            · intro p hp
              have hpv := hvars p hp
              by_cases he : p.1 = dst
              · simp only [he, ↓reduceIte] at hpv
                refine ⟨val, by simp [MonoEnv.bind, he], ?_⟩
                cases hw : act.write with
                | none =>
                  rw [hw] at hpv
                  obtain ⟨v, hev, hmatch⟩ := value_sound hv (of_decide_eq_true hpv)
                  have heq := Option.some.inj (hev.symm.trans hatom)
                  subst v
                  cases act
                  all_goals simp_all [Action.write, Action.apply]
                | some r =>
                  rw [hw] at hpv
                  have hpreg : p.2 = .reg r := of_decide_eq_true hpv
                  rw [hpreg]
                  rw [hw] at hwrite
                  obtain ⟨hinput, _⟩ := Bool.and_eq_true_iff.mp hwrite
                  obtain ⟨v, hev, hmatch⟩ := value_sound hv (of_decide_eq_true hinput)
                  have heq := Option.some.inj (hev.symm.trans hatom)
                  subst v
                  exact action_matches act ic.st r val hw hmatch
              · simp only [he, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hpv
                obtain ⟨v, hev, hmatch⟩ := hv p hpv.1
                refine ⟨v, by simpa [MonoEnv.bind, he] using hev, ?_⟩
                apply action_preserves act ic.st p.2 v ?_ hmatch
                cases hw : act.write
                · trivial
                · simpa [hw] using hpv.2
            · have hj' := jp_subset hjps hj
              cases act with
              | zero => exact hj'
              | imm r v =>
                simp only [Action.write, Bool.and_eq_true, decide_eq_true_eq] at hwrite
                exact jp_write hwrite.2 hj' v
              | mov r t =>
                simp only [Action.write, Bool.and_eq_true, decide_eq_true_eq] at hwrite
                exact jp_write hwrite.2 hj' (ic.st.vregs t)
          | letCall heval =>
            cases he : evalAtom env atom
            all_goals simp [evalRhs, he] at heval
  next => contradiction

/-- The shared Step 6 constant-materialization example is accepted. -/
theorem materialized_ok : checkValue witnessCtx witnessNode0 = true := by decide

theorem materialized_simulation : NodeSimulation witnessCtx witnessNode0 :=
  checkValue_sound _ _ materialized_ok

/-- Small concrete contexts for exact natural constants and register copies. -/
def valueContext (n s : LowerNode) (stmts : Array Stmt) : LowerCtx :=
  { source := { entry := `entry, decls := [{ name := `entry, params := [0], body := n.srcCode }] }
    rodata := []
    target := { entry := { name := "value", params := #[0], blocks := #[
      { id := 0, stmts := stmts, term := .ret 2 }] }, rodata := ByteArray.empty }
    cert := { nodes := #[n, s], entry := 0, helpers := #[] } }

def natNode : LowerNode :=
  { witnessNode0 with srcCode := .letBind 1 (.atom (.lit (.nat 42))) (.ret 1) }

def natSucc : LowerNode :=
  { witnessNode1 with irLoc := ⟨none, 0, 0⟩, varMap := [(1, .constNat 42)] }

theorem nat_ok : checkValue (valueContext natNode natSucc #[]) natNode = true := by decide

theorem nat_simulation : NodeSimulation (valueContext natNode natSucc #[]) natNode :=
  checkValue_sound _ _ nat_ok

def movNode : LowerNode :=
  { witnessNode0 with srcCode := .letBind 2 (.atom (.var 1)) (.ret 2), varMap := [(1, .reg 1)] }

def movSucc : LowerNode :=
  { witnessNode1 with srcCode := .ret 2, varMap := [(2, .reg 2), (1, .reg 1)] }

theorem mov_ok :
    checkValue (valueContext movNode movSucc #[.mov 2 1]) movNode = true := by
  simp [checkValue, valueContext, movNode, movSucc, witnessNode0, witnessNode1, action?,
    IRLoc.func?, findBlock?, Action.write, Action.input, ValueRel, avoids, jpProtected, jpClosure]
  decide

theorem mov_simulation : NodeSimulation (valueContext movNode movSucc #[.mov 2 1]) movNode :=
  checkValue_sound _ _ mov_ok

theorem wrong_constant_rejected :
    checkValue (valueContext witnessNode0 witnessNode1 #[.constImm 1 41]) witnessNode0 = false := by
  decide

def clobberNode : LowerNode := { witnessNode0 with varMap := [(0, .reg 1)] }

def clobberSucc : LowerNode := { witnessNode1 with varMap := [(1, .reg 1), (0, .reg 1)] }

theorem clobber_rejected :
    checkValue (valueContext clobberNode clobberSucc #[.constImm 1 42]) clobberNode = false := by
  simp [checkValue, valueContext, clobberNode, clobberSucc, witnessNode0, witnessNode1, action?,
    IRLoc.func?, findBlock?, Action.write, Action.input, ValueRel, avoids]

open LowerRegFacts

/-- A zero-instruction binding may read a certified constant register. -/
def reuseAtom (facts : List RegFact) (m : VarMap) (a : MonoAtom) (rep : VarRep) : Bool :=
  match rep with
  | .reg r =>
    let has (rep : VarRep) := match rep with
      | .constScalar w => decide (.eqImm r w ∈ facts)
      | _ => false
    match a with
    | .lit l => has (literalRep l)
    | .var x => m.any (fun p => decide (p.1 = x) && has p.2)
    | .erased => false
  | _ => false

theorem reuse_matches {facts m a rep st env}
    (h : reuseAtom facts m a rep = true) (hf : FactsHold facts st)
    (hv : ∀ p ∈ m, ∃ val, env.vars p.1 = some val ∧ p.2.Matches st val) :
    ∃ val, evalAtom env a = some val ∧ rep.Matches st val := by
  cases rep
  all_goals try simp [reuseAtom] at h
  next r =>
    have hw : ∃ w, ValueRel m a (.constScalar w) ∧ .eqImm r w ∈ facts := by
      cases a with
      | lit l =>
        dsimp only at h
        split at h
        next w he => exact ⟨w, he.symm, of_decide_eq_true h⟩
        next => contradiction
      | var x =>
        dsimp only at h
        obtain ⟨p, hp, hh⟩ := List.any_eq_true.mp h
        obtain ⟨hx, hh⟩ := Bool.and_eq_true_iff.mp hh
        have hx : p.1 = x := of_decide_eq_true hx
        split at hh
        next w he =>
          refine ⟨w, ?_, of_decide_eq_true hh⟩
          have hp' : p = (x, .constScalar w) := Prod.ext hx he
          simpa only [ValueRel, hp'] using hp
        next => contradiction
      | erased => contradiction
    obtain ⟨w, hw, hm⟩ := hw
    obtain ⟨val, he, hv⟩ := value_sound hv hw
    refine ⟨val, he, ?_⟩
    have hr := hf _ hm
    cases val
    all_goals simp_all [VarRep.Matches, RegFact.Holds]

def checkReuse (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .val && match n.srcCode, n.succs with
  | .letBind dst (.atom atom) body, [j] =>
    match ctx.cert.nodes[j]? with
    | none => false
    | some s =>
      decide (∃ p ∈ s.varMap, p.1 = dst) && decide (s.srcCode = body) &&
      decide (s.irLoc = n.irLoc) && decide (Flow n s) &&
      decide (∀ q ∈ s.jpMap, q ∈ n.jpMap) &&
      s.varMap.all (fun p => if p.1 = dst then
          reuseAtom (atLoc ctx.target (computeRegFacts ctx.target) n.irLoc) n.varMap atom p.2
        else decide (p ∈ n.varMap))
  | _, _ => false

/-- The binding checker obtains its register equality from the current semantic facts. -/
theorem checkReuse_sound {ctx n dst atom body j s st env val}
    (hc : checkReuse ctx n = true) (hcode : n.srcCode = .letBind dst (.atom atom) body)
    (hsucc : n.succs = [j]) (hn : ctx.cert.nodes[j]? = some s)
    (hf : FactsHold (atLoc ctx.target (computeRegFacts ctx.target) n.irLoc) st)
    (hv : ∀ p ∈ n.varMap, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    (he : evalAtom env atom = some val) :
    ∀ p ∈ s.varMap, ∃ v, (env.bind dst val).vars p.1 = some v ∧ p.2.Matches st v := by
  simp only [checkReuse, hcode, hsucc, hn, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hc
  intro p hp
  have hh := hc.2.2 p hp
  by_cases hd : p.1 = dst
  · rw [ite_eq_left hd] at hh
    obtain ⟨v, hev, hm⟩ := reuse_matches hh hf hv
    have heq := Option.some.inj (hev.symm.trans he)
    subst v
    exact ⟨val, by simp [MonoEnv.bind, hd], hm⟩
  · rw [ite_eq_right hd] at hh
    obtain ⟨v, hev, hm⟩ := hv p (of_decide_eq_true hh)
    exact ⟨v, by simpa [MonoEnv.bind, hd] using hev, hm⟩

theorem reuse_simulation {K : KontSpec} {P ctx n}
    (hmove : ∀ {s x ic k ks cs}, s.irLoc = n.irLoc → Flow n s →
      K ctx n x ic k ks cs → K ctx s x ic k ks cs)
    (h : checkReuse ctx n = true) : NodeSimulationWith (withFacts K) P ctx n := by
  have hc := h
  simp only [checkReuse, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  next dst atom body j hcode hsucc =>
    split at h
    next => contradiction
    next s hn =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨⟨_, hbody⟩, hloc⟩, hflow⟩, hjps⟩, _⟩ := h
      intro ks x ms ic cs hr _
      obtain ⟨code, env, k, mc, hms, hcode', ⟨hk, hfact⟩, hd, hf, hb, ⟨blk, hblk, hstmts⟩,
        hm, hh, hsp, hro, hv, hj⟩ := hr
      have hhere := cursor_atLoc (hfact ic List.mem_cons_self) hf hb hblk hstmts
      subst ms
      rw [hcode', hcode]
      constructor
      · intro y hs
        cases hs
      · intro code' env' k' mc' hs
        cases hs with
        | letVal heval =>
          rename_i val
          have he : evalAtom env atom = some val := by
            cases ha : evalAtom env atom with
            | none => simp [evalRhs, ha] at heval
            | some v =>
              simp only [evalRhs, ha, RhsOut.val.injEq] at heval
              obtain ⟨rfl, rfl⟩ := heval
              rfl
          have heq : mc' = mc := by simpa [evalRhs, he] using heval.symm
          subst mc'
          refine ⟨j, by simp [hsucc], s, ks, ic, cs, hn, .refl _, ?_⟩
          exact ⟨body, env.bind dst val, k, mc, rfl, hbody.symm,
            ⟨hmove hloc hflow hk, hfact⟩, hflow.depth hd,
            hloc ▸ hf, hloc ▸ hb, ⟨blk, hblk, hloc ▸ hstmts⟩, hm, hh, hsp, hro,
            checkReuse_sound hc hcode hsucc hn hhere hv he, jp_subset hjps hj⟩
        | letCall heval =>
          cases ha : evalAtom env atom
          all_goals simp [evalRhs, ha] at heval
  next => contradiction

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerValue."

end LeanSVM.Compiler.LowerValue

#print axioms LeanSVM.Compiler.LowerValue.reuse_matches
#print axioms LeanSVM.Compiler.LowerValue.checkReuse_sound
