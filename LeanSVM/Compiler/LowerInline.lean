import LeanSVM.Compiler.LowerControl
import LeanSVM.Compiler.LowerScalar
import LeanSVM.Compiler.LowerHelpers
import LeanSVM.Compiler.LowerReturn

/-! Steps 17 and 54: inline continuations, preserved live registers, and unbounded tail recursion. -/

namespace LeanSVM.Compiler.LowerInline

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerValue LeanSVM.Compiler.LowerLayout

attribute [local instance] instDecidableEqVarRep instDecidableEqMonoCode

def stable : VarRep → Bool
  | .constScalar _ | .constNat _ | .erased => true
  | _ => false

theorem stable_sound {r : VarRep} {v : MonoVal} {st : IRState}
    (h : stable r = true) (hm : r.Matches st v) : ∀ st', r.Matches st' v := by
  intro st'
  cases r
  all_goals cases v
  all_goals first | contradiction | exact hm

/-- Blocks that can be entered through an IR edge, including every branch arm. -/
def targeted (f : Func) (bid : BlockId) : Bool :=
  f.blocks.toList.any (fun b => b.term.succs.toList.contains bid)

/-- A conservative preserved-register set for every possible future block entry.
The current block's already executed prefix is excluded unless an edge can reenter it. -/
def preserved (f : Func) (r : VReg) : Bool :=
  f.blocks.toList.all (fun b => !targeted f b.id ||
    (decide (r ∉ b.params.toList) && b.stmts.toList.all (fun s => decide (s.defReg? ≠ some r))))

mutual
/-- Every register read by a saved representation must pass the same frame check. -/
def savedRegs (keep : VReg → Bool) : VarRep → Bool
  | .reg r | .boolReg r => keep r
  | .joinedStep tag payload => keep tag && keep payload
  | .joinedPair tag v1 v2 => keep tag && keep v1 && keep v2
  | .ctorTag _ fs => savedFields keep fs
  | .constScalar _ | .constNat _ | .erased => true

def savedFields (keep : VReg → Bool) : List VarRep → Bool
  | [] => true
  | r :: rs => savedRegs keep r && savedFields keep rs
end

/-- Register checks lift recursively through every representation, including constructor fields. -/
theorem savedRegs_matches {keep : VReg → Bool} {a b : IRState}
    (he : ∀ r, keep r = true → b.vregs r = a.vregs r) (rep : VarRep) :
    ∀ v, savedRegs keep rep = true → rep.Matches a v → rep.Matches b v := by
  induction rep using VarRep.rec
    (motive_2 := fun fs => ∀ vs, savedFields keep fs = true →
      VarRep.MatchesList a fs vs → VarRep.MatchesList b fs vs)
  case reg r =>
    intro v hs hm
    have hr := he r hs
    cases v
    all_goals simp_all [VarRep.Matches]
  case boolReg r =>
    intro v hs hm
    have hr := he r hs
    cases v
    all_goals simp_all [VarRep.Matches]
  case joinedStep tag payload =>
    intro v hs hm
    obtain ⟨ht, hp⟩ := Bool.and_eq_true_iff.mp hs
    simpa only [VarRep.Matches, he tag ht, he payload hp] using hm
  case joinedPair tag v1 v2 =>
    intro v hs hm
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hs
    obtain ⟨ht, hv1⟩ := Bool.and_eq_true_iff.mp h1
    simpa only [VarRep.Matches, he tag ht, he v1 hv1, he v2 h2] using hm
  all_goals intros
  all_goals rename_i v hs hm
  all_goals cases v
  all_goals simp_all [savedRegs, savedFields, VarRep.Matches, VarRep.MatchesList]

/-- Compatibility frame check for executions with no explicit resume boundary. -/
def savedReg (ctx : LowerCtx) (n : LowerNode) (r : VReg) : Bool :=
  match n.irLoc.func? ctx.target with
  | some f => match findBlock? f.blocks.toList n.irLoc.blockId with
    | some b => preserved f r &&
      (b.stmts.toList.drop n.irLoc.stmtIdx).all (fun s => decide (s.defReg? ≠ some r))
    | none => false
  | none => false

/-- Constants are stable. Every register in a recursive representation needs a frame. -/
def saved (ctx : LowerCtx) (n : LowerNode) (rep : VarRep) : Bool :=
  savedRegs (savedReg ctx n) rep

private theorem jump_target {t : Term} {st : IRState} {bid args}
    (h : evalIRTerm t st = .jump bid args) : bid ∈ t.succs.toList := by
  cases t with
  | jmp dst vs =>
    cases h
    simp [Term.succs]
  | br cond yes ys no ns =>
    simp only [evalIRTerm] at h
    split at h
    all_goals cases h
    all_goals simp [Term.succs]
  | brCmp op a b yes ys no ns =>
    simp only [evalIRTerm] at h
    split at h
    all_goals cases h
    all_goals simp [Term.succs]
  | brCmpImm op a imm yes ys no ns =>
    simp only [evalIRTerm] at h
    split at h
    all_goals cases h
    all_goals simp [Term.succs]
  | ret r => contradiction
  | unreach => contradiction

theorem hostResult_preserves {st : IRState} {dst : Option VReg} {r rv mem}
    (h : dst ≠ some r) : (hostResult st dst rv mem).vregs r = st.vregs r := by
  cases dst with
  | none => rfl
  | some d =>
    exact IRState.setVReg_ne _ d r rv (fun he => h (by simp [he]))

private theorem preserved_block {f : Func} {r : VReg} (h : preserved f r = true)
    {bid : BlockId} {b : Block} (hb : findBlock? f.blocks.toList bid = some b) (ht : targeted f bid = true) :
    r ∉ b.params.toList ∧ ∀ s ∈ b.stmts.toList, s.defReg? ≠ some r := by
  have hm := List.mem_of_find?_eq_some hb
  have hh := List.all_eq_true.mp h b hm
  have hid : b.id = bid := by simpa [findBlock?] using List.find?_some hb
  simpa only [hid, ht, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] using hh

private theorem future_preserves {p : Program} {a b : IRCursor} {r : VReg}
    (h : InlineFuture p a b) (hf : preserved a.func r = true)
    (hs : ∀ s ∈ a.stmts, s.defReg? ≠ some r) : b.st.vregs r = a.st.vregs r ∧
      preserved b.func r = true ∧ (∀ s ∈ b.stmts, s.defReg? ≠ some r) := by
  induction h with
  | refl => exact ⟨rfl, hf, hs⟩
  | @step a mid b hstep htail ih =>
    have hone : mid.st.vregs r = a.st.vregs r ∧ preserved mid.func r = true ∧
        (∀ s ∈ mid.stmts, s.defReg? ≠ some r) := by
      cases hstep with
      | plain he _ hex =>
        rw [he] at hs
        exact ⟨evalIRStmt_vreg_of_defReg_ne _ _ _ r (hs _ List.mem_cons_self) hex,
          hf, fun s hm => hs s (List.mem_cons_of_mem _ hm)⟩
      | syscall he _ =>
        rw [he] at hs
        exact ⟨hostResult_preserves (hs _ List.mem_cons_self),
          hf, fun s hm => hs s (List.mem_cons_of_mem _ hm)⟩
      | call he _ _ _ _ _ =>
        rw [he] at hs
        exact ⟨hostResult_preserves (hs _ List.mem_cons_self),
          hf, fun s hm => hs s (List.mem_cons_of_mem _ hm)⟩
      | @jump c blk tb tgt args _ hb he ht _ =>
        have htarget : targeted a.func tgt = true := by
          apply List.any_eq_true.mpr
          exact ⟨_, List.mem_of_find?_eq_some hb, List.contains_iff_mem.mpr (jump_target he)⟩
        obtain ⟨hp, hh⟩ := preserved_block hf ht htarget
        refine ⟨?_, hf, hh⟩
        apply bindParallelVals_vregs_not_mem
        intro v w hm
        have hv := (List.of_mem_zip hm).1
        exact fun he => hp (he ▸ hv)
    obtain ⟨hv, hf', hs'⟩ := ih hone.2.1 hone.2.2
    exact ⟨hv.trans hone.1, hf', hs'⟩
  | call he =>
    rw [he] at hs
    exact ⟨hostResult_preserves (hs _ List.mem_cons_self),
      hf, fun s hm => hs s (List.mem_cons_of_mem _ hm)⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨hv1, hf1, hs1⟩ := ih1 hf hs
    obtain ⟨hv2, hf2, hs2⟩ := ih2 hf1 hs1
    exact ⟨hv2.trans hv1, hf2, hs2⟩

/-- A point records the remaining suffix, so the resume index is checked exactly. -/
abbrev ScopePoint := BlockId × List Stmt

local instance : BEq ScopePoint := ⟨fun a b => decide (a = b)⟩
local instance : LawfulBEq ScopePoint where
  eq_of_beq := of_decide_eq_true
  rfl := decide_eq_true rfl

/-- Possible local successors, with the resume point as an absorbing boundary. -/
def scopeNext (f : Func) (resume point : ScopePoint) : List ScopePoint :=
  if point = resume then [] else
  match point.2 with
  | _ :: rest => [(point.1, rest)]
  | [] => match findBlock? f.blocks.toList point.1 with
    | none => []
    | some b => b.term.succs.toList.filterMap fun bid =>
      (findBlock? f.blocks.toList bid).map fun tb => (bid, tb.stmts.toList)

/-- Discovery is only a hint. `checkScopePoint` independently checks closure and writes. -/
def scopeRegion (f : Func) (resume start : ScopePoint) : List ScopePoint := Id.run do
  let mut region := [start]
  let fuel := f.blocks.toList.foldl (fun n b => n + b.stmts.size + 1) 1
  for _ in [:fuel] do
    let next := region.flatMap (scopeNext f resume)
    let expanded := next.foldl (fun ids point => if point ∈ ids then ids else point :: ids) region
    if expanded.length == region.length then return region
    region := expanded
  return region

/-- Every entered block's parameter writes belong to its incoming edge, including resume edges. -/
def checkScopePoint (f : Func) (resume : ScopePoint) (region : List ScopePoint)
    (r : VReg) (point : ScopePoint) : Bool :=
  if point = resume then true else
  match point.2 with
  | s :: rest => decide (s.defReg? ≠ some r ∧ (point.1, rest) ∈ region)
  | [] => match findBlock? f.blocks.toList point.1 with
    | none => false
    | some b => b.term.succs.toList.all fun bid =>
      match findBlock? f.blocks.toList bid with
      | none => false
      | some tb => decide (r ∉ tb.params.toList ∧ (bid, tb.stmts.toList) ∈ region)

private theorem scope_step {p : Program} {f : Func} {resume : ScopePoint}
    {region : List ScopePoint} {r : VReg} {a b : IRCursor}
    (hc : ∀ point ∈ region, checkScopePoint f resume region r point = true)
    (hf : a.func = f) (hm : (a.bid, a.stmts) ∈ region)
    (hn : (a.bid, a.stmts) ≠ resume) (hs : IRStep p a b) :
    b.st.vregs r = a.st.vregs r ∧ b.func = f ∧ (b.bid, b.stmts) ∈ region := by
  have h := hc _ hm
  rw [checkScopePoint, ite_eq_right hn] at h
  cases hs with
  | plain he _ hex =>
    rw [he] at h
    obtain ⟨hd, ht⟩ := of_decide_eq_true h
    exact ⟨evalIRStmt_vreg_of_defReg_ne _ _ _ r hd hex, hf, ht⟩
  | syscall he _ =>
    rw [he] at h
    obtain ⟨hd, ht⟩ := of_decide_eq_true h
    exact ⟨hostResult_preserves hd, hf, ht⟩
  | call he _ _ _ _ _ =>
    rw [he] at h
    obtain ⟨hd, ht⟩ := of_decide_eq_true h
    exact ⟨hostResult_preserves hd, hf, ht⟩
  | @jump c blk tb tgt args he hb hj ht _ =>
    rw [he] at h
    have hb' : findBlock? f.blocks.toList a.bid = some blk := hf ▸ hb
    have ht' : findBlock? f.blocks.toList tgt = some tb := hf ▸ ht
    rw [hb'] at h
    have hh := List.all_eq_true.mp h tgt (jump_target hj)
    rw [ht'] at hh
    obtain ⟨hp, hm⟩ := of_decide_eq_true hh
    refine ⟨?_, hf, hm⟩
    apply bindParallelVals_vregs_not_mem
    intro v w hv heq
    exact hp (heq ▸ (List.of_mem_zip hv).1)

/-- A checked, closed region preserves registers until the first matching resume, inclusive. -/
theorem future_preservesTo {ctx : LowerCtx} {resume : IRLoc} {f : Func} {rb : Block}
    {region : List ScopePoint} {r : VReg} {a b : IRCursor}
    (hfun : resume.func? ctx.target = some f)
    (hblock : findBlock? f.blocks.toList resume.blockId = some rb)
    (hc : ∀ point ∈ region,
      checkScopePoint f (resume.blockId, rb.stmts.toList.drop resume.stmtIdx) region r point = true)
    (hf : a.func = f) (hm : (a.bid, a.stmts) ∈ region)
    (h : InlineFutureTo ctx.target resume a b) :
    b.st.vregs r = a.st.vregs r ∧ b.func = f ∧ (b.bid, b.stmts) ∈ region := by
  induction h with
  | refl => exact ⟨rfl, hf, hm⟩
  | @step a mid b hn hs _ ih =>
    have hne : (a.bid, a.stmts) ≠ (resume.blockId, rb.stmts.toList.drop resume.stmtIdx) := by
      intro he
      have hb : a.bid = resume.blockId := congrArg Prod.fst he
      have ht : a.stmts = rb.stmts.toList.drop resume.stmtIdx := congrArg Prod.snd he
      exact hn ⟨hf ▸ hfun, hb, rb, by simpa [hf, hb] using hblock, ht⟩
    obtain ⟨he, hf', hm'⟩ := scope_step hc hf hm hne hs
    obtain ⟨he', hf'', hm''⟩ := ih hf' hm'
    exact ⟨he'.trans he, hf'', hm''⟩
  | @call a dst lbl args rest rv mem host hn hs =>
    have hne : (a.bid, a.stmts) ≠ (resume.blockId, rb.stmts.toList.drop resume.stmtIdx) := by
      intro he
      have hb : a.bid = resume.blockId := congrArg Prod.fst he
      have ht : a.stmts = rb.stmts.toList.drop resume.stmtIdx := congrArg Prod.snd he
      exact hn ⟨hf ▸ hfun, hb, rb, by simpa [hf, hb] using hblock, ht⟩
    have hc' := hc _ hm
    rw [checkScopePoint, ite_eq_right hne, hs] at hc'
    obtain ⟨hd, ht⟩ := of_decide_eq_true hc'
    exact ⟨hostResult_preserves hd, hf, ht⟩
  | trans _ _ ih ih' =>
    obtain ⟨he, hf', hm'⟩ := ih hf hm
    obtain ⟨he', hf'', hm''⟩ := ih' hf' hm'
    exact ⟨he'.trans he, hf'', hm''⟩

/-- Scope discovery and independent closure checking are repeated for each captured register. -/
def scopedReg (ctx : LowerCtx) (n t : LowerNode) (r : VReg) : Bool :=
  decide (n.irLoc.helperLabel? = t.irLoc.helperLabel?) &&
  match n.irLoc.func? ctx.target with
  | none => false
  | some f => match findBlock? f.blocks.toList n.irLoc.blockId,
      findBlock? f.blocks.toList t.irLoc.blockId with
    | some nb, some tb =>
      let start := (n.irLoc.blockId, nb.stmts.toList.drop n.irLoc.stmtIdx)
      let stop := (t.irLoc.blockId, tb.stmts.toList.drop t.irLoc.stmtIdx)
      let region := scopeRegion f stop start
      decide (n.irLoc.stmtIdx ≤ nb.stmts.size ∧ t.irLoc.stmtIdx ≤ tb.stmts.size ∧ start ∈ region) &&
        region.all (checkScopePoint f stop region r)
    | _, _ => false

/-- Recursively preserve all captured registers only until this call's matching resume node. -/
def savedTo (ctx : LowerCtx) (n t : LowerNode) (rep : VarRep) : Bool :=
  savedRegs (scopedReg ctx n t) rep

/-- A pending capture transports across one step before its own resume cursor. -/
theorem savedTo_step {ctx : LowerCtx} {target : IRLoc} {a b : IRCursor} {rep v}
    (hsaved : InlineSavedTo ctx target a rep v)
    (hnotAt : ¬ target.AtCursor ctx.target a) (hstep : IRStep ctx.target a b) :
    InlineSavedTo ctx target b rep v :=
  fun c hbc => hsaved c (.trans (.step hnotAt hstep (.refl b)) hbc)

theorem savedTo_sound {ctx : LowerCtx} {n t : LowerNode} {ic : IRCursor}
    {rep : VarRep} {v : MonoVal}
    (h : savedTo ctx n t rep = true) (hm : rep.Matches ic.st v)
    (hf : n.irLoc.func? ctx.target = some ic.func) (hb : ic.bid = n.irLoc.blockId)
    (hl : ∃ blk, findBlock? ic.func.blocks.toList ic.bid = some blk ∧
      ic.stmts = blk.stmts.toList.drop n.irLoc.stmtIdx) : InlineSavedTo ctx t.irLoc ic rep v := by
  intro c hc
  apply savedRegs_matches (keep := scopedReg ctx n t) (a := ic.st) (b := c.st) ?_ rep v h hm
  intro r hr
  obtain ⟨blk, hblk, hs⟩ := hl
  obtain ⟨hlabel, hr⟩ := Bool.and_eq_true_iff.mp hr
  have hlabel := of_decide_eq_true hlabel
  have hfun : t.irLoc.func? ctx.target = some ic.func := by
    simpa only [IRLoc.func?, ← hlabel] using hf
  simp only [hf, ← hb, hblk] at hr
  cases ht : findBlock? ic.func.blocks.toList t.irLoc.blockId with
  | none => simp [ht] at hr
  | some tb =>
    simp only [ht] at hr
    obtain ⟨hstart, hall⟩ := Bool.and_eq_true_iff.mp hr
    obtain ⟨_, _, hmem⟩ := of_decide_eq_true hstart
    have hm' : (ic.bid, ic.stmts) ∈
        scopeRegion ic.func (t.irLoc.blockId, tb.stmts.toList.drop t.irLoc.stmtIdx)
          (ic.bid, blk.stmts.toList.drop n.irLoc.stmtIdx) := by
      simpa only [← hs] using hmem
    exact (future_preservesTo hfun ht (List.all_eq_true.mp hall) rfl hm' hc).1

theorem saved_sound {ctx : LowerCtx} {n : LowerNode} {ic : IRCursor}
    {rep : VarRep} {v : MonoVal}
    (h : saved ctx n rep = true) (hm : rep.Matches ic.st v)
    (hf : n.irLoc.func? ctx.target = some ic.func) (hb : ic.bid = n.irLoc.blockId)
    (hl : ∃ blk, findBlock? ic.func.blocks.toList ic.bid = some blk ∧
      ic.stmts = blk.stmts.toList.drop n.irLoc.stmtIdx) : InlineSaved ctx ic rep v := by
  intro c hc
  apply savedRegs_matches (keep := savedReg ctx n) (a := ic.st) (b := c.st) ?_ rep v h hm
  intro r hr
  obtain ⟨blk, hblk, hs⟩ := hl
  have hchk : preserved ic.func r = true ∧
      ∀ s ∈ ic.stmts, s.defReg? ≠ some r := by
    simpa only [savedReg, hf, ← hb, hblk, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq, ← hs] using hr
  exact (future_preserves hc hchk.1 hchk.2).1

def checkUnique (m : VarMap) : Bool :=
  m.all (fun p => m.all (fun q => decide (p.1 ≠ q.1 ∨ p.2 = q.2)))

theorem lookup_mem {m : VarMap} {k : MonoVar} {r : VarRep}
    (h : m.lookup? k = some r) : (k, r) ∈ m := by
  unfold VarMap.lookup? at h
  obtain ⟨p, hp, heq⟩ := Option.map_eq_some_iff.mp h
  have hp' := List.mem_of_find?_eq_some hp
  have hx := List.find?_some hp
  have hx' : p.1 = k := by simpa using hx
  have heq' : p = (k, r) := Prod.ext hx' heq
  exact heq' ▸ hp'

theorem lookup_eq_of_mem {m : VarMap} (hu : checkUnique m = true)
    {p : MonoVar × VarRep} (hp : p ∈ m) : m.lookup? p.1 = some p.2 := by
  induction m with
  | nil => simp at hp
  | cons q m ih =>
    have hu' : checkUnique m = true := by
      simp only [checkUnique, List.all_eq_true] at hu ⊢
      intro x hx y hy
      exact hu x (List.mem_cons_of_mem q hx) y (List.mem_cons_of_mem q hy)
    have huniq : p.1 = q.1 → p.2 = q.2 := by
      intro hkey
      have hall := List.all_eq_true.mp hu p hp
      have hdec := of_decide_eq_true (List.all_eq_true.mp hall q List.mem_cons_self)
      cases hdec with
      | inl hne => exact absurd hkey hne
      | inr heq => exact heq
    rcases List.mem_cons.mp hp with rfl | hpm
    · unfold VarMap.lookup?
      simp
    ·
      by_cases hkey : q.1 = p.1
      · unfold VarMap.lookup?
        simp [hkey, huniq hkey.symm]
      · have h1 := ih hu' hpm
        have hbeq : (q.1 == p.1) = false := by simp [hkey]
        have hgoal : VarMap.lookup? (q :: m) p.1 = VarMap.lookup? m p.1 := by
          unfold VarMap.lookup?
          simp [hbeq]
        rw [hgoal]
        exact h1

/-- Environment untouched by a `bindAll` whose parameter list omits the variable. -/
theorem bindAll_not_mem {e : MonoEnv} {ps : List MonoVar} {xs : List MonoVal} {e' : MonoEnv}
    (h : bindAll e ps xs = some e') {p : MonoVar} (hp : p ∉ ps) : e'.vars p = e.vars p := by
  induction ps generalizing e xs with
  | nil =>
    cases xs with
    | nil =>
      simp [bindAll] at h
      subst h
      rfl
    | cons x xs => simp [bindAll] at h
  | cons q ps ih =>
    cases xs with
    | nil => simp [bindAll] at h
    | cons x xs =>
      simp only [bindAll] at h
      have hpq : p ≠ q := fun he => hp (he ▸ List.mem_cons_self)
      have hp' : p ∉ ps := fun hm => hp (List.mem_cons_of_mem q hm)
      have h1 := ih (e := e.bind q x) h hp'
      simp only [MonoEnv.bind, hpq, ↓reduceIte] at h1
      exact h1

/-- The value bound at an index by `bindAll` (parameters are distinct). -/
theorem bindAll_getElem {e : MonoEnv} {ps : List MonoVar} {xs : List MonoVal} {e' : MonoEnv}
    (hn : ps.Nodup) (h : bindAll e ps xs = some e') :
    ∀ (i : Nat) {p : MonoVar} {v : MonoVal}, ps[i]? = some p → xs[i]? = some v →
      e'.vars p = some v := by
  induction ps generalizing e xs with
  | nil =>
    intro i p v hp _
    simp at hp
  | cons q ps ih =>
    cases xs with
    | nil =>
      intro i p v hp hx
      simp at hx
    | cons x xs =>
      intro i p v hp hx
      simp only [bindAll] at h
      have hn' := List.nodup_cons.mp hn
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hx
        subst hp
        subst hx
        have h1 := bindAll_not_mem h hn'.1
        rw [h1]
        simp [MonoEnv.bind]
      | succ i =>
        simp only [List.getElem?_cons_succ] at hp hx
        exact ih hn'.2 h i hp hx

/-- Decomposition of a successful evaluation of a cons atom list. -/
theorem evalAtoms_cons_some {e : MonoEnv} {a : MonoAtom} {as : List MonoAtom}
    {xs : List MonoVal} (h : evalAtoms e (a :: as) = some xs) :
    ∃ x ys, xs = x :: ys ∧ evalAtom e a = some x ∧ evalAtoms e as = some ys := by
  cases ha : evalAtom e a with
  | none => simp [evalAtoms, ha] at h
  | some x =>
    cases has : evalAtoms e as with
    | none => simp [evalAtoms, ha, has] at h
    | some ys =>
      refine ⟨x, ys, ?_, rfl, rfl⟩
      simp [evalAtoms, ha, has] at h
      exact h.symm

/-- Evaluated atoms have the same length as the atom list. -/
theorem evalAtoms_length {e : MonoEnv} {as : List MonoAtom} {xs : List MonoVal}
    (h : evalAtoms e as = some xs) : xs.length = as.length := by
  induction as generalizing xs with
  | nil =>
    simp [evalAtoms] at h
    subst h
    rfl
  | cons a as ih =>
    obtain ⟨x, ys, rfl, _, hys⟩ := evalAtoms_cons_some h
    simp only [List.length_cons]
    rw [ih hys]

/-- The value evaluated at an index by `evalAtoms`. -/
theorem evalAtoms_getElem {e : MonoEnv} {as : List MonoAtom} {xs : List MonoVal}
    (h : evalAtoms e as = some xs) :
    ∀ (i : Nat) {a : MonoAtom} {v : MonoVal}, as[i]? = some a → xs[i]? = some v →
      evalAtom e a = some v := by
  induction as generalizing xs with
  | nil =>
    intro i a v ha _
    simp at ha
  | cons b as ih =>
    obtain ⟨x, ys, rfl, hb, hys⟩ := evalAtoms_cons_some h
    intro i a v ha hx
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hx
      subst ha
      subst hx
      exact hb
    | succ i =>
      simp only [List.getElem?_cons_succ] at ha hx
      exact ih hys i ha hx

/-- The representation assigned to each parameter by a callee-entry map. -/
def checkParams (cm sm : VarMap) : List MonoVar → List MonoAtom → Bool
  | [], [] => true
  | p :: ps, a :: as =>
    (match sm.lookup? p with
    | none => false
    | some r => decide (ValueRel cm a r)) && checkParams cm sm ps as
  | _, _ => false

theorem checkParams_length {cm sm : VarMap} {ps : List MonoVar} {as : List MonoAtom}
    (h : checkParams cm sm ps as = true) : ps.length = as.length := by
  induction ps generalizing as with
  | nil =>
    cases as with
    | nil => rfl
    | cons a as => simp [checkParams] at h
  | cons p ps ih =>
    cases as with
    | nil => simp [checkParams] at h
    | cons a as =>
      simp only [checkParams] at h
      obtain ⟨_, htail⟩ := Bool.and_eq_true_iff.mp h
      simp only [List.length_cons, ih htail]

theorem checkParams_getElem {cm sm : VarMap} {ps : List MonoVar} {as : List MonoAtom}
    (h : checkParams cm sm ps as = true) :
    ∀ (i : Nat) {p : MonoVar} {a : MonoAtom}, ps[i]? = some p → as[i]? = some a →
      ∃ r, sm.lookup? p = some r ∧ ValueRel cm a r := by
  induction ps generalizing as with
  | nil =>
    intro i p a hp _
    simp at hp
  | cons q ps ih =>
    cases as with
    | nil =>
      intro i p a hp ha
      simp at ha
    | cons b as =>
      intro i p a hp ha
      simp only [checkParams] at h
      obtain ⟨hhead, htail⟩ := Bool.and_eq_true_iff.mp h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hp ha
        subst hp
        subst ha
        cases hl : sm.lookup? q with
        | none => simp [hl] at hhead
        | some r =>
          rw [hl] at hhead
          exact ⟨r, rfl, of_decide_eq_true hhead⟩
      | succ i =>
        simp only [List.getElem?_cons_succ] at hp ha
        exact ih htail i hp ha

/-- Evaluating all arguments and binding the callee parameters, with matches. -/
theorem params_match_aux {cm sm : VarMap} {env : MonoEnv} {st : IRState}
    (hm : ∀ p ∈ cm, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    (hu : checkUnique sm = true) :
    ∀ (ps : List MonoVar) (as : List MonoAtom) (e0 : MonoEnv), ps.Nodup →
      checkParams cm sm ps as = true →
      ∃ xs e', evalAtoms env as = some xs ∧ bindAll e0 ps xs = some e' ∧
        ∀ p ∈ sm, p.1 ∈ ps → ∃ v, e'.vars p.1 = some v ∧ p.2.Matches st v := by
  intro ps
  induction ps with
  | nil =>
    intro as e0 _ hchk
    cases as with
    | nil =>
      refine ⟨[], e0, rfl, rfl, ?_⟩
      intro p _ hp1
      simp at hp1
    | cons a as => simp [checkParams] at hchk
  | cons q ps ih =>
    intro as e0 hn hchk
    cases as with
    | nil => simp [checkParams] at hchk
    | cons a as =>
      simp only [checkParams] at hchk
      obtain ⟨hhead, htail⟩ := Bool.and_eq_true_iff.mp hchk
      cases hl : sm.lookup? q with
      | none => simp [hl] at hhead
      | some r =>
        have hrel : ValueRel cm a r := by
          rw [hl] at hhead
          exact of_decide_eq_true hhead
        obtain ⟨v, hv, hvm⟩ := value_sound hm hrel
        have hn' := List.nodup_cons.mp hn
        obtain ⟨xs, e', hatoms, hbind, htailmatch⟩ :=
          ih as (e0.bind q v) hn'.2 htail
        refine ⟨v :: xs, e', ?_, hbind, ?_⟩
        · simp [evalAtoms, hv, hatoms]
        · intro p hp hp1
          simp only [List.mem_cons] at hp1
          cases hp1 with
          | inl hpq =>
            have hp1eq : p.1 = q := hpq
            have hlookup := lookup_eq_of_mem hu hp
            rw [hp1eq, hl] at hlookup
            have hrep : p.2 = r := (Option.some.inj hlookup).symm
            refine ⟨v, ?_, ?_⟩
            · have hnot : p.1 ∉ ps := by
                rw [hp1eq]
                exact hn'.1
              have hvars := bindAll_not_mem hbind hnot
              rw [hvars]
              simp [MonoEnv.bind, hp1eq]
            · rw [hrep]
              exact hvm
          | inr hptail =>
            exact htailmatch p hp hptail

theorem params_match {cm sm : VarMap} {ps : List MonoVar} {as : List MonoAtom}
    {env : MonoEnv} {st : IRState}
    (hm : ∀ p ∈ cm, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    (hn : ps.Nodup) (hu : checkUnique sm = true)
    (hchk : checkParams cm sm ps as = true)
    (huns : ∀ p ∈ sm, p.1 ∈ ps) :
    ∃ xs e', evalAtoms env as = some xs ∧ bindAll MonoEnv.empty ps xs = some e' ∧
      ∀ p ∈ sm, ∃ v, e'.vars p.1 = some v ∧ p.2.Matches st v :=
  let ⟨xs, e', h1, h2, h3⟩ := params_match_aux hm hu ps as MonoEnv.empty hn hchk
  ⟨xs, e', h1, h2, fun p hp => h3 p hp (huns p hp)⟩

/-- Evaluation of a declared application is a `.call` outcome. -/
theorem evalApp_call {src : MonoProgram} {ro : MonoRodata} {env : MonoEnv} {mc : MonoMach}
    {fn : Lean.Name} {args : List MonoAtom} {decl : MonoDecl} {xs : List MonoVal}
    {e' : MonoEnv}
    (hdecl : findDecl src fn = some decl) (hatoms : evalAtoms env args = some xs)
    (hbind : bindAll MonoEnv.empty decl.params xs = some e') :
    evalRhs src ro env mc (.app fn args) = .call decl.body e' := by
  simp [evalRhs, hatoms, hdecl, hbind]

/-- The IR statement at a node is not a hardware call (inline entries execute none). -/
def headNotCall (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.irLoc.func? ctx.target with
  | none => false
  | some f =>
    match findBlock? f.blocks.toList n.irLoc.blockId with
    | none => false
    | some blk =>
      match blk.stmts.toList[n.irLoc.stmtIdx]? with
      | some (.call ..) => false
      | _ => true

def checkDirect (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.kont, n.srcCode with
  | .direct (some (j, dst)), .ret v =>
    match ctx.cert.nodes[j]?, n.varMap.lookup? v with
    | some t, some r =>
      decide (j ∈ n.succs ∧ t.irLoc = n.irLoc ∧ (dst, r) ∈ t.varMap ∧
        ∀ p ∈ t.varMap, p.1 = dst → p.2 = r)
    | _, _ => false
  | _, _ => false

theorem checkDirect_sound : RuleSound checkDirect := by
  intro ctx n h
  unfold checkDirect at h
  split at h
  next j dst v hmode hcode =>
    split at h
    next t r ht hr =>
      obtain ⟨hj, hloc, _, hdst⟩ := of_decide_eq_true h
      intro ks x ms ic cs hrel
      obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb, hl,
        hmem, hen, hsp, hro, hv, hjp⟩ := hrel
      rw [hmode] at hk
      cases hk with
      | inline ht' hbody htjp hdepth hsave hrest =>
        cases Option.some.inj (ht.symm.trans ht')
        subst ms
        rw [hc, hcode]
        refine ⟨?_, ?_⟩
        · intro y hstep
          cases hstep
        · intro code' env' k' mc' hstep
          cases hstep with
          | retFrame hx =>
            refine ⟨j, hj, t, ks, ic, cs, ht, .refl _, ?_⟩
            refine ⟨_, _, _, _, rfl, hbody.symm, hrest, hdepth,
              hloc ▸ hf, hloc ▸ hb, hloc ▸ hl, hmem, hen, hsp, hro, ?_, ?_⟩
            · intro p hp
              by_cases he : p.1 = dst
              · obtain ⟨val, hval, hm⟩ := hv _ (lookup_mem hr)
                cases hval.symm.trans hx
                exact ⟨_, by simp [MonoEnv.bind, he], (hdst p hp he) ▸ hm⟩
              · obtain ⟨val, hval, hm⟩ := hsave p hp he
                exact ⟨val, by simpa [MonoEnv.bind, he] using hval, hm ic (.refl _)⟩
            · rw [htjp]
              exact JpEnvRel.nil _ _ _
    next => contradiction
  next => contradiction

/-- Enter an inline body, obtaining its resume site from the callee continuation.
    Each body node, including the eventual return, is validated independently. -/
def checkInlineBodyWith (cap : LowerCtx → LowerNode → LowerNode → VarRep → Bool)
    (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.srcCode, n.succs with
  | .letBind dst (.app fn args) cont, [j] => Id.run do
    let some decl := findDecl ctx.source fn | return false
    let some s := ctx.cert.nodes[j]? | return false
    let .direct (some (jr, retDst)) := s.kont | return false
    let some t := ctx.cert.nodes[jr]? | return false
    return decide (
      s.srcCode = decl.body ∧ retDst = dst ∧ s.irLoc = n.irLoc ∧ s.jpMap = [] ∧
      s.callDepth? = n.callDepth? ∧ decl.params.Nodup ∧
      (∀ p ∈ s.varMap, p.1 ∈ decl.params) ∧ t.srcCode = cont ∧ t.jpMap = [] ∧ Flow n t ∧
      (∀ p ∈ t.varMap, p.1 ≠ dst → p ∈ n.varMap ∧ cap ctx n t p.2 = true) ∧
      checkUnique s.varMap = true ∧ checkParams n.varMap s.varMap decl.params args = true ∧
      headNotCall ctx n = true)
  | _, _ => false

def checkInlineBody (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkInlineBodyWith (fun ctx n _ => saved ctx n) ctx n

theorem checkInlineBody_sound : RuleSound checkInlineBody := by
  intro ctx n h
  unfold checkInlineBody checkInlineBodyWith at h
  split at h
  next dst fn args cont j hcode hsucc =>
    dsimp only [Id.run, Bind.bind, Pure.pure] at h
    split at h
    all_goals try contradiction
    rename_i decl hdecl
    split at h
    all_goals try contradiction
    rename_i s hs
    split at h
    all_goals try contradiction
    rename_i jr retDst hmode
    split at h
    all_goals try contradiction
    rename_i t ht
    obtain ⟨hbody, rfl, hloc, hsjp, hdep, hn, huns, hcont, htjp,
      hflow, hsave, hu, hp, _⟩ := of_decide_eq_true h
    intro ks x ms ic cs hrel
    obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb, hl,
      hmem, hen, hsp, hro, hv, hjp⟩ := hrel
    obtain ⟨xs, e', ha, hbind, hmatch⟩ := params_match hv hn hu hp huns
    have hcall := evalApp_call (ro := ctx.rodata) (mc := mc) hdecl ha hbind
    subst ms
    rw [hc, hcode]
    refine ⟨?_, ?_⟩
    · intro y hstep
      cases hstep
    · intro code' env' k' mc' hstep
      cases hstep with
      | letVal he => cases hcall.symm.trans he
      | letCall he =>
        cases hcall.symm.trans he
        refine ⟨j, by simp [hsucc], s, ks, ic, cs, hs, .refl _, ?_⟩
        refine ⟨_, _, _, _, rfl, hbody.symm, ?_, ?_, hloc ▸ hf,
          hloc ▸ hb, hloc ▸ hl, hmem, hen, hsp, hro, hmatch, ?_⟩
        · rw [hmode]
          refine .inline ht hcont htjp (hflow.depth hd) ?_ (hflow.move hk)
          intro p hp hpd
          obtain ⟨hp', hstable⟩ := hsave p hp hpd
          obtain ⟨v, hv, hm⟩ := hv p hp'
          exact ⟨v, hv, saved_sound hstable hm hf hb hl⟩
        · intro d hs
          exact hd d (hdep.symm.trans hs)
        · rw [hsjp]
          exact JpEnvRel.nil _ _ _
  next => contradiction

def checkTailParams (cm sm : VarMap) :
    List MonoVar → List MonoAtom → List VReg → List VReg → Bool
  | [], [], [], [] => true
  | p :: ps, a :: as, hp :: hps, ir :: irs =>
    (match sm.lookup? p with
    | some (.reg hr) => decide (hr = hp)
    | _ => false) &&
    decide (ValueRel cm a (.reg ir)) &&
    checkTailParams cm sm ps as hps irs
  | _, _, _, _ => false

theorem checkTailParams_length {cm sm : VarMap} {ps : List MonoVar}
    {as : List MonoAtom} {hps irs : List VReg}
    (h : checkTailParams cm sm ps as hps irs = true) :
    ps.length = as.length ∧ ps.length = hps.length ∧ ps.length = irs.length := by
  induction ps generalizing as hps irs with
  | nil =>
    cases as with
    | nil =>
      cases hps with
      | nil =>
        cases irs with
        | nil => exact ⟨rfl, rfl, rfl⟩
        | cons ir irs => simp [checkTailParams] at h
      | cons hp hps => simp [checkTailParams] at h
    | cons a as => simp [checkTailParams] at h
  | cons p ps ih =>
    cases as with
    | nil => simp [checkTailParams] at h
    | cons a as =>
      cases hps with
      | nil => simp [checkTailParams] at h
      | cons hp hps =>
        cases irs with
        | nil => simp [checkTailParams] at h
        | cons ir irs =>
          simp only [checkTailParams, Bool.and_eq_true] at h
          obtain ⟨h1, h2, h3⟩ := ih h.2
          exact ⟨by simp only [List.length_cons, h1],
            by simp only [List.length_cons, h2],
            by simp only [List.length_cons, h3]⟩

theorem checkTailParams_getElem {cm sm : VarMap} {ps : List MonoVar}
    {as : List MonoAtom} {hps irs : List VReg}
    (h : checkTailParams cm sm ps as hps irs = true) :
    ∀ (i : Nat) {p : MonoVar} {a : MonoAtom} {hp ir : VReg},
      ps[i]? = some p → as[i]? = some a → hps[i]? = some hp → irs[i]? = some ir →
      sm.lookup? p = some (.reg hp) ∧ ValueRel cm a (.reg ir) := by
  induction ps generalizing as hps irs with
  | nil =>
    intro i p a hp ir hpi _ _ _
    simp at hpi
  | cons q ps ih =>
    cases as with
    | nil =>
      intro i p a hp ir _ hai _ _
      simp at hai
    | cons b as =>
      cases hps with
      | nil =>
        intro i p a hp ir _ _ hpi _
        simp at hpi
      | cons hq hps =>
        cases irs with
        | nil =>
          intro i p a hp ir _ _ _ hii
          simp at hii
        | cons iq irs =>
          intro i p a hp ir hpi hai hphi hii
          simp only [checkTailParams, Bool.and_eq_true] at h
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hpi hai hphi hii
            subst hpi
            subst hai
            subst hphi
            subst hii
            cases hl : sm.lookup? q with
            | none => simp [hl] at h
            | some rep =>
              cases rep with
              | reg hr =>
                simp [hl] at h
                exact ⟨by rw [h.1.1], h.1.2⟩
              | constScalar a2 => simp [hl] at h
              | constNat a2 => simp [hl] at h
              | boolReg _ => simp [hl] at h
              | erased => simp [hl] at h
              | joinedStep _ _ => simp [hl] at h
              | joinedPair _ _ _ => simp [hl] at h
              | ctorTag a2 a3 => simp [hl] at h
          | succ i =>
            simp only [List.getElem?_cons_succ] at hpi hai hphi hii
            exact ih h.2 i hpi hai hphi hii

/-- A tail jump's arguments evaluate and bind in the callee entry environment. -/
theorem tail_exists_aux {cm sm : VarMap} {env : MonoEnv} {st : IRState}
    (hm : ∀ p ∈ cm, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v) :
    ∀ (ps : List MonoVar) (as : List MonoAtom) (hps irs : List VReg) (e0 : MonoEnv),
      checkTailParams cm sm ps as hps irs = true →
      ∃ xs e', evalAtoms env as = some xs ∧ bindAll e0 ps xs = some e' := by
  intro ps
  induction ps with
  | nil =>
    intro as hps irs e0 hchk
    cases as with
    | nil =>
      cases hps with
      | nil =>
        cases irs with
        | nil => exact ⟨[], e0, rfl, rfl⟩
        | cons ir irs => simp [checkTailParams] at hchk
      | cons hp hps => simp [checkTailParams] at hchk
    | cons a as => simp [checkTailParams] at hchk
  | cons q ps ih =>
    intro as hps irs e0 hchk
    cases as with
    | nil => simp [checkTailParams] at hchk
    | cons a as =>
      cases hps with
      | nil => simp [checkTailParams] at hchk
      | cons hp hps =>
        cases irs with
        | nil => simp [checkTailParams] at hchk
        | cons ir irs =>
          simp only [checkTailParams, Bool.and_eq_true] at hchk
          obtain ⟨v, hv, _⟩ := value_sound hm (of_decide_eq_true hchk.1.2)
          obtain ⟨xs, e', hatoms, hbind⟩ := ih as hps irs (e0.bind q v) hchk.2
          exact ⟨v :: xs, e', by simp [evalAtoms, hv, hatoms], hbind⟩

theorem tail_exists {cm sm : VarMap} {env : MonoEnv} {st : IRState}
    {ps : List MonoVar} {as : List MonoAtom} {hps irs : List VReg}
    (hm : ∀ p ∈ cm, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    (hchk : checkTailParams cm sm ps as hps irs = true) :
    ∃ xs e', evalAtoms env as = some xs ∧
      bindAll MonoEnv.empty ps xs = some e' :=
  tail_exists_aux hm ps as hps irs MonoEnv.empty hchk

/-- After the IR jump binds the header parameters, the header map matches in the
    callee entry environment. -/
theorem tail_params_match {cm sm : VarMap} {env : MonoEnv} {st st' : IRState}
    {ps : List MonoVar} {as : List MonoAtom} {xs : List MonoVal} {e' : MonoEnv}
    {hdrP irA : Array VReg}
    (hm : ∀ p ∈ cm, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    (hn : ps.Nodup) (hu : checkUnique sm = true)
    (hchk : checkTailParams cm sm ps as hdrP.toList irA.toList = true)
    (hatoms : evalAtoms env as = some xs)
    (hbind : bindAll MonoEnv.empty ps xs = some e')
    (huns : ∀ p ∈ sm, p.1 ∈ ps)
    (hst' : st' = LowerProofs.bindBlockParams hdrP irA st)
    (hNoDupHdr : listNoDup hdrP.toList = true)
    (hLenA : hdrP.size = irA.size) :
    ∀ q ∈ sm, ∃ v, e'.vars q.1 = some v ∧ q.2.Matches st' v := by
  intro q hq
  obtain ⟨i, hi, hqi⟩ := List.mem_iff_getElem.mp (huns q hq)
  have hlen := checkTailParams_length hchk
  have hpsget : ps[i]? = some q.1 := List.getElem?_eq_some_iff.mpr ⟨hi, hqi⟩
  have hi_lt : i < ps.length := hi
  have hxslen : xs.length = as.length := evalAtoms_length hatoms
  have hi_as : i < as.length := hlen.1 ▸ hi_lt
  have hi_xs : i < xs.length := hxslen.symm ▸ hi_as
  have hi_hdr : i < hdrP.toList.length := hlen.2.1 ▸ hi_lt
  have hi_ir : i < irA.toList.length := hlen.2.2 ▸ hi_lt
  have hasget : as[i]? = some (as[i]'hi_as) :=
    List.getElem?_eq_some_iff.mpr ⟨hi_as, rfl⟩
  have hxsget : xs[i]? = some (xs[i]'hi_xs) :=
    List.getElem?_eq_some_iff.mpr ⟨hi_xs, rfl⟩
  have hpget : hdrP.toList[i]? = some (hdrP.toList[i]'hi_hdr) :=
    List.getElem?_eq_some_iff.mpr ⟨hi_hdr, rfl⟩
  have hirget : irA.toList[i]? = some (irA.toList[i]'hi_ir) :=
    List.getElem?_eq_some_iff.mpr ⟨hi_ir, rfl⟩
  obtain ⟨hlk, hrel⟩ := checkTailParams_getElem hchk i hpsget hasget hpget hirget
  have hqlookup := lookup_eq_of_mem hu hq
  have hqrep : q.2 = .reg (hdrP.toList[i]'hi_hdr) :=
    Option.some.inj (hqlookup.symm.trans hlk)
  obtain ⟨v2, hv2, hmatchir⟩ := value_sound hm hrel
  have hv2eq : v2 = xs[i]'hi_xs :=
    Option.some.inj (hv2.symm.trans (evalAtoms_getElem hatoms i hasget hxsget))
  have hscalar : ∃ s, xs[i]'hi_xs = .scalar s ∧
      st.vregs (irA.toList[i]'hi_ir) = s := by
    cases v2 with
    | scalar s => exact ⟨s, hv2eq.symm, hmatchir⟩
    | nat a => simp [VarRep.Matches] at hmatchir
    | ctor a a2 => simp [VarRep.Matches] at hmatchir
    | erased => simp [VarRep.Matches] at hmatchir
  obtain ⟨s, hsx, hsir⟩ := hscalar
  refine ⟨xs[i]'hi_xs, ?_, ?_⟩
  · have hbindv := bindAll_getElem hn hbind i hpsget hxsget
    exact hbindv
  · rw [hqrep, hst', hsx]
    have hbindlookup := (ProgramRefinement.bindBlockParams_lookup st hdrP irA
      hLenA hNoDupHdr).1 i hi_hdr
    exact hbindlookup.trans hsir

/-- Positional live bindings and source-only erased bindings for a recursive edge. -/
def checkLoopParams (cm sm : VarMap) (ps : List MonoVar) (args : List MonoAtom)
    (hps irs : List VReg) : Bool := Id.run do
  let some rs := LowerHelpers.Support.argumentReps cm args irs | return false
  let some bm := LowerHelpers.Support.bindReps [] ps rs | return false
  return decide (ps.length = args.length ∧ hps.length = irs.length ∧
    (∀ p ∈ ps, ∃ q ∈ sm, q.1 = p) ∧
    ∀ q ∈ sm, (q.2 = .erased ∧ bm.lookup? q.1 = some .erased) ∨
      ∃ i ∈ List.range hps.length, ∃ hp ∈ hps, ∃ ir ∈ irs,
        hps[i]? = some hp ∧ irs[i]? = some ir ∧
        q.2 = .reg hp ∧ bm.lookup? q.1 = some (.reg ir))

/-- Rebind only live representations, retaining erased source positions. -/
def loopReps : List VarRep → List VReg → Option (List VarRep)
  | [], [] => some []
  | .erased :: rs, hs => (loopReps rs hs).map (.erased :: ·)
  | .reg _ :: rs, h :: hs => (loopReps rs hs).map (.reg h :: ·)
  | _, _ => none

/-- Replay and the independent checker share the erased-aware parameter binder. -/
def loopParams? (cm : VarMap) (ps : List MonoVar) (args : List MonoAtom)
    (hps irs : List VReg) : Option VarMap := do
  let rs ← LowerHelpers.Support.argumentReps cm args irs
  let hs ← loopReps rs hps
  let sm ← LowerHelpers.Support.bindReps [] ps hs
  let sm := sm.reverse
  if checkLoopParams cm sm ps args hps irs then some sm else none

theorem argumentReps_live_length {cm : VarMap} {args irs rs}
    (h : LowerHelpers.Support.argumentReps cm args irs = some rs) :
    (rs.filter (fun r => r != .erased)).length = irs.length := by
  induction args generalizing irs rs with
  | nil =>
    cases irs
    · cases h
      rfl
    · contradiction
  | cons a args ih =>
    simp only [LowerHelpers.Support.argumentReps] at h
    split at h
    · obtain ⟨rs', hr, rfl⟩ := Option.map_eq_some_iff.mp h
      simpa using ih hr
    · split at h
      next ir irs =>
        split at h
        · obtain ⟨rs', hr, rfl⟩ := Option.map_eq_some_iff.mp h
          simpa using congrArg Nat.succ (ih hr)
        · contradiction
      next => contradiction

theorem checkLoopParams_live_length {cm sm ps args hps irs}
    (h : checkLoopParams cm sm ps args hps irs = true) :
    hps.length = irs.length ∧ ∀ rs, LowerHelpers.Support.argumentReps cm args irs = some rs →
      (rs.filter (fun r => r != .erased)).length = hps.length := by
  unfold checkLoopParams at h
  dsimp only [Id.run, Bind.bind, Pure.pure] at h
  split at h
  all_goals try contradiction
  split at h
  all_goals try contradiction
  have hlen := (of_decide_eq_true h).2.1
  exact ⟨hlen, fun rs hr => (argumentReps_live_length hr).trans hlen.symm⟩

theorem checkLoopParams_erased_preserved {cm sm ps args hps irs}
    (h : checkLoopParams cm sm ps args hps irs = true) :
    ∀ rs bm, LowerHelpers.Support.argumentReps cm args irs = some rs →
      LowerHelpers.Support.bindReps [] ps rs = some bm →
      (∀ q ∈ sm, q.2 = .erased ↔ bm.lookup? q.1 = some .erased) ∧
      (∀ p ∈ ps, bm.lookup? p = some .erased → (p, .erased) ∈ sm) := by
  intro rs bm hr hb
  simp only [checkLoopParams, hr, hb] at h
  have hh := of_decide_eq_true h
  have heq : ∀ q ∈ sm, q.2 = .erased ↔ bm.lookup? q.1 = some .erased := by
    intro q hq
    rcases hh.2.2.2 q hq with ⟨he, hl⟩ | ⟨i, _, hp, _, ir, _, _, _, he, hl⟩
    · simp [he, hl]
    · simp [he, hl]
  refine ⟨heq, ?_⟩
  intro p hp hl
  obtain ⟨q, hq, hk⟩ := hh.2.2.1 p hp
  have hv := (heq q hq).mpr (by simpa only [hk] using hl)
  have hpair : q = (p, .erased) := Prod.ext hk hv
  exact hpair ▸ hq

theorem checkLoopParams_sound {cm sm : VarMap} {env : MonoEnv} {st : IRState}
    {ps args} {hps irs : Array VReg}
    (hm : ∀ p ∈ cm, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    (h : checkLoopParams cm sm ps args hps.toList irs.toList = true)
    (hn : listNoDup hps.toList = true) :
    ∃ xs e', evalAtoms env args = some xs ∧ bindAll MonoEnv.empty ps xs = some e' ∧
      ∀ q ∈ sm, ∃ v, e'.vars q.1 = some v ∧
        q.2.Matches (LowerProofs.bindBlockParams hps irs st) v := by
  unfold checkLoopParams at h
  dsimp only [Id.run, Bind.bind, Pure.pure] at h
  split at h
  all_goals try contradiction
  rename_i rs hr
  split at h
  all_goals try contradiction
  rename_i bm hb
  have hh := of_decide_eq_true h
  have heval := LowerHelpers.Support.arguments_sound hm hr
  have hbind := LowerHelpers.Support.bind_source st hb
  change bindAll MonoEnv.empty ps _ = some _ at hbind
  refine ⟨_, _, heval, hbind, ?_⟩
  intro q hq
  rcases hh.2.2.2 q hq with ⟨he, hl⟩ | ⟨i, _, hp, _, ir, _, hhp, hir, he, hl⟩
  · refine ⟨.erased, ?_, ?_⟩
    · simp [LowerHelpers.Support.symbolicEnv, hl, LowerHelpers.Support.value]
    · simp [he, VarRep.Matches]
  · refine ⟨.scalar (st.vregs ir), ?_, ?_⟩
    · simp [LowerHelpers.Support.symbolicEnv, hl, LowerHelpers.Support.value, LowerHelpers.Support.word]
    · rw [he]
      obtain ⟨hi, hpi⟩ := List.getElem?_eq_some_iff.mp hhp
      obtain ⟨_, hii⟩ := List.getElem?_eq_some_iff.mp hir
      have hlen : hps.size = irs.size := by simpa using hh.2.1
      have hv := (ProgramRefinement.bindBlockParams_lookup st hps irs hlen hn).1 i hi
      simpa only [VarRep.Matches, hpi, hii] using hv

/-- View of the first value binding after an outlined recursive preheader. -/
def headerView (n s : LowerNode) (dst : MonoVar) : LowerNode :=
  { n with
    irLoc := { s.irLoc with stmtIdx := 0 }
    varMap := s.varMap.filter (fun q => q.1 != dst)
    kont := s.kont
    rule := .val }

/-- The preheader consumes no source step. Its first value binding supplies that step. -/
def checkRecursiveHeader (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .inline && match n.srcCode, n.succs with
  | .letBind dst _ _, [j] => Id.run do
    let some s := ctx.cert.nodes[j]? | return false
    let some f := n.irLoc.func? ctx.target | return false
    let some blk := findBlock? f.blocks.toList n.irLoc.blockId | return false
    let some hdr := findBlock? f.blocks.toList s.irLoc.blockId | return false
    let .jmp tgt irs := blk.term | return false
    let v := headerView n s dst
    return decide (n.jpMap = [] ∧ n.kont = .direct n.kont.site ∧ s.kont.site = n.kont.site ∧
      s.irLoc.helperLabel? = n.irLoc.helperLabel? ∧ n.irLoc.stmtIdx = blk.stmts.size ∧
      tgt = s.irLoc.blockId ∧ listNoDup hdr.params.toList = true ∧
      (n.varMap.map Prod.fst).Nodup ∧
      (∀ q ∈ v.varMap, q.1 ∈ n.varMap.map Prod.fst)) &&
      checkLoopParams n.varMap v.varMap (n.varMap.map Prod.fst)
        (n.varMap.map (fun q => MonoAtom.var q.1)) hdr.params.toList irs.toList &&
      checkValue ctx v
  | _, _ => false

theorem header_values {cm sm : VarMap} {env : MonoEnv} {st : IRState} {hps irs : Array VReg}
    (hm : ∀ p ∈ cm, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    (hc : checkLoopParams cm sm (cm.map Prod.fst)
      (cm.map (fun q => MonoAtom.var q.1)) hps.toList irs.toList = true)
    (hn : listNoDup hps.toList = true) (hp : (cm.map Prod.fst).Nodup)
    (hs : ∀ q ∈ sm, q.1 ∈ cm.map Prod.fst) :
    ∀ q ∈ sm, ∃ v, env.vars q.1 = some v ∧
      q.2.Matches (LowerProofs.bindBlockParams hps irs st) v := by
  obtain ⟨xs, e', ha, hb, hv⟩ := checkLoopParams_sound hm hc hn
  intro q hq
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (hs q hq)
  have hpg : (cm.map Prod.fst)[i]? = some q.1 := List.getElem?_eq_some_iff.mpr ⟨hi, he⟩
  have hag : (cm.map (fun q => MonoAtom.var q.1))[i]? = some (.var q.1) := by
    simpa only [List.getElem?_map, Option.map_eq_some_iff] using
      (show ∃ a, cm[i]? = some a ∧ MonoAtom.var a.1 = .var q.1 from by
        obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp
          (show (cm[i]?).map Prod.fst = some q.1 by simpa using hpg)
        exact ⟨a, ha, congrArg MonoAtom.var he⟩)
  have hlen := evalAtoms_length ha
  have hxi : i < xs.length := by simpa [hlen] using hi
  have hxg : xs[i]? = some xs[i] := List.getElem?_eq_some_iff.mpr ⟨hxi, rfl⟩
  obtain ⟨v, hev, hmv⟩ := hv q hq
  have hev' := bindAll_getElem hp hb i hpg hxg
  cases Option.some.inj (hev.symm.trans hev')
  exact ⟨_, evalAtoms_getElem ha i hag hxg, hmv⟩

theorem checkRecursiveHeader_sound : RuleSound checkRecursiveHeader := by
  intro ctx n h
  obtain ⟨_, h⟩ := Bool.and_eq_true_iff.mp h
  split at h
  next dst rhs body j hcode hsucc =>
    dsimp only [Id.run, Bind.bind, Pure.pure] at h
    split at h
    all_goals try contradiction
    rename_i s hs
    split at h
    all_goals try contradiction
    rename_i f hf
    split at h
    all_goals try contradiction
    rename_i blk hb
    split at h
    all_goals try contradiction
    rename_i hdr hh
    split at h
    all_goals try contradiction
    rename_i tgt irs ht
    obtain ⟨hpre, hval⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hshape, hparams⟩ := Bool.and_eq_true_iff.mp hpre
    obtain ⟨hjp, hmode, hsite, hlabel, hidx, htarget, hn, hp, hkeys⟩ := of_decide_eq_true hshape
    intro ks x ms ic cs hr
    obtain ⟨code, env, k, mc, he, hc, hk, hd, hfunc, hbid,
      ⟨blk0, hb0, hstmts⟩, hm, hen, hsp, hro, hv, hj⟩ := hr
    have hff : ic.func = f := Option.some.inj (hfunc.symm.trans hf)
    have hbb : blk0 = blk := by
      apply Option.some.inj
      rw [hff, hbid] at hb0
      exact hb0.symm.trans hb
    subst blk0
    have hempty : ic.stmts = [] := by simp [hstmts, hidx]
    have hh' : findBlock? ic.func.blocks.toList tgt = some hdr := by
      rw [hff, htarget]
      exact hh
    have hlen := (checkLoopParams_live_length hparams).1
    have hsize : hdr.params.size = irs.size := by simpa using hlen
    let out := { ic with
      bid := tgt
      stmts := hdr.stmts.toList
      st := LowerProofs.bindBlockParams hdr.params irs ic.st }
    have hjump : IRSegs ctx.target ic out := IRSegs.single
      (.jump hempty hb0 (by simp [ht, evalIRTerm]) hh' (by simpa using hsize.symm))
    have hv' := header_values hv hparams hn hp hkeys
    have hr' : StateRel ctx (headerView n s dst) ks x ms out cs := by
      refine ⟨code, env, k, mc, he, hc, ?_, hd, ?_, ?_, ⟨hdr, hh', ?_⟩,
        ?_, hen, ?_, ?_, hv', ?_⟩
      · apply KontRel.start hsite
        rw [← hmode]
        exact hk.transport (.of_segs hjump)
      · simpa [headerView, IRLoc.func?, hlabel] using hfunc
      · exact htarget
      · simp [headerView, out]
      · simpa [out, LowerProofs.bindBlockParams] using hm
      · simpa [out, LowerProofs.bindBlockParams] using hsp
      · simpa [out, LowerProofs.bindBlockParams] using hro
      · rw [show (headerView n s dst).jpMap = [] from hjp]
        exact JpEnvRel.nil _ _ _
    obtain ⟨ha, hb⟩ := checkValue_sound ctx _ hval ks x ms out cs hr'
    constructor
    · intro y hy
      obtain ⟨ic', z, hz, hret, hobs⟩ := ha y hy
      exact ⟨ic', z, hjump.trans hz, hret, hobs⟩
    · intro c e k m hm
      obtain ⟨j', hj', n', ks', ic', cs', hn', hseg, hrel⟩ := hb c e k m hm
      exact ⟨j', hj', n', ks', ic', cs', hn', (StackSegs.of_segs hjump cs).trans hseg, hrel⟩
  next => contradiction

/-- Fuse an argument-free IR jump with the next source value binding. -/
def jumpValueView (n : LowerNode) (tgt : BlockId) : LowerNode :=
  { n with irLoc := ⟨n.irLoc.helperLabel?, tgt, 0⟩, rule := .val }

def checkJumpValue (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .inline && match n.srcCode with
  | .letBind _ _ _ => Id.run do
    let some f := n.irLoc.func? ctx.target | return false
    let some blk := findBlock? f.blocks.toList n.irLoc.blockId | return false
    let .jmp tgt args := blk.term | return false
    let some hdr := findBlock? f.blocks.toList tgt | return false
    return decide (n.irLoc.stmtIdx = blk.stmts.size ∧ args = #[] ∧ hdr.params = #[]) &&
      checkValue ctx (jumpValueView n tgt)
  | _ => false

theorem checkJumpValue_sound : RuleSound checkJumpValue := by
  intro ctx n h
  obtain ⟨_, h⟩ := Bool.and_eq_true_iff.mp h
  split at h
  next dst rhs body hcode =>
    dsimp only [Id.run, Bind.bind, Pure.pure] at h
    split at h
    all_goals try contradiction
    rename_i f hf
    split at h
    all_goals try contradiction
    rename_i blk hb
    split at h
    all_goals try contradiction
    rename_i tgt args ht
    split at h
    all_goals try contradiction
    rename_i hdr hh
    obtain ⟨hshape, hval⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hidx, hargs, hparams⟩ := of_decide_eq_true hshape
    subst args
    intro ks x ms ic cs hr
    obtain ⟨code, env, k, mc, he, hc, hk, hd, hfunc, hbid,
      ⟨blk0, hb0, hstmts⟩, hm, hen, hsp, hro, hv, hj⟩ := hr
    have hff : ic.func = f := Option.some.inj (hfunc.symm.trans hf)
    have hbb : blk0 = blk := by
      apply Option.some.inj
      rw [hff, hbid] at hb0
      exact hb0.symm.trans hb
    subst blk0
    have hempty : ic.stmts = [] := by simp [hstmts, hidx]
    have hh' : findBlock? ic.func.blocks.toList tgt = some hdr := by
      rw [hff]
      exact hh
    let out := { ic with bid := tgt, stmts := hdr.stmts.toList }
    have hjump : IRSegs ctx.target ic out := by
      have hs := IRStep.jump (p := ctx.target) (args := #[]) hempty hb0
        (by simp [ht, evalIRTerm]) hh' (by simp [hparams])
      simpa [hparams, bindBlockParams_empty, out] using IRSegs.single hs
    have hr' : StateRel ctx (jumpValueView n tgt) ks x ms out cs := by
      refine ⟨code, env, k, mc, he, hc, ?_, hd, hfunc, rfl, ⟨hdr, hh', rfl⟩,
        hm, hen, hsp, hro, hv, hj⟩
      exact hk.transport (.of_segs hjump)
    obtain ⟨ha, hb⟩ := checkValue_sound ctx _ hval ks x ms out cs hr'
    constructor
    · intro y hy
      obtain ⟨ic', z, hz, hret, hobs⟩ := ha y hy
      exact ⟨ic', z, hjump.trans hz, hret, hobs⟩
    · intro c e k m hm
      obtain ⟨j', hj', n', ks', ic', cs', hn', hseg, hrel⟩ := hb c e k m hm
      exact ⟨j', hj', n', ks', ic', cs', hn', (StackSegs.of_segs hjump cs).trans hseg, hrel⟩
  next => contradiction

def checkInlineLoopEntryWith (cap : LowerCtx → LowerNode → LowerNode → VarRep → Bool)
    (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .inline && match n.srcCode, n.succs with
  | .letBind dst (.app fn args) cont, [j] => Id.run do
    let some decl := findDecl ctx.source fn | return false
    let some s := ctx.cert.nodes[j]? | return false
    let .loop (some (jr, retDst)) _ := s.kont | return false
    let some t := ctx.cert.nodes[jr]? | return false
    let some f := n.irLoc.func? ctx.target | return false
    let some blk := findBlock? f.blocks.toList n.irLoc.blockId | return false
    let some hdr := findBlock? f.blocks.toList s.irLoc.blockId | return false
    let .jmp tgt irArgs := blk.term | return false
    return decide (
      retDst = dst ∧ t.srcCode = cont ∧ t.jpMap = [] ∧ Flow n t ∧
      (∀ p ∈ t.varMap, p.1 ≠ dst → p ∈ n.varMap ∧ cap ctx n t p.2 = true) ∧
      s.srcCode = decl.body ∧
      s.jpMap = [] ∧ s.callDepth? = n.callDepth? ∧ decl.params.Nodup ∧
      (∀ p ∈ s.varMap, p.1 ∈ decl.params) ∧
      s.irLoc.helperLabel? = n.irLoc.helperLabel? ∧
      n.irLoc.stmtIdx = blk.stmts.size ∧ s.irLoc.stmtIdx = 0 ∧ tgt = s.irLoc.blockId ∧
      irArgs.size = hdr.params.size ∧ listNoDup hdr.params.toList = true ∧
      checkUnique s.varMap = true ∧
      checkLoopParams n.varMap s.varMap decl.params args hdr.params.toList irArgs.toList = true)
  | _, _ => false

def checkInlineLoopEntry (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkInlineLoopEntryWith (fun ctx n _ => saved ctx n) ctx n

theorem checkInlineLoopEntry_sound : RuleSound checkInlineLoopEntry := by
  intro ctx n h
  simp only [checkInlineLoopEntry, checkInlineLoopEntryWith, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  next dst fn args cont j hcode hsucc =>
    dsimp only [Id.run, Bind.bind, Pure.pure] at h
    split at h
    all_goals try contradiction
    rename_i decl hdecl
    split at h
    all_goals try contradiction
    rename_i s hnodeS
    split at h
    all_goals try contradiction
    rename_i jr retDst ds hmode
    split at h
    all_goals try contradiction
    rename_i t ht
    split at h
    all_goals try contradiction
    rename_i f hfunc
    split at h
    all_goals try contradiction
    rename_i blk hblk
    split at h
    all_goals try contradiction
    rename_i hdrBlk hblk2
    split at h
    all_goals try contradiction
    rename_i tgt irArgs hterm
    obtain ⟨rfl, hcont, htjp, hflow, hsave, hsrc, hjpS, hdepthS, hnodupP, huns,
      hslabel, hstmtidx, hs0, htgt, hsize, hnodupHdr, huniqS, htailparams⟩ := of_decide_eq_true h
    intro ks x ms ic cs hrel
    obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb,
      ⟨blk0, hblk0, hstmts⟩, hmem2, henv, hsp, hro, hv, hjp2⟩ := hrel
    subst ms
    rw [hc, hcode]
    have hfjk : ic.func = f := Option.some.inj (hf.symm.trans hfunc)
    have hblkf : findBlock? f.blocks.toList n.irLoc.blockId = some blk0 := by
      rw [← hfjk, ← hb]
      exact hblk0
    cases Option.some.inj (hblk.symm.trans hblkf)
    have hstmts0 : ic.stmts = [] := by
      rw [hstmts, hstmtidx]
      simp
    refine ⟨?_, ?_⟩
    · intro y hstep
      cases hstep
    · intro code' env' k' mc' hstep
      obtain ⟨xs, e', hatoms, hbind, hmatch⟩ := checkLoopParams_sound hv htailparams hnodupHdr
      have hcall := evalApp_call (ro := ctx.rodata) (mc := mc) hdecl hatoms hbind
      have hLenEq : hdrBlk.params.size = irArgs.size := hsize.symm
      have htarget : findBlock? ic.func.blocks.toList tgt = some hdrBlk := by
        rw [htgt, hfjk]
        exact hblk2
      cases hstep with
      | letVal heval => cases hcall.symm.trans heval
      | letCall heval =>
        cases hcall.symm.trans heval
        have hjump := IRStep.jump (p := ctx.target) (c := ic) (blk := blk) (tb := hdrBlk)
          (tgt := tgt) (args := irArgs) hstmts0 hblk0
          (by simp [hterm, evalIRTerm]) htarget (by simp [hsize])
        refine ⟨j, by simp [hsucc], s, ks, _, cs, hnodeS,
          StackSegs.of_segs (IRSegs.single hjump) cs, ?_⟩
        refine ⟨_, _, _, _, rfl, hsrc.symm, ?_, ?_, ?_, ?_, ⟨hdrBlk, htarget, ?_⟩,
          ?_, henv, ?_, ?_, ?_, ?_⟩
        · rw [hmode]
          apply KontRel.lift
          apply KontRel.transport (b := _) ?_ (.of_segs (IRSegs.single hjump))
          refine .inline ht hcont htjp (hflow.depth hd) ?_ (hflow.move hk)
          intro p hp hpd
          obtain ⟨hp', hsafe⟩ := hsave p hp hpd
          obtain ⟨v, he, hm⟩ := hv p hp'
          exact ⟨v, he, saved_sound hsafe hm hf hb ⟨blk, hblk0, hstmts⟩⟩
        · intro d hs
          exact hd d (hdepthS.symm.trans hs)
        · show s.irLoc.func? ctx.target = some ic.func
          unfold IRLoc.func?
          rw [hslabel]
          exact hf
        · exact htgt
        · rw [hs0, List.drop_zero]
        · have he := (ProgramRefinement.bindBlockParams_lookup ic.st hdrBlk.params irArgs
            hLenEq hnodupHdr).2.2.1
          change ProgramRefinement.MemAgreeOutside _ _
            (LowerProofs.bindBlockParams hdrBlk.params irArgs ic.st).mem
          rw [he]
          exact hmem2
        · have he := (ProgramRefinement.bindBlockParams_lookup ic.st hdrBlk.params irArgs
            hLenEq hnodupHdr).2.2.2.1
          change (LowerProofs.bindBlockParams hdrBlk.params irArgs ic.st).stackPtr = _
          rw [he]
          exact hsp
        · change (LowerProofs.bindBlockParams hdrBlk.params irArgs ic.st).rodataBytes = _
          simpa [LowerProofs.bindBlockParams] using hro
        · exact hmatch
        · rw [hjpS]
          exact JpEnvRel.nil _ _ _
  next => contradiction

/-- Inline calls and outlined recursive preheaders share the inline rule tag. -/
def checkInline (ctx : LowerCtx) (n : LowerNode) : Bool :=
  (n.rule == .inline && checkInlineBody ctx n) ||
    (checkRecursiveHeader ctx n || checkInlineLoopEntry ctx n) || checkJumpValue ctx n

theorem checkInline_sound : RuleSound checkInline := by
  intro ctx n h
  obtain h | h := Bool.or_eq_true_iff.mp h
  · obtain h | h := Bool.or_eq_true_iff.mp h
    · exact checkInlineBody_sound ctx n (Bool.and_eq_true_iff.mp h).2
    · obtain h | h := Bool.or_eq_true_iff.mp h
      · exact checkRecursiveHeader_sound ctx n h
      · exact checkInlineLoopEntry_sound ctx n h
  · exact checkJumpValue_sound ctx n h

def checkTailCall (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .inline && match n.srcCode, n.succs, n.kont with
  | .letBind dst (.app fn args) cont, [j], .loop i ds => Id.run do
    let some decl := findDecl ctx.source fn | return false
    let some s := ctx.cert.nodes[j]? | return false
    let some f := n.irLoc.func? ctx.target | return false
    let some blk := findBlock? f.blocks.toList n.irLoc.blockId | return false
    let some hdr := findBlock? f.blocks.toList s.irLoc.blockId | return false
    let .jmp tgt irArgs := blk.term | return false
    return decide (
      cont = .ret dst ∧ dst ∈ ds ∧ s.kont = .loop i ds ∧ s.srcCode = decl.body ∧
      s.jpMap = [] ∧ s.callDepth? = n.callDepth? ∧ decl.params.Nodup ∧
      (∀ p ∈ s.varMap, p.1 ∈ decl.params) ∧
      s.irLoc.helperLabel? = n.irLoc.helperLabel? ∧
      n.irLoc.stmtIdx = blk.stmts.size ∧ s.irLoc.stmtIdx = 0 ∧ tgt = s.irLoc.blockId ∧
      irArgs.size = hdr.params.size ∧ listNoDup hdr.params.toList = true ∧
      checkUnique s.varMap = true ∧
      checkLoopParams n.varMap s.varMap decl.params args hdr.params.toList irArgs.toList = true)
  | _, _, _ => false

theorem checkTailCall_sound : RuleSound checkTailCall := by
  intro ctx n h
  simp only [checkTailCall, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  next dst fn args cont j i ds hcode hsucc hmode =>
    dsimp only [Id.run, Bind.bind, Pure.pure] at h
    split at h
    all_goals try contradiction
    rename_i decl hdecl
    split at h
    all_goals try contradiction
    rename_i s hnodeS
    split at h
    all_goals try contradiction
    rename_i f hfunc
    split at h
    all_goals try contradiction
    rename_i blk hblk
    split at h
    all_goals try contradiction
    rename_i hdrBlk hblk2
    split at h
    all_goals try contradiction
    rename_i tgt irArgs hterm
    obtain ⟨hcont, hdst, hmode', hsrc, hjpS, hdepthS, hnodupP, huns,
      hslabel, hstmtidx, hs0, htgt, hsize, hnodupHdr, huniqS, htailparams⟩ := of_decide_eq_true h
    subst cont
    intro ks x ms ic cs hrel
    obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb,
      ⟨blk0, hblk0, hstmts⟩, hmem2, henv, hsp, hro, hv, hjp2⟩ := hrel
    rw [hmode] at hk
    subst ms
    rw [hc, hcode]
    have hfjk : ic.func = f := Option.some.inj (hf.symm.trans hfunc)
    have hblkf : findBlock? f.blocks.toList n.irLoc.blockId = some blk0 := by
      rw [← hfjk, ← hb]
      exact hblk0
    cases Option.some.inj (hblk.symm.trans hblkf)
    have hstmts0 : ic.stmts = [] := by
      rw [hstmts, hstmtidx]
      simp
    refine ⟨?_, ?_⟩
    · intro y hstep
      cases hstep
    · intro code' env' k' mc' hstep
      obtain ⟨xs, e', hatoms, hbind, hmatch⟩ := checkLoopParams_sound hv htailparams hnodupHdr
      have hcall := evalApp_call (ro := ctx.rodata) (mc := mc) hdecl hatoms hbind
      have hLenEq : hdrBlk.params.size = irArgs.size := hsize.symm
      have htarget : findBlock? ic.func.blocks.toList tgt = some hdrBlk := by
        rw [htgt, hfjk]
        exact hblk2
      cases hstep with
      | letVal heval => cases hcall.symm.trans heval
      | letCall heval =>
        cases hcall.symm.trans heval
        have hjump := IRStep.jump (p := ctx.target) (c := ic) (blk := blk) (tb := hdrBlk)
          (tgt := tgt) (args := irArgs) hstmts0 hblk0
          (by simp [hterm, evalIRTerm]) htarget (by simp [hsize])
        refine ⟨j, by simp [hsucc], s, ks, _, cs, hnodeS,
          StackSegs.of_segs (IRSegs.single hjump) cs, ?_⟩
        refine ⟨_, _, _, _, rfl, hsrc.symm, ?_, ?_, ?_, ?_, ⟨hdrBlk, htarget, ?_⟩,
          ?_, henv, ?_, ?_, ?_, ?_⟩
        · rw [hmode']
          exact .tail hdst (hk.transport (.of_segs (IRSegs.single hjump)))
        · intro d hs
          exact hd d (hdepthS.symm.trans hs)
        · show s.irLoc.func? ctx.target = some ic.func
          unfold IRLoc.func?
          rw [hslabel]
          exact hf
        · exact htgt
        · rw [hs0, List.drop_zero]
        · have he := (ProgramRefinement.bindBlockParams_lookup ic.st hdrBlk.params irArgs
            hLenEq hnodupHdr).2.2.1
          change ProgramRefinement.MemAgreeOutside _ _
            (LowerProofs.bindBlockParams hdrBlk.params irArgs ic.st).mem
          rw [he]
          exact hmem2
        · have he := (ProgramRefinement.bindBlockParams_lookup ic.st hdrBlk.params irArgs
            hLenEq hnodupHdr).2.2.2.1
          change (LowerProofs.bindBlockParams hdrBlk.params irArgs ic.st).stackPtr = _
          rw [he]
          exact hsp
        · change (LowerProofs.bindBlockParams hdrBlk.params irArgs ic.st).rodataBytes = _
          simpa [LowerProofs.bindBlockParams] using hro
        · exact hmatch
        · rw [hjpS]
          exact JpEnvRel.nil _ _ _
  next => contradiction

def checkUnwind (ctx : LowerCtx) (n : LowerNode) (ds : List MonoVar) : Bool :=
  match n.srcCode with
  | .ret v => ds.all fun d => n.succs.any fun j =>
    ctx.cert.nodes[j]?.toList.any fun t =>
      decide (t.srcCode = .ret d ∧ t.kont = n.kont ∧ t.irLoc = n.irLoc ∧
        t.callDepth? = n.callDepth? ∧ t.jpMap = [] ∧
        ∀ p ∈ t.varMap, p.1 = d ∧ (v, p.2) ∈ n.varMap)
  | _ => false

theorem unwind_sound {ctx : LowerCtx} {n : LowerNode} {i : InlineSite} {ds : List MonoVar}
    (hm : n.kont = .loop i ds) (hu : checkUnwind ctx n ds = true)
    (base : NodeSimulation ctx {n with kont := .direct i}) : NodeSimulation ctx n := by
  intro ks x ms ic cs hr
  obtain ⟨code, env, k, mc, he, hc, hk, hd,
    hf, hb, hl, hmem, hen, hsp, hro, hv, hjp⟩ := hr
  rw [hm] at hk
  cases hk with
  | lift h =>
    exact base ks x ms ic cs
      ⟨code, env, k, mc, he, hc, h, hd, hf, hb, hl, hmem, hen, hsp, hro, hv, hjp⟩
  | @tail _ _ dst e0 k _ _ _ hdmem h =>
    simp only [checkUnwind] at hu
    split at hu
    next v hvcode =>
      simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hu
      obtain ⟨j, hj, t, ht, hs, htmode, hloc, htdep, htjp, hav⟩ := hu dst hdmem
      have ht : ctx.cert.nodes[j]? = some t := by simpa using ht
      subst ms
      rw [hc, hvcode]
      refine ⟨?_, ?_⟩
      · intro y hstep
        cases hstep
      · intro code' env' k' mc' hstep
        cases hstep with
        | retFrame hx =>
          refine ⟨j, hj, t, ks, ic, cs, ht, .refl _, ?_⟩
          refine ⟨_, _, _, _, rfl, hs.symm, ?_, ?_, ?_, ?_, ?_,
            hmem, hen, hsp, hro, ?_, ?_⟩
          · rw [htmode, hm]
            exact h
          · rw [htdep]
            exact hd
          · rw [hloc]
            exact hf
          · rw [hloc]
            exact hb
          · rw [hloc]
            exact hl
          · intro p hp
            obtain ⟨heq, hp'⟩ := hav p hp
            obtain ⟨y, hy, hmatch⟩ := hv _ hp'
            cases hy.symm.trans hx
            exact ⟨_, by simp [MonoEnv.bind, heq], hmatch⟩
          · rw [htjp]
            exact JpEnvRel.nil _ _ _
    next => contradiction

/-- A constructor return materializes its tag and joins the caller's two block parameters. -/
def checkJoinedStepReturn (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.kont, n.srcCode with
  | .direct (some (j, dst)), .ret v => Id.run do
    let some t := ctx.cert.nodes[j]? | return false
    let some (.ctorTag tag [.reg payload, .erased]) := n.varMap.lookup? v | return false
    let some rep := t.varMap.lookup? dst | return false
    let some f := n.irLoc.func? ctx.target | return false
    let some b := findBlock? f.blocks.toList n.irLoc.blockId | return false
    let [.constImm tr imm] := b.stmts.toList.drop n.irLoc.stmtIdx | return false
    let .jmp target args := b.term | return false
    let some tb := findBlock? f.blocks.toList target | return false
    let [tagReg, payloadReg] := tb.params.toList | return false
    return decide (j ∈ n.succs ∧ (tag = 0 ∨ tag = 1) ∧
      imm = (if tag = 0 then 0 else 1) ∧ tr ≠ payload ∧ tagReg ≠ payloadReg ∧
      args = #[tr, payload] ∧ tb.params = #[tagReg, payloadReg] ∧
      t.irLoc = ⟨n.irLoc.helperLabel?, target, 0⟩ ∧
      (rep = .joinedStep tagReg payloadReg ∨ rep = .ctorTag tag [.reg payloadReg, .erased]) ∧
      ∀ p ∈ t.varMap, p.1 = dst → p.2 = rep)
  | _, _ => false

/-- Executing the tag materialization and parallel join preserves the exact source constructor. -/
theorem joinedStep_match (st : IRState) (tag : Nat) (tr payload tagReg payloadReg : VReg)
    (htag : tag = 0 ∨ tag = 1) (hne : tr ≠ payload) (hregs : tagReg ≠ payloadReg)
    {v : MonoVal} (hm : (VarRep.ctorTag tag [.reg payload, .erased]).Matches st v) :
    (VarRep.joinedStep tagReg payloadReg).Matches
      (bindBlockParams #[tagReg, payloadReg] #[tr, payload]
        (st.setVReg tr (if tag = 0 then 0 else 1))) v := by
  cases v
  all_goals try contradiction
  next t fs =>
    obtain ⟨rfl, hfields⟩ := hm
    cases fs with
    | nil => contradiction
    | cons a fs =>
      cases fs with
      | nil => simp [VarRep.MatchesList] at hfields
      | cons b fs =>
        cases fs with
        | cons _ _ => simp [VarRep.MatchesList] at hfields
        | nil =>
          obtain ⟨ha, hb, _⟩ := hfields
          cases a
          all_goals try contradiction
          next w =>
            cases b
            all_goals try contradiction
            next =>
              change st.vregs payload = w at ha
              subst w
              rcases htag with rfl | rfl
              all_goals simp [VarRep.Matches, LowerProofs.bindBlockParams, bindParallelVals,
                IRState.setVReg, Ne.symm hne, hregs]

/-- The checked return edge establishes the static tag directly, independently of incoming agreement. -/
theorem joinedStep_const_match (st : IRState) (tag : Nat) (tr payload tagReg payloadReg : VReg)
    (hne : tr ≠ payload)
    {v : MonoVal} (hm : (VarRep.ctorTag tag [.reg payload, .erased]).Matches st v) :
    (VarRep.ctorTag tag [.reg payloadReg, .erased]).Matches
      (bindBlockParams #[tagReg, payloadReg] #[tr, payload]
        (st.setVReg tr (if tag = 0 then 0 else 1))) v := by
  cases v
  all_goals try contradiction
  next t fs =>
    obtain ⟨rfl, hfields⟩ := hm
    cases fs with
    | nil => contradiction
    | cons a fs =>
      cases fs with
      | nil => simp [VarRep.MatchesList] at hfields
      | cons b fs =>
        cases fs with
        | cons _ _ => simp [VarRep.MatchesList] at hfields
        | nil =>
          obtain ⟨ha, hb, _⟩ := hfields
          cases a
          all_goals try contradiction
          next w =>
            cases b
            all_goals try contradiction
            next =>
              change st.vregs payload = w at ha
              subst w
              simp [VarRep.Matches, VarRep.MatchesList, LowerProofs.bindBlockParams, bindParallelVals,
                IRState.setVReg, Ne.symm hne]

theorem checkJoinedStepReturn_sound : RuleSound checkJoinedStepReturn := by
  intro ctx n h
  unfold checkJoinedStepReturn at h
  split at h
  next j dst v hmode hcode =>
    dsimp only [Id.run, Bind.bind, Pure.pure] at h
    split at h
    all_goals try contradiction
    rename_i t ht
    split at h
    all_goals try contradiction
    rename_i tag payload hr
    split at h
    all_goals try contradiction
    rename_i rep hdstrep
    split at h
    all_goals try contradiction
    rename_i f hf0
    split at h
    all_goals try contradiction
    rename_i b hb0
    split at h
    all_goals try contradiction
    rename_i tr imm hss
    split at h
    all_goals try contradiction
    rename_i target args hterm
    split at h
    all_goals try contradiction
    rename_i tb htb
    split at h
    all_goals try contradiction
    rename_i tagReg payloadReg hps
    obtain ⟨hj, htag, rfl, hne, hregs, rfl, hparams, hloc, hrep, hdst⟩ := of_decide_eq_true h
    intro ks x ms ic cs hrel
    obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩,
      hmem, hen, hsp, hro, hv, hjp⟩ := hrel
    have hff : ic.func = f := Option.some.inj (hf.symm.trans hf0)
    have hbb : blk = b := by
      apply Option.some.inj
      rw [hff, hb] at hblk
      exact hblk.symm.trans hb0
    subst blk
    have hstmts' : ic.stmts = [.constImm tr (if tag = 0 then 0 else 1)] := hstmts.trans hss
    let mid := { ic with stmts := [], st := ic.st.setVReg tr (if tag = 0 then 0 else 1) }
    have hfirst : IRStep ctx.target ic mid := by
      exact IRStep.plain hstmts' rfl rfl
    have hfind : findBlock? ic.func.blocks.toList target = some tb := by
      rw [hff]
      exact htb
    let out : IRCursor :=
      { mid with
        bid := target
        stmts := tb.stmts.toList
        st := LowerProofs.bindBlockParams tb.params #[tr, payload] mid.st }
    have hsecond : IRStep ctx.target mid out := by
      apply IRStep.jump (c := mid) (blk := b) (tb := tb) (args := #[tr, payload]) rfl hblk
        (by simp [hterm, evalIRTerm]) hfind
      simp [hparams]
    have hseg : IRSegs ctx.target ic out := (IRSegs.single hfirst).trans (IRSegs.single hsecond)
    rw [hmode] at hk
    cases hk with
    | inline ht' hbody htjp hdepth hsave hrest =>
      cases Option.some.inj (ht.symm.trans ht')
      subst ms
      rw [hc, hcode]
      refine ⟨?_, ?_⟩
      · intro y hy
        cases hy
      · intro code' env' k' mc' hs
        cases hs with
        | retFrame hx =>
          refine ⟨j, hj, t, ks, out, cs, ht, StackSegs.of_segs hseg cs, ?_⟩
          refine ⟨_, _, _, _, rfl, hbody.symm, ?_, hdepth, ?_, ?_, ⟨tb, hfind, ?_⟩,
            ?_, hen, ?_, ?_, ?_, ?_⟩
          · exact hrest.transport (.of_segs hseg)
          · rw [hloc]
            exact hf
          · rw [hloc]
          · rw [hloc]
            rfl
          · simpa [out, mid, LowerProofs.bindBlockParams, bindParallelVals_mem, IRState.setVReg] using hmem
          · simpa [out, mid, LowerProofs.bindBlockParams,
              LowerProofs.bindParallelVals_stackPtr, IRState.setVReg] using hsp
          · simpa [out, mid, LowerProofs.bindBlockParams, bindParallelVals, IRState.setVReg, hparams] using hro
          · intro p hp
            by_cases he : p.1 = dst
            · obtain ⟨val, hval, hm⟩ := hv _ (lookup_mem hr)
              refine ⟨val, by simpa [MonoEnv.bind, he] using hx.symm.trans hval, ?_⟩
              rw [hdst p hp he]
              rcases hrep with rfl | rfl
              · simpa only [out, mid, hparams] using
                  joinedStep_match ic.st tag tr payload tagReg payloadReg htag hne hregs hm
              · simpa only [out, mid, hparams] using
                  joinedStep_const_match ic.st tag tr payload tagReg payloadReg hne hm
            · obtain ⟨val, hval, hm⟩ := hsave p hp he
              exact ⟨val, by simpa [MonoEnv.bind, he] using hval, hm out (.of_segs hseg)⟩
          · rw [htjp]
            exact JpEnvRel.nil _ _ _
  next => contradiction

def checkBase (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkJoinedStepReturn ctx n || checkDirect ctx n || LowerReturn.checkReturn ctx {n with rule := .ret} ||
    LowerHelpers.checkHelperReturn ctx {n with rule := .helperRet}

theorem checkBase_sound : RuleSound checkBase := by
  intro ctx n h
  simp only [checkBase, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact checkJoinedStepReturn_sound _ _ h
  · exact checkDirect_sound _ _ h
  · exact LowerReturn.checkReturn_sound _ {n with rule := .ret} h
  · exact LowerHelpers.checkHelperReturn_sound _ {n with rule := .helperRet} h

def checkInlineRet (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .inline && match n.kont with
  | .direct _ => checkJoinedStepReturn ctx n || checkDirect ctx n
  | .loop i ds => checkUnwind ctx n ds && checkBase ctx {n with kont := .direct i}

theorem checkInlineRet_sound : RuleSound checkInlineRet := by
  intro ctx n h
  obtain ⟨_, h⟩ := Bool.and_eq_true_iff.mp h
  split at h
  · obtain h | h := Bool.or_eq_true_iff.mp h
    · exact checkJoinedStepReturn_sound _ _ h
    · exact checkDirect_sound _ _ h
  next i ds he =>
    obtain ⟨hu, hb⟩ := Bool.and_eq_true_iff.mp h
    exact unwind_sound he hu (checkBase_sound _ _ hb)


/-- Recursive back edges keep the suspended inline site and hardware stack. -/
theorem checkInlineLoopBackEdge_sound : RuleSound checkTailCall := checkTailCall_sound

/-- Loop exits unwind trivial tail frames before resuming the caller. -/
theorem checkInlineLoopExit_sound : RuleSound checkInlineRet := checkInlineRet_sound

/-- A saved live capture survives any number of iterations and the eventual resume. -/
theorem inlineLoop_preserves_suspended_caller {ctx : LowerCtx} {n : LowerNode} {a b : IRCursor}
    {rep : VarRep} {v : MonoVal} (h : saved ctx n rep = true) (hm : rep.Matches a.st v)
    (hf : n.irLoc.func? ctx.target = some a.func) (hb : a.bid = n.irLoc.blockId)
    (hl : ∃ blk, findBlock? a.func.blocks.toList a.bid = some blk ∧
      a.stmts = blk.stmts.toList.drop n.irLoc.stmtIdx)
    (hr : InlineFuture ctx.target a b) : rep.Matches b.st v :=
  saved_sound h hm hf hb hl b hr

/-- The caller still executes a binding after its inlined helper returns. -/
def inlineCont : MonoCode := .letBind 3 (.atom (.var 1)) (.ret 3)
def inlineSource : MonoProgram :=
  ⟨`entry, [⟨`entry, [0], .letBind 1 (.app `helperId [.var 0]) inlineCont⟩,
    ⟨`helperId, [2], .ret 2⟩]⟩
def inlineNode0 : LowerNode :=
  { id := 0, srcCode := .letBind 1 (.app `helperId [.var 0]) inlineCont
    irLoc := ⟨none, 0, 0⟩, varMap := [(0, .reg 0)], jpMap := []
    callDepth? := some 0, rule := .inline, succs := [1] }
def inlineNode1 : LowerNode :=
  { id := 1, srcCode := .ret 2, irLoc := ⟨none, 0, 0⟩
    varMap := [(2, .reg 0)], jpMap := [], callDepth? := some 0
    rule := .inline, succs := [2], kont := .direct (some (2, 1)) }
def inlineNode2 : LowerNode :=
  { id := 2, srcCode := inlineCont, irLoc := ⟨none, 0, 0⟩
    varMap := [(1, .reg 0)], jpMap := [], callDepth? := some 0, rule := .val, succs := [3] }
def inlineNode3 : LowerNode :=
  { id := 3, srcCode := .ret 3, irLoc := ⟨none, 0, 1⟩
    varMap := [(3, .reg 2)], jpMap := [], callDepth? := some 0, rule := .ret, succs := [] }
def inlineBlk : Block :=
  { id := 0, stmts := #[.mov 2 0], term := .ret 2 }
def inlineTarget : Program :=
  { entry := { name := "inline", params := #[0], blocks := #[inlineBlk] }
    rodata := ByteArray.empty }
def inlineCtx : LowerCtx :=
  ⟨inlineSource, [], inlineTarget, ⟨#[inlineNode0, inlineNode1, inlineNode2, inlineNode3], 0, #[]⟩⟩
theorem inline_checked :
    checkMonoProgram inlineSource = true ∧ checkProgramCFG inlineTarget = true ∧
    checkNodeLinks inlineCtx = true ∧ checkInline inlineCtx inlineNode0 = true ∧
    checkInlineRet inlineCtx inlineNode1 = true ∧ checkValue inlineCtx inlineNode2 = true ∧
    LowerReturn.checkReturn inlineCtx inlineNode3 = true := by decide

theorem inline_simulations : ∀ n ∈ inlineCtx.cert.nodes.toList, NodeSimulation inlineCtx n := by
  intro n hn
  simp only [inlineCtx, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact checkInline_sound _ _ inline_checked.2.2.2.1
  · exact checkInlineRet_sound _ _ inline_checked.2.2.2.2.1
  · exact checkValue_sound _ _ inline_checked.2.2.2.2.2.1
  · exact LowerReturn.checkReturn_sound _ _ inline_checked.2.2.2.2.2.2

/-- Noop-style helper: construct Unit, then Except.ok Unit, before returning. -/
def multiBody : MonoCode :=
  .letBind 3 (.ctor 0 []) (.letBind 4 (.ctor 0 [.var 3]) (.ret 4))

def multiCont : MonoCode := .letBind 5 (.atom (.lit (.uint64 0))) (.ret 5)

def multiSource : MonoProgram :=
  ⟨`entry, [⟨`entry, [0], .letBind 1 (.app `noopRedArg [.var 0]) multiCont⟩,
    ⟨`noopRedArg, [2], multiBody⟩]⟩

/-- Six nodes, with the resume at node 4 rather than the callee entry's successor 2. -/
def multiNodes : Array LowerNode := #[
  { inlineNode0 with
    srcCode := .letBind 1 (.app `noopRedArg [.var 0]) multiCont },
  { inlineNode1 with
    srcCode := multiBody, rule := .layout, succs := [2], kont := .direct (some (4, 1)) },
  { inlineNode1 with
    id := 2, srcCode := .letBind 4 (.ctor 0 [.var 3]) (.ret 4)
    varMap := [(3, .ctorTag 0 [])], rule := .layout, succs := [3], kont := .direct (some (4, 1)) },
  { inlineNode1 with
    id := 3, srcCode := .ret 4, varMap := [(4, .ctorTag 0 [.ctorTag 0 []])]
    succs := [4], kont := .direct (some (4, 1)) },
  { inlineNode2 with
    id := 4, srcCode := multiCont, varMap := [(1, .ctorTag 0 [.ctorTag 0 []])], succs := [5] },
  { inlineNode3 with id := 5, srcCode := .ret 5, varMap := [(5, .reg 1)] }]

def multiTarget : Program :=
  { entry := { name := "noopInline", params := #[0]
               blocks := #[{ id := 0, stmts := #[.constImm 1 0], term := .ret 1 }] }
    rodata := ByteArray.empty }

def multiCtx : LowerCtx := ⟨multiSource, [], multiTarget, ⟨multiNodes, 0, #[]⟩⟩

/-- Kernel checks validate every node, including both constructors and the separate return. -/
theorem multi_checked :
    multiNodes.size = 6 ∧ checkMonoProgram multiSource = true ∧ checkProgramCFG multiTarget = true ∧
      checkNodeLinks multiCtx = true ∧ checkInline multiCtx multiNodes[0] = true ∧
      checkLayout multiCtx multiNodes[1] = true ∧ checkLayout multiCtx multiNodes[2] = true ∧
      checkInlineRet multiCtx multiNodes[3] = true ∧ checkValue multiCtx multiNodes[4] = true ∧
      LowerReturn.checkReturn multiCtx multiNodes[5] = true := by
  decide

/-- The entry is a layout binding and its immediate successor is not the resume node. -/
theorem multi_entry_shape :
    multiNodes[1].rule = .layout ∧ multiNodes[1].succs = [2] ∧
      multiNodes[1].kont = .direct (some (4, 1)) ∧ checkDirect multiCtx multiNodes[1] = false := by
  decide

/-- Corrupt only the callee return edge, keeping the call and both constructors intact. -/
def multiBadCtx : LowerCtx :=
  { multiCtx with cert.nodes := multiNodes.modify 3 fun n => { n with succs := [5] } }

/-- Entry acceptance does not bypass independent return validation. -/
theorem multi_bad_return_rejected :
    checkInline multiBadCtx multiNodes[0] = true ∧
      checkInlineRet multiBadCtx (multiBadCtx.cert.nodes[3]'(by decide)) = false := by
  decide

/-- A continuation destination that disagrees with the caller is rejected at entry. -/
theorem multi_bad_destination_rejected :
    let ctx := { multiCtx with
      cert.nodes := multiNodes.modify 1 fun n => { n with kont := .direct (some (4, 99)) } }
    checkInline ctx multiNodes[0] = false := by
  decide

/-- A countdown with a real zero exit and a recursive back-edge. -/
def tailCall : MonoCode := .letBind 1 (.app `loop [.var 2]) (.ret 1)
def tailSub : MonoCode := .letBind 2 (.app `UInt64.sub [.var 0, .var 7]) tailCall
def tailBody : MonoCode := .letBind 7 (.atom (.lit (.uint64 1))) tailSub
def tailHeader : MonoCode := .cases 0 [(0, [], .ret 0)] (some tailBody)
def tailStart : MonoCode := .letBind 1 (.app `loop [.var 0]) (.ret 1)
def tailSource : MonoProgram :=
  ⟨`entry, [⟨`entry, [0], tailStart⟩, ⟨`loop, [0], tailHeader⟩]⟩
def loopNode (id : Nat) (code : MonoCode) (bid stmt : Nat) (vars : VarMap)
    (rule : LowerRule) (succs : List Nat) : LowerNode :=
  { id := id, srcCode := code, irLoc := ⟨none, bid, stmt⟩, varMap := vars
    jpMap := [], callDepth? := some 0, rule := rule, succs := succs, kont := .loop none [1] }
def tailNode0 : LowerNode := loopNode 0 tailHeader 3 0 [(0, .reg 3)] .control [1, 4]
def tailNode1 : LowerNode := loopNode 1 tailBody 1 0 [(0, .reg 3)] .val [2]
def tailNode2 : LowerNode := loopNode 2 tailSub 1 1 [(0, .reg 3), (7, .reg 1)] .scalar [3]
def tailNode3 : LowerNode := loopNode 3 tailCall 1 2 [(2, .reg 2)] .inline [0]
def tailNode4 : LowerNode := loopNode 4 (.ret 0) 2 0 [(0, .reg 3)] .inline [5]
def tailNode5 : LowerNode := loopNode 5 (.ret 1) 2 0 [(1, .reg 3)] .inline [5]
def tailNode6 : LowerNode := loopNode 6 tailStart 0 0 [(0, .reg 0)] .inline [0]
def tailPreheader : Block := { id := 0, stmts := #[], term := .jmp 3 #[0] }
def tailBlk0 : Block :=
  { id := 3, params := #[3], stmts := #[], term := .brCmpImm .eq 3 0 2 #[] 1 #[] }
def tailBlk1 : Block :=
  { id := 1, stmts := #[.constImm 1 1, .binOp .sub64 2 3 1], term := .jmp 3 #[2] }
def tailBlk2 : Block := { id := 2, stmts := #[], term := .ret 3 }
def tailTarget : Program :=
  { entry := { name := "countdown", params := #[0], blocks := #[tailPreheader, tailBlk0, tailBlk1, tailBlk2] }
    rodata := ByteArray.empty }
def tailCtx : LowerCtx :=
  ⟨tailSource, [], tailTarget,
    ⟨#[tailNode0, tailNode1, tailNode2, tailNode3, tailNode4, tailNode5, tailNode6], 6, #[]⟩⟩
theorem tail_checked :
    checkMonoProgram tailSource = true ∧ checkProgramCFG tailTarget = true ∧
    checkNodeLinks tailCtx = true ∧ LowerControl.checkControl tailCtx tailNode0 = true ∧
    checkValue tailCtx tailNode1 = true ∧ LowerScalar.checkScalar tailCtx tailNode2 = true ∧
    checkTailCall tailCtx tailNode3 = true ∧ checkInlineRet tailCtx tailNode4 = true ∧
    checkInlineRet tailCtx tailNode5 = true ∧ checkTailCall tailCtx tailNode6 = true := by decide

theorem tail_simulations : ∀ n ∈ tailCtx.cert.nodes.toList, NodeSimulation tailCtx n := by
  intro n hn
  simp only [tailCtx, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact LowerControl.checkControl_sound _ _ tail_checked.2.2.2.1
  · exact checkValue_sound _ _ tail_checked.2.2.2.2.1
  · exact LowerScalar.checkScalar_sound _ _ tail_checked.2.2.2.2.2.1
  · exact checkTailCall_sound _ _ tail_checked.2.2.2.2.2.2.1
  · exact checkInlineRet_sound _ _ tail_checked.2.2.2.2.2.2.2.1
  · exact checkInlineRet_sound _ _ tail_checked.2.2.2.2.2.2.2.2.1
  · exact checkTailCall_sound _ _ tail_checked.2.2.2.2.2.2.2.2.2

/-- Without the self-edge, a pending tail frame has nowhere to resume. -/
theorem missing_unwind_rejected :
    checkInlineRet tailCtx {tailNode5 with succs := []} = false := by decide

theorem ordinary_entry_inline_rejected :
    LowerReturn.checkReturn inlineCtx {inlineNode1 with rule := .ret} = false := by decide

theorem ordinary_entry_loop_rejected :
    LowerReturn.checkReturn tailCtx {tailNode4 with rule := .ret} = false := by decide

theorem ordinary_helper_inline_rejected :
    LowerHelpers.checkHelperReturn LowerHelpers.incCtx
      {LowerHelpers.returnNode with kont := .direct (some (2, 1))} = false := by decide

theorem ordinary_helper_loop_rejected :
    LowerHelpers.checkHelperReturn LowerHelpers.incCtx
      {LowerHelpers.returnNode with kont := .loop none [1]} = false := by decide

theorem inline_entry : EntryRel inlineCtx := by
  intro x code env k mc hinit
  change MonoState.running _ (MonoEnv.empty.bind 0 (.scalar x.ptr)) []
    ⟨x.initMem, x.hostState, x.initStackSp⟩ = _ at hinit
  cases hinit
  refine ⟨inlineBlk, rfl, inlineNode0, rfl, ?_⟩
  refine ⟨_, _, _, _, rfl, rfl, .nil, ?_, rfl, rfl, ⟨inlineBlk, rfl, rfl⟩,
    ?_, rfl, ?_, rfl, ?_, ?_⟩
  · intro d hd
    cases hd
    rfl
  · intro a _
    rfl
  · simp [initCursor, ProgramRefinement.initFuncIRState]
  · intro p hp
    have he : p = (0, .reg 0) := List.mem_singleton.mp hp
    subst p
    exact ⟨.scalar x.ptr, by simp [MonoEnv.bind], rfl⟩
  · exact JpEnvRel.nil _ _ _

theorem inline_refines : LowerRefines inlineSource [] inlineTarget :=
  simulation_compose inlineCtx inline_checked.2.2.1 inline_entry inline_simulations

/-- The real caller executes its non-tail continuation after the helper returns. -/
theorem inline_source_halts (x : Input) :
    MonoHalts inlineSource [] x ⟨x.ptr, x.initMem, x.hostState⟩ := by
  refine .step (.letCall rfl) ?_
  refine .step (.retFrame rfl) ?_
  refine .step (.letVal rfl) ?_
  exact .step (.retTop rfl) (.refl _)

theorem inline_end_to_end (x : Input) :
    ∃ z, IRHalts inlineTarget x z ∧ ObsEq x ⟨x.ptr, x.initMem, x.hostState⟩ z :=
  inline_refines x _ (inline_source_halts x)

theorem tail_entry : EntryRel tailCtx := by
  intro x code env k mc hinit
  change MonoState.running _ (MonoEnv.empty.bind 0 (.scalar x.ptr)) []
    ⟨x.initMem, x.hostState, x.initStackSp⟩ = _ at hinit
  cases hinit
  refine ⟨tailPreheader, rfl, tailNode6, rfl, ?_⟩
  refine ⟨_, _, _, _, rfl, rfl, .lift .nil, ?_, rfl, rfl, ⟨tailPreheader, rfl, rfl⟩,
    ?_, rfl, ?_, rfl, ?_, ?_⟩
  · intro d hd
    cases hd
    rfl
  · intro a _
    rfl
  · simp [initCursor, ProgramRefinement.initFuncIRState]
  · intro p hp
    have he : p = (0, .reg 0) := List.mem_singleton.mp hp
    subst p
    exact ⟨.scalar x.ptr, by simp [MonoEnv.bind], rfl⟩
  · exact JpEnvRel.nil _ _ _

theorem tail_refines : LowerRefines tailSource [] tailTarget :=
  simulation_compose tailCtx tail_checked.2.2.1 tail_entry tail_simulations

/-- Two recursive iterations, the zero exit, two source-frame unwinds, and the final return. -/
theorem tail_source_halts (x : Input) :
    MonoHalts tailSource [] {x with ptr := 2} ⟨0, x.initMem, x.hostState⟩ := by
  refine .step (.letCall rfl) ?_
  refine .step (.casesTake (e' := MonoEnv.empty.bind 0 (.scalar 2)) (b := tailBody) rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letVal (x := .scalar 1) rfl) ?_
  refine .step (.letCall (e' := MonoEnv.empty.bind 0 (.scalar 1)) (cb := tailHeader) rfl) ?_
  refine .step (.casesTake (e' := MonoEnv.empty.bind 0 (.scalar 1)) (b := tailBody) rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letVal (x := .scalar 0) rfl) ?_
  refine .step (.letCall (e' := MonoEnv.empty.bind 0 (.scalar 0)) (cb := tailHeader) rfl) ?_
  refine .step (.casesTake (e' := MonoEnv.empty.bind 0 (.scalar 0)) (b := .ret 0) rfl) ?_
  refine .step (.retFrame rfl) ?_
  refine .step (.retFrame rfl) ?_
  refine .step (.retFrame rfl) ?_
  exact .step (.retTop rfl) (.refl _)

/-- Graph composition executes the terminating target through the checked back-edge and returns. -/
theorem tail_end_to_end (x : Input) :
    ∃ z, IRHalts tailTarget {x with ptr := 2} z ∧
      ObsEq {x with ptr := 2} ⟨0, x.initMem, x.hostState⟩ z :=
  tail_refines _ _ (tail_source_halts x)

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerInline."
end LeanSVM.Compiler.LowerInline

#print axioms LeanSVM.Compiler.LowerInline.checkInlineLoopEntry_sound
#print axioms LeanSVM.Compiler.LowerInline.checkInlineLoopBackEdge_sound
#print axioms LeanSVM.Compiler.LowerInline.checkInlineLoopExit_sound
#print axioms LeanSVM.Compiler.LowerInline.inlineLoop_preserves_suspended_caller

#print axioms LeanSVM.Compiler.LowerInline.checkJumpValue_sound

#print axioms LeanSVM.Compiler.LowerInline.checkJoinedStepReturn_sound

#print axioms LeanSVM.Compiler.LowerInline.joinedStep_const_match

#print axioms LeanSVM.Compiler.LowerInline.savedRegs_matches
#print axioms LeanSVM.Compiler.LowerInline.saved_sound

#print axioms LeanSVM.Compiler.LowerInline.future_preservesTo

#print axioms LeanSVM.Compiler.LowerInline.savedTo_sound
#print axioms LeanSVM.Compiler.LowerInline.savedTo_step
