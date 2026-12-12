import LeanSVM.Compiler.LowerEndToEnd
import LeanSVM.Compiler.LowerScratchObs

/-!
ABI whole-program composition with explicit reachable scratch ownership.
The ABI path currently supports value actions, layouts, scalar operations, observable memory,
scalar helper calls and returns, packed calls, fallible calls, tagged returns, and entry returns.
The ABI graph path still rejects control, zero-fold, arithmetic-diamond, rodata, syscall,
and inline nodes until their continuation lifts are proved.
Programs accepted by the legacy validator retain that complete validation path.
This module is a verified partial implementation of roadmap Steps 58–65.
-/
namespace LeanSVM.Compiler.LowerABIEndToEnd

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerValue LeanSVM.Compiler.LowerLayout
open LeanSVM.Compiler.LowerHelpers LeanSVM.Compiler.LowerHelpers.Support
open LeanSVM.Compiler.LowerHelperABI LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.LowerScratchObs

attribute [local instance] instDecidableEqVarRep instDecidableEqMonoCode

/-- Source reachability provides scratch ownership and separation of observable loads. -/
def ABIInvariant (ctx : LowerCtx) (x : Input) (ms : MonoState) : Prop :=
  ABIScratch ctx x ms ∧ LowerMemory.LoadsOutsidePrivate x ms

abbrev NodeSimulationABI (ctx : LowerCtx) (n : LowerNode) :=
  NodeSimulationWith abiK (ABIInvariant ctx) ctx n

private theorem scratch_simulation {ctx n} (h : ABISim ctx n) : NodeSimulationABI ctx n :=
  fun ks x ms ic cs hr hp => h ks x ms ic cs hr hp.1

/-- A value action must preserve the hidden output pointer and the helper identity. -/
def checkActionABI (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.succs.all (fun j => match ctx.cert.nodes[j]? with
      | none => false
      | some s => decide (s.irLoc.helperLabel? = n.irLoc.helperLabel?) &&
        (match action? ctx n s, modeOf ctx n.irLoc.helperLabel? with
        | some act, some sg => decide (act.write ≠ some sg.out)
        | some _, none => true
        | none, _ => false))

def checkValueABI (ctx : LowerCtx) (n : LowerNode) : Bool :=
  LowerValue.checkValue ctx n && checkActionABI ctx n

private theorem value_frames {ctx n s x ic k ks cs act}
    (h : checkActionABI ctx n = true) (j : Nat) (hj : j ∈ n.succs)
    (hn : ctx.cert.nodes[j]? = some s) (ha : action? ctx n s = some act)
    (hk : abiK ctx n x ic k ks cs) :
    Frames ctx x (modeOf ctx s.irLoc.helperLabel?) (act.apply ic.st) k ks cs := by
  have hg := List.all_eq_true.mp h j hj
  rw [hn] at hg
  obtain ⟨hl, hw⟩ := Bool.and_eq_true_iff.mp hg
  rw [of_decide_eq_true hl]
  apply Frames.transport hk
  intro sg hm
  rw [ha, hm] at hw
  have hw' := of_decide_eq_true hw
  cases act with
  | zero => rfl
  | imm r v =>
    have hr : sg.out ≠ r := fun he => hw' (by simp [Action.write, he])
    simp [Action.apply, IRState.setVReg, hr]
  | mov r t =>
    have hr : sg.out ≠ r := fun he => hw' (by simp [Action.write, he])
    simp [Action.apply, IRState.setVReg, hr]

theorem checkValueABI_sound (ctx : LowerCtx) (n : LowerNode)
    (hABI : checkValueABI ctx n = true) : NodeSimulationABI ctx n := by
  have h := (Bool.and_eq_true_iff.mp hABI).1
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
        intro ks x ms ic cs hrel _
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
            refine ⟨body, env.bind dst val, k, mc, rfl, hbody.symm,
              (value_frames (Bool.and_eq_true_iff.mp hABI).2 j (by simp [hsucc]) hn ha hk), hdepth.depth hd, hf', hb',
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

private theorem scalarReturn_run {ctx : LowerCtx} {n : LowerNode} {v : MonoVar} {r : VReg} {a : Action}
    (h : returnSite? ctx n v = some (r, a)) (ic : IRCursor) (blk : Block)
    (hf : n.irLoc.func? ctx.target = some ic.func) (hb : ic.bid = n.irLoc.blockId)
    (hblk : findBlock? ic.func.blocks.toList ic.bid = some blk)
    (hst : ic.stmts = blk.stmts.toList.drop n.irLoc.stmtIdx)
    {env : MonoEnv} (hv : ∀ p ∈ n.varMap, ∃ val, env.vars p.1 = some val ∧ p.2.Matches ic.st val) :
    ∃ ce rv, env.vars v = some (.scalar rv) ∧ IRSegs ctx.target ic ce ∧
      ce.Ret rv ic.st.mem ic.env := by
  simp only [returnSite?, hf, Bind.bind, Option.bind, ← hb, hblk] at h
  split at h
  next rt hterm =>
    split at h
    next hnil =>
      split at h
      next hmem =>
        cases h
        obtain ⟨val, hval, hm⟩ := hv (v, .reg r) hmem
        cases val
        all_goals try contradiction
        next w =>
          exact ⟨ic, w, hval, .refl _, hst.trans hnil, blk, hblk, by
              simpa only [hterm, evalIRTerm, IRTermResult.ret.injEq, VarRep.Matches] using hm,
            rfl, rfl⟩
      next => contradiction
    next d c htail =>
      split at h
      next hc =>
        cases h
        obtain ⟨val, hval, hm⟩ := hv (v, .constScalar c) hc.2
        cases val
        all_goals try contradiction
        next w =>
          have hw : c = w := hm
          subst w
          refine ⟨{ ic with stmts := [], st := ic.st.setVReg d c }, c, hval,
            IRSegs.single (.plain (hst.trans htail) rfl rfl), rfl, blk, hblk, ?_, rfl, rfl⟩
          simp [hterm, evalIRTerm, hc.1, IRState.setVReg]
      next => contradiction
    next => contradiction
  next => contradiction

/-- At hardware depth zero the ABI stack is empty, so entry returns reuse the legacy proof. -/
theorem checkReturnABI_sound (ctx : LowerCtx) (n : LowerNode)
    (h : LowerReturn.checkReturn ctx n = true) : NodeSimulationABI ctx n := by
  intro ks x ms ic cs hr _
  obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb, hblk,
    hm, hh, hsp, hro, hv, hj⟩ := hr
  have hdepth : n.callDepth? = some 0 := by
    have ht := h
    simp only [LowerReturn.checkReturn, Bool.and_eq_true, decide_eq_true_eq] at ht
    exact ht.1.1.2
  have hzero : ks = [] := List.length_eq_zero_iff.mp (hd 0 hdepth)
  subst ks
  have hknil : k = [] := List.length_eq_zero_iff.mp (Frames.length hk)
  subst k
  have hcs := (abi_empty hk).2
  subst cs
  have hkont : n.kont = .direct none := by
    have ht := h
    simp only [LowerReturn.checkReturn, Bool.and_eq_true, decide_eq_true_eq] at ht
    exact ht.1.1.1.2
  have hp : StateRel ctx n [] x ms ic [] :=
    ⟨code, env, [], mc, hms, hc, hkont ▸ KontRel.nil, hd, hf, hb, hblk,
      hm, hh, hsp, hro, hv, hj⟩
  have hs := LowerReturn.checkReturn_sound ctx n h [] x ms ic [] hp
  refine ⟨hs.1, ?_⟩
  intro code' env' k' mc' hstep
  rw [hms, hc] at hstep
  have hcRet : ∃ v, n.srcCode = .ret v := by
    cases he : n.srcCode with
    | ret v => exact ⟨v, rfl⟩
    | _ => simp [LowerReturn.checkReturn, he] at h
  obtain ⟨v, he⟩ := hcRet
  rw [he] at hstep
  cases hstep



namespace LayoutLift

private def isLayout : MonoRhs → Bool
  | .ctor .. | .proj .. => true
  | _ => false

def checkLayoutLocal (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .layout && match n.srcCode, n.succs with
  | .letBind dst rhs body, [j] =>
    isLayout rhs && match ctx.cert.nodes[j]? with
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
        | some r => checkResult n.varMap rhs act.input && decide (jpProtected ctx r s.jpMap)) &&
        s.varMap.all (fun p =>
          if p.1 = dst then
            match act.write with
            | none => checkResult n.varMap rhs p.2
            | some r => decide (p.2 = .reg r)
          else decide (p ∈ n.varMap) &&
            match act.write with
            | none => true
            | some r => avoids r p.2)
  | _, _ => false

private theorem fields_sound {m : VarMap} {env : MonoEnv} {st : IRState}
    (hm : ∀ p ∈ m, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    {args fs} (h : checkFields m args fs = true) :
    ∃ vs, evalAtoms env args = some vs ∧ VarRep.MatchesList st fs vs := by
  induction args generalizing fs with
  | nil =>
    cases fs
    · exact ⟨[], rfl, True.intro⟩
    · simp [checkFields] at h
  | cons a args ih =>
    cases fs with
    | nil => simp [checkFields] at h
    | cons r fs =>
      obtain ⟨ha, hs⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨v, hv, hr⟩ := value_sound hm (of_decide_eq_true ha)
      obtain ⟨vs, hvs, hrs⟩ := ih hs
      exact ⟨v :: vs, by simp [evalAtoms, hv, hvs], hr, hrs⟩

private theorem field_sound {st : IRState} {fs vs : List _} {idx : Nat} {rep : VarRep}
    (hm : VarRep.MatchesList st fs vs) (hi : fs[idx]? = some rep) :
    ∃ v, vs[idx]? = some v ∧ rep.Matches st v := by
  induction fs generalizing vs idx with
  | nil => simp at hi
  | cons r fs ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      cases idx with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst rep
        exact ⟨v, rfl, hm.1⟩
      | succ idx => exact ih (vs := vs) hm.2 hi

private theorem result_sound {m : VarMap} {env : MonoEnv} {st : IRState}
    (hm : ∀ p ∈ m, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    {rhs rep} (h : checkResult m rhs rep = true) (ctx : LowerCtx) (mc : MonoMach) :
    ∃ v, evalRhs ctx.source ctx.rodata env mc rhs = .val v mc ∧ rep.Matches st v := by
  cases rhs with
  | ctor tag args =>
    cases rep
    all_goals try contradiction
    next t fs =>
      obtain ⟨ht, hf⟩ := Bool.and_eq_true_iff.mp h
      have ht' : tag = t := by simpa using ht
      subst t
      obtain ⟨vs, hv, hvs⟩ := fields_sound hm hf
      exact ⟨.ctor tag vs, by simp [evalRhs, hv], rfl, hvs⟩
  | proj idx src =>
    simp only [checkResult] at h
    split at h
    next tag fs he =>
      have hmem : (src, .ctorTag tag fs) ∈ m := by
        unfold VarMap.lookup? at he
        obtain ⟨p, hp, heq⟩ := Option.map_eq_some_iff.mp he
        have hp' := List.mem_of_find?_eq_some hp
        have hx := List.find?_some hp
        have hx' : p.1 = src := by simpa using hx
        have heq' : p = (src, .ctorTag tag fs) := Prod.ext hx' heq
        exact heq' ▸ hp'
      obtain ⟨v, hv, hmatch⟩ := hm _ hmem
      cases v
      all_goals try contradiction
      next t vs =>
        obtain ⟨w, hw, hr⟩ := field_sound hmatch.2 (of_decide_eq_true h)
        exact ⟨w, by simp [evalRhs, hv, hw], hr⟩
    next => contradiction
  | atom => contradiction
  | app => contradiction
  | externCall => contradiction

private theorem layout_pure {rhs : MonoRhs} (h : isLayout rhs = true)
    (ctx : LowerCtx) (env : MonoEnv) (mc : MonoMach) :
    (∀ v mc', evalRhs ctx.source ctx.rodata env mc rhs = .val v mc' → mc' = mc) ∧
    (∀ cb e', evalRhs ctx.source ctx.rodata env mc rhs ≠ .call cb e') := by
  cases rhs
  all_goals simp only [isLayout] at h
  all_goals try contradiction
  all_goals simp only [evalRhs]
  all_goals split
  all_goals try split
  all_goals simp

/-- Accepted layout bindings simulate a source step and preserve the live environment. -/
theorem sound (ctx : LowerCtx) (n : LowerNode)
    (hABI : checkLayoutLocal ctx n = true ∧ checkActionABI ctx n = true) :
    NodeSimulationABI ctx n := by
  have h := hABI.1
  simp only [checkLayoutLocal, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  next dst rhs body j hcode hsucc =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hkind, h⟩ := h
    split at h
    next => contradiction
    next s hn =>
      split at h
      next => contradiction
      next act ha =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨⟨⟨_, hbody⟩, hdepth⟩, hjps⟩, hwrite⟩, hvars⟩ := h
        intro ks x ms ic cs hrel _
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
            have hmc : mc' = mc := (layout_pure hkind ctx env mc).1 _ _ heval
            subst mc'
            obtain ⟨hf', hb', hseg⟩ := action_run ha ic blk hf hb hblk hstmts
            refine ⟨j, by simp [hsucc], s, ks, _, cs, hn, StackSegs.of_segs hseg cs, ?_⟩
            refine ⟨body, env.bind dst val, k, mc, rfl, hbody.symm,
              (value_frames hABI.2 j (by simp [hsucc]) hn ha hk), hdepth.depth hd, hf', hb',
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
                  obtain ⟨v, hev, hmatch⟩ := result_sound hv hpv ctx mc
                  have heq := RhsOut.val.inj (hev.symm.trans heval)
                  obtain ⟨rfl, _⟩ := heq
                  cases act
                  all_goals simp_all [Action.write, Action.apply]
                | some r =>
                  rw [hw] at hpv
                  have hpreg : p.2 = .reg r := of_decide_eq_true hpv
                  rw [hpreg]
                  rw [hw] at hwrite
                  obtain ⟨hinput, _⟩ := Bool.and_eq_true_iff.mp hwrite
                  obtain ⟨v, hev, hmatch⟩ := result_sound hv hinput ctx mc
                  have heq := RhsOut.val.inj (hev.symm.trans heval)
                  obtain ⟨rfl, _⟩ := heq
                  exact action_matches act ic.st r _ hw hmatch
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
          | letCall heval => exact False.elim ((layout_pure hkind ctx env mc).2 _ _ heval)
  next => contradiction


end LayoutLift

namespace ScalarLift

open LeanSVM.Compiler.LowerScalar

def checkWith (production : Bool) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .scalar && match n.srcCode, n.succs with
  | .letBind dst (.app fn args) body, [j] =>
    match ctx.cert.nodes[j]?, n.irLoc.func? ctx.target, plan production n.varMap fn args with
    | some s, some f, some (sh, a, b) =>
      match findBlock? f.blocks.toList n.irLoc.blockId with
      | some blk => sliceOk ctx n s dst fn body sh a b blk &&
          decide (∀ sg, modeOf ctx n.irLoc.helperLabel? = some sg →
            sg.out ∉ sh.writes (slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 0)
              (slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 1)
              (slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 2)
              (slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 3)
              (slot (blk.stmts.toList.drop n.irLoc.stmtIdx) (sh.len - 1)))
      | none => false
    | _, _, _ => false
  | _, _ => false

theorem sound (production : Bool) (ctx : LowerCtx) (n : LowerNode)
    (h : checkWith production ctx n = true) : NodeSimulationABI ctx n := by
  simp only [checkWith, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  next dst fn args body j hcode hsucc =>
    split at h
    next s f sh a b hn hfc hplan =>
      split at h
      next blk hblkc =>
        obtain ⟨h, hprotect⟩ := Bool.and_eq_true_iff.mp h
        have hout := of_decide_eq_true hprotect
        simp only [sliceOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdecl, hsafe⟩, hslice⟩, hloc⟩, hnd⟩, ha⟩, hb⟩, hbody⟩, hdepth⟩, hjps⟩,
          hjp⟩, hvars⟩ := h
        intro ks x ms ic cs hrel _
        obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb', ⟨blk', hblk', hstmts⟩,
          hm, hh, hsp, hro, hv, hj⟩ := hrel
        subst ms
        rw [hc, hcode]
        refine ⟨?_, ?_⟩
        · intro y hstep
          cases hstep
        · intro code' env' k' mc' hstep
          obtain ⟨xs, hxs, hprim⟩ := plan_sound hv hplan
          have hdecl' : findDecl ctx.source fn = none := Option.isNone_iff_eq_none.mp hdecl
          cases hstep with
          | letCall heval => simp [evalRhs, hxs, hdecl', hprim] at heval
          | letVal heval =>
            rename_i val
            simp only [evalRhs, hxs, hdecl', hprim, RhsOut.val.injEq] at heval
            obtain ⟨rfl, rfl⟩ := heval
            have hff : f = ic.func := Option.some.inj (hfc.symm.trans hf)
            subst hff
            rw [← hb'] at hblkc
            have hbb : blk = blk' := Option.some.inj (hblkc.symm.trans hblk')
            subst hbb
            generalize slot (blk.stmts.toList.drop n.irLoc.stmtIdx) (sh.len - 1) = rd
              at hslice hnd ha hb hjp hvars hout
            generalize slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 0 = w1
              at hslice hnd ha hb hjp hvars hout
            generalize slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 1 = w2
              at hslice hnd ha hb hjp hvars hout
            generalize slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 2 = w3
              at hslice hnd ha hb hjp hvars hout
            generalize slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 3 = w4
              at hslice hnd ha hb hjp hvars hout
            have hlen := List.take_append_drop sh.len (blk.stmts.toList.drop n.irLoc.stmtIdx)
            rw [hslice] at hlen
            have hrest : ic.stmts = sh.stmts a b w1 w2 w3 w4 rd ++
                blk.stmts.toList.drop s.irLoc.stmtIdx := by
              rw [hstmts, ← hlen, hloc]
              simp [List.drop_drop]
            have halu := Shape.alu sh hsafe a b w1 w2 w3 w4 rd
            obtain ⟨st', hev⟩ := eval_exists (sh.stmts a b w1 w2 w3 w4 rd) ic.st halu
            have hseg := segs_of_eval ctx.target _ ic _ st' hrest halu hev
            have hch := chain_of_eval _ _ _ halu hev
            rw [Shape.writes_eq] at hch
            have hval := Shape.val sh hsafe a b w1 w2 w3 w4 rd ic.st st' hnd ha hb hev
            obtain ⟨hmem, hsptr, hrod⟩ := hch.fields
            refine ⟨j, by simp [hsucc], s, ks, _, cs, hn, StackSegs.of_segs hseg cs, ?_⟩
            refine ⟨body, env.bind dst (.scalar (sh.out (ic.st.vregs a) (ic.st.vregs b))), k, mc, rfl,
              hbody.symm, ?_, hdepth.depth hd, ?_, ?_,
              ⟨blk, hblkc, rfl⟩, ?_, hh, ?_, ?_, ?_, ?_⟩
            · change Frames ctx x (modeOf ctx s.irLoc.helperLabel?) st' k ks cs
              have hlabel : s.irLoc.helperLabel? = n.irLoc.helperLabel? := by simp [hloc]
              rw [hlabel]
              apply Frames.transport hk
              intro sg hsg
              have hav : ∀ w ∈ sh.writes w1 w2 w3 w4 rd, avoids w (.reg sg.out) = true := by
                intro w hw
                have hn : w ≠ sg.out := fun he => hout sg hsg (he ▸ hw)
                simpa [avoids] using hn
              exact (hch.matches (.reg sg.out) (.scalar (ic.st.vregs sg.out)) hav rfl).symm
            · simpa [hloc, IRLoc.func?] using hf
            · simpa [hloc] using hb'
            · simpa [hmem] using hm
            · simpa [hsptr] using hsp
            · simpa [hrod] using hro
            · intro p hp
              have hpv := hvars p hp
              by_cases he : p.1 = dst
              · simp only [he, ↓reduceIte, decide_eq_true_eq] at hpv
                refine ⟨.scalar (sh.out (ic.st.vregs a) (ic.st.vregs b)), by simp [MonoEnv.bind, he], ?_⟩
                rw [hpv]
                exact hval
              · simp only [he, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
                  List.all_eq_true] at hpv
                obtain ⟨v, hev', hmatch⟩ := hv p hpv.1
                exact ⟨v, by simpa [MonoEnv.bind, he] using hev',
                  hch.matches p.2 v (fun w hw => (avK_eq w p.2).symm.trans (hpv.2 w hw)) hmatch⟩
            · exact hch.jp hjp (jp_subset hjps hj)
      next => contradiction
    next => contradiction
  next => contradiction


def check (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkWith false ctx n || checkWith true ctx n

theorem check_sound (ctx : LowerCtx) (n : LowerNode) (h : check ctx n = true) :
    NodeSimulationABI ctx n := by
  obtain h | h := Bool.or_eq_true_iff.mp h
  · exact sound false ctx n h
  · exact sound true ctx n h

end ScalarLift


private def returnProtected (m : Mode) (rd : Option VReg) : Bool :=
  match m, rd with
  | some sg, some r => decide (sg.out ≠ r)
  | _, _ => true

private theorem returnProtected_sound {m rd} (h : returnProtected m rd = true) :
    ∀ sg r, m = some sg → rd = some r → sg.out ≠ r := by
  intro sg r hm hr
  subst m
  subst rd
  exact of_decide_eq_true h

/-- Scalar calls protect a fallible parent's output register from their return destination. -/
def checkScalarHelperCallABI (ctx : LowerCtx) (n : LowerNode) : Bool :=
  LowerHelpers.checkHelperCall ctx n &&
    match n.succs, n.irLoc.func? ctx.target with
    | jc :: _, some f =>
      match ctx.cert.nodes[jc]?, findBlock? f.blocks.toList n.irLoc.blockId with
      | some c, some blk =>
        decide (modeOf ctx c.irLoc.helperLabel? = none) &&
        (match blk.stmts.toList.drop n.irLoc.stmtIdx with
        | .call rd _ _ :: _ => returnProtected (modeOf ctx n.irLoc.helperLabel?) rd
        | _ => false)
      | _, _ => false
    | _, _ => false

theorem checkScalarHelperCallABI_sound (ctx : LowerCtx) (n : LowerNode)
    (hABI : checkScalarHelperCallABI ctx n = true) : NodeSimulationABI ctx n := by
  obtain ⟨h, hextra⟩ := Bool.and_eq_true_iff.mp hABI
  simp only [checkHelperCall, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  all_goals try contradiction
  next dst fn args body jc jr hcode hsucc =>
    dsimp only [Id.run, Bind.bind, Pure.pure] at h
    split at h
    all_goals try contradiction
    rename_i decl hdecl
    split at h
    all_goals try contradiction
    rename_i f hf
    split at h
    all_goals try contradiction
    rename_i b hblk
    split at h
    all_goals try contradiction
    rename_i rd lbl regs rest hcall
    split at h
    all_goals try contradiction
    rename_i callee hhelper
    split at h
    all_goals try contradiction
    rename_i cb hcb
    split at h
    all_goals try contradiction
    rename_i c hc
    split at h
    all_goals try contradiction
    rename_i s hs
    split at h
    all_goals try contradiction
    rename_i rs hrs
    split at h
    all_goals try contradiction
    rename_i sm hsm
    split at h
    all_goals try contradiction
    rename_i im him
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨_, _, harity, hsize, hbody, hloc, hdepth, hj, hcsite, hflow, hresume, _⟩, hv⟩ := h
    have hextra' : modeOf ctx c.irLoc.helperLabel? = none ∧
        (∀ sg r, modeOf ctx n.irLoc.helperLabel? = some sg → rd = some r → sg.out ≠ r) := by
      have he : modeOf ctx c.irLoc.helperLabel? = none ∧
          returnProtected (modeOf ctx n.irLoc.helperLabel?) rd = true := by
        simpa [hsucc, hf, hblk, hc, hcall, Bool.and_eq_true] using hextra
      exact ⟨he.1, returnProtected_sound he.2⟩
    intro ks x ms ic cs hrel _
    obtain ⟨code, env, k, mc, hms, he, hk, hd, hfunc, hb,
      ⟨blk, hblock, hstmts⟩, hm, hh, hsp, hro, hvars, hjps⟩ := hrel
    have hff : f = ic.func := Option.some.inj (hf.symm.trans hfunc)
    subst f
    rw [← hb, hblock] at hblk
    have heq : b = blk := (Option.some.inj hblk).symm
    subst b
    have hcall' := hstmts.trans hcall
    have heval := arguments_sound hvars hrs
    have hbind := bind_source ic.st hsm
    change bindAll MonoEnv.empty decl.params (rs.map (value ic.st)) =
      some (symbolicEnv ic.st sm) at hbind
    have happ : evalRhs ctx.source ctx.rodata env mc (.app fn args) =
        .call decl.body (symbolicEnv ic.st sm) := by
      simp only [evalRhs, heval, hdecl, hbind]
    have hrest : rest = blk.stmts.toList.drop s.irLoc.stmtIdx := by
      rw [hresume.2.1]
      simp [List.drop_add_one_eq_tail_drop, hcall]
    have hresumeDepth : ∀ d, s.callDepth? = some d → ks.length = d := by
      intro d heq
      rcases hresume.2.2.1 with hz | hz
      · simp [hz] at heq
      · exact hd d (hz ▸ heq)
    have hwait : Wait ctx x (.call dst body env) ⟨jr, rd⟩ ic ks.length
        n.irLoc.helperLabel? none := by
      refine ⟨?_, hfunc, hextra'.2⟩
      refine ⟨lbl, regs, rest, s, hcall', hs, ?_, ?_, ?_, ⟨blk, hblock, hrest⟩,
        hsp, hro, ?_, ?_, hresumeDepth, ?_, ?_⟩
      · simpa [resumeSafe, hcode] using hresume.1
      · simpa [hresume.2.1, IRLoc.func?] using hfunc
      · simpa [hresume.2.1] using hb.symm
      · intro p hp heq
        have hvp := hresume.2.2.2.2.2.1 p hp
        simp only [heq, ↓reduceIte] at hvp
        exact hvars p hvp
      · exact jp_subset hresume.2.2.2.1 hjps
      · intro p hp heq
        simpa only [heq, ↓reduceIte] using hresume.2.2.2.2.2.1 p hp
      · intro r hr
        have hr' : rd = some r := hr
        exact hresume.2.2.2.2.2.2 r (by simp [hr'])
    have hk' : abiK ctx c x (calleeInit ic callee cb regs) (.call dst body env :: k)
        (⟨jr, rd⟩ :: ks) (ic :: cs) := by
      change Frames ctx x (modeOf ctx c.irLoc.helperLabel?) _ _ _ _
      rw [hextra'.1]
      exact Frames.cons hwait (fun sg heq => by cases heq) hk
    subst ms
    rw [he, hcode]
    refine ⟨?_, ?_⟩
    · intro y hstep
      cases hstep
    · intro code' env' k' mc' hstep
      cases hstep with
      | letVal heq => cases happ.symm.trans heq
      | letCall heq =>
        cases happ.symm.trans heq
        refine ⟨jc, by simp [hsucc], c, ⟨jr, rd⟩ :: ks,
          calleeInit ic callee cb regs, ic :: cs, hc,
          .step (.push hcall' hhelper (by simpa using hsize) hcb) (.refl _), ?_⟩
        refine ⟨_, _, _, _, rfl, hbody.symm, hk', ?_, ?_, ?_,
          ⟨cb, hcb, ?_⟩, ?_, hh, ?_, ?_, ?_, ?_⟩
        · intro d heq
          rcases hdepth with hz | hz
          · simp [hz] at heq
          · cases hn : n.callDepth? with
            | none => simp [hz, hn] at heq
            | some depth =>
              simp only [hn, Option.map_some] at hz
              have hdd := Option.some.inj (hz.symm.trans heq)
              simp [List.length_cons, hd depth hn, hdd]
        · simpa [hloc, IRLoc.func?, calleeInit] using hhelper
        · simp [hloc, calleeInit]
        · simp [hloc, calleeInit]
        · simpa [calleeInit, initFuncIRState] using hm
        · simpa [List.length_cons] using calleeInit_depth ic callee cb regs x ks.length hsp
        · simpa [calleeInit, initFuncIRState] using hro
        · intro p hp
          have hvp := hv p hp
          cases hr : p.2 with
          | reg r =>
            simp only [hr, decide_eq_true_eq] at hvp
            refine ⟨value ic.st ((im.lookup? r).getD (.constScalar 0)), ?_, ?_⟩
            · simp [symbolicEnv, hvp.1]
            · rw [value_word ic.st hvp.2]
              have hi := bind_regs ic.st
                { vregs := fun _ => 0, mem := ic.st.mem,
                  stackPtr := ic.st.stackPtr + 4096,
                  rodataBase := ic.st.rodataBase, rodataBytes := ic.st.rodataBytes }
                (m := []) (ps := callee.params.toList)
                (rs := regs.toList.map VarRep.reg) (by
                  intro reg
                  rfl) him r
              simpa [calleeInit, initFuncIRState, VarRep.Matches,
                List.map_map, Function.comp_def, word] using hi
          | erased =>
            simp only [hr, decide_eq_true_eq] at hvp
            exact ⟨.erased, by simp [symbolicEnv, hvp, value], True.intro⟩
          | constScalar => simp [hr] at hvp
          | constNat => simp [hr] at hvp
          | ctorTag => simp [hr] at hvp
        · rw [hj]
          exact JpEnvRel.nil _ _ _



namespace MemoryLift

open LeanSVM.Compiler.LowerMemory

def check (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkMemory ctx n && match access? ctx n, modeOf ctx n.irLoc.helperLabel? with
  | some a, some sg => !a.load || decide (sg.out ≠ a.reg)
  | some _, none => true
  | none, _ => false

private theorem frames {ctx n x ic k ks cs a} {s : LowerNode}
    (h : check ctx n = true) (ha : access? ctx n = some a)
    (hloc : s.irLoc = { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 1 })
    (hk : abiK ctx n x ic k ks cs) :
    Frames ctx x (modeOf ctx s.irLoc.helperLabel?) (a.apply ic.st) k ks cs := by
  have hlabel : s.irLoc.helperLabel? = n.irLoc.helperLabel? := by simp [hloc]
  rw [hlabel]
  apply Frames.transport hk
  intro sg hm
  have hg := (Bool.and_eq_true_iff.mp h).2
  rw [ha, hm] at hg
  cases hl : a.load with
  | false => simp [Access.apply, hl, IRState.setMem]
  | true =>
    have hne : sg.out ≠ a.reg := by simpa [hl] using hg
    simp [Access.apply, hl, IRState.setVReg, hne]

private theorem matches_regs {s t : IRState} (h : s.vregs = t.vregs) (r : VarRep) :
    ∀ v, r.Matches s v → r.Matches t v := by
  induction r using VarRep.rec
    (motive_2 := fun rs => ∀ vs, VarRep.MatchesList s rs vs → VarRep.MatchesList t rs vs)
  all_goals intros
  all_goals rename_i v hv
  all_goals cases v
  all_goals simp_all [VarRep.Matches, VarRep.MatchesList]
private theorem jp_regs {ctx : LowerCtx} {jm js} {s t : IRState} (h : s.vregs = t.vregs)
    (hj : JpEnvRel ctx jm js s) : JpEnvRel ctx jm js t := by
  induction hj with
  | mk hv _ ih =>
    refine .mk ?_ (fun q hq jp n hf hn => ih q hq jp n hf hn h)
    intro q hq
    obtain ⟨jp, n, hf, hn, hb, hp, hv⟩ := hv q hq
    refine ⟨jp, n, hf, hn, hb, hp, ?_⟩
    intro p hpm hnot
    obtain ⟨v, he, hm⟩ := hv p hpm hnot
    exact ⟨v, he, matches_regs h p.2 v hm⟩

/-- Identical stores preserve outside agreement without any address-visibility restriction. -/
theorem store_agree {P : UInt64 → Prop} {m₁ m₂ : UInt64 → UInt8}
    (h : MemAgreeOutside P m₁ m₂) (addr : UInt64) (w : MemSize) (v : UInt64) :
    MemAgreeOutside P (storeBytes m₁ addr w v) (storeBytes m₂ addr w v) := by
  intro p hp
  have hw (m n : UInt64 → UInt8) (a : UInt64) (b : UInt8) (he : m p = n p) :
      writeByte m a b p = writeByte n a b p := by
    simp only [writeByte]
    split
    · rfl
    · exact he
  cases w
  all_goals simp only [storeBytes]
  all_goals repeat first | apply hw | exact h p hp
private theorem operand_value {m : VarMap} {env : MonoEnv} {st : IRState}
    (hv : ∀ p ∈ m, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    {p : MonoAtom} {r : VReg} (h : ValueRel m p (.reg r)) :
    evalAtom env p = some (.scalar (st.vregs r)) := by
  obtain ⟨v, he, hm⟩ := value_sound hv h
  cases v
  all_goals simp_all [VarRep.Matches]
private theorem token_value {m : VarMap} {env : MonoEnv} {st : IRState}
    (hv : ∀ p ∈ m, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    {t : MonoAtom} (ht : StateToken m t) : evalAtom env t = some .erased := by
  cases t with
  | erased => rfl
  | lit _ => contradiction
  | var v =>
    unfold StateToken VarMap.lookup? at ht
    obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp ht
    have hm := List.mem_of_find?_eq_some hp
    have hk := List.find?_some hp
    have hk' : p.1 = v := by simpa using hk
    obtain ⟨val, hv', hr⟩ := hv p hm
    rw [he] at hr
    cases val
    all_goals try contradiction
    simpa [evalAtom, hk'] using hv'

private theorem access_eval {ctx : LowerCtx} {a : Access} {env : MonoEnv} {st : IRState}
    {m : VarMap} {args : List MonoAtom} (mc : MonoMach)
    (hv : ∀ p ∈ m, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    (ha : a.operands m args) (hn : findDecl ctx.source a.name = none) :
    evalRhs ctx.source ctx.rodata env mc (.app a.name args) =
      .val (a.result st mc) (a.machine st mc) := by
  rcases a with ⟨ld, w, base, reg⟩
  cases ld
  · simp only [Access.operands] at ha
    split at ha
    all_goals try contradiction
    all_goals try (have ht' := token_value hv ha.2
                   replace ha := ha.1)
    all_goals obtain ⟨hp, hv'⟩ := ha
    all_goals have he := operand_value hv hp
    all_goals have he' := operand_value hv hv'
    all_goals simp only [evalRhs, evalAtoms, he, he', hn]
    all_goals try simp only [ht']
    all_goals change evalPrim _ _ _ _ = _
    all_goals cases w
    all_goals rfl
  · simp only [Access.operands] at ha
    split at ha
    all_goals try contradiction
    all_goals try (have ht' := token_value hv ha.2
                   replace ha := ha.1)
    all_goals have he := operand_value hv ha
    all_goals simp only [evalRhs, evalAtoms, he, hn]
    all_goals try simp only [ht']
    all_goals change evalPrim _ _ _ _ = _
    all_goals cases w
    all_goals rfl
private theorem access_run {ctx : LowerCtx} {n : LowerNode} {a : Access}
    (ha : access? ctx n = some a) (ic : IRCursor) (blk : Block)
    (hf : n.irLoc.func? ctx.target = some ic.func) (hb : ic.bid = n.irLoc.blockId)
    (hblk : findBlock? ic.func.blocks.toList ic.bid = some blk)
    (hs : ic.stmts = blk.stmts.toList.drop n.irLoc.stmtIdx) :
    ∃ rest, blk.stmts.toList.drop (n.irLoc.stmtIdx + 1) = rest ∧
      IRSegs ctx.target ic { ic with stmts := rest, st := a.apply ic.st } := by
  unfold access? at ha
  rw [hf] at ha
  dsimp only [Bind.bind, Option.bind] at ha
  rw [← hb, hblk] at ha
  dsimp only [Bind.bind, Option.bind] at ha
  cases hd : blk.stmts.toList.drop n.irLoc.stmtIdx with
  | nil => simp [hd] at ha
  | cons stmt rest =>
    simp only [hd] at ha
    split at ha
    all_goals try contradiction
    all_goals rename_i heq
    all_goals injection heq with hstmt htail
    all_goals subst stmt
    all_goals cases ha
    all_goals refine ⟨rest, ?_, IRSegs.single (.plain (hs.trans hd) rfl ?_)⟩
    all_goals try simp [List.drop_add_one_eq_tail_drop, hd]
    all_goals simp [evalIRStmt, Access.apply, show signExt16 ({ toUInt16 := OfNat.ofNat 0 } : Int16) = 0 from rfl]

private theorem sourceLoads {K : KontSpec} {ctx n ks x ms ic cs}
    (h : checkMemory ctx n = true) (hr : StateRelWith K ctx n ks x ms ic cs)
    (hp : LoadsOutsidePrivate x ms) : ObservableLoads ctx n x ic := by
  intro a ha hl i hi
  obtain ⟨code, env, k, mc, hms, hc, _, _, _, _, _, _, _, _, _, hv, _⟩ := hr
  have hc' := h
  simp only [checkMemory, Bool.and_eq_true] at hc'
  obtain ⟨_, hc'⟩ := hc'
  split at hc'
  next dst fn args body j a' hcode _ ha' =>
    have he : a' = a := Option.some.inj (ha'.symm.trans ha)
    subst a'
    split at hc'
    next => contradiction
    next s _ =>
      simp only [decide_eq_true_eq] at hc'
      obtain ⟨hfn, _, hops, _⟩ := hc'
      have haddr : args.head?.bind (evalAtom env) = some (.scalar (ic.st.vregs a.base)) := by
        simp only [Access.operands, hl] at hops
        split at hops
        all_goals try contradiction
        · exact operand_value hv hops
        · exact operand_value hv hops.1
      have hw : loadOps.lookup fn = some a.width := by
        rw [hfn]
        cases a with
        | mk ld w base reg =>
          cases ld
          · contradiction
          · cases w
            all_goals rfl
      exact hp dst fn args body env k mc a.width (ic.st.vregs a.base)
        (hms.trans (by rw [hc, hcode])) hw haddr i hi
  next => contradiction

theorem sound (ctx : LowerCtx) (n : LowerNode)
    (hABI : check ctx n = true) : NodeSimulationABI ctx n := by
  have h := (Bool.and_eq_true_iff.mp hABI).1
  simp only [checkMemory, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  next dst fn args body j a hcode hsucc ha =>
    split at h
    next => contradiction
    next s hn =>
      simp only [decide_eq_true_eq] at h
      obtain ⟨hfn, hdecl, hops, hbody, hloc, hdepth, _, hjps, hjwrite, hvars⟩ := h
      subst fn
      intro ks x ms ic cs hrel hp
      have hobs := sourceLoads (Bool.and_eq_true_iff.mp hABI).1 hrel hp.2
      obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩,
        hm, hh, hsp, hro, hv, hj⟩ := hrel
      subst ms
      rw [hc, hcode]
      have heval := access_eval (ctx := ctx) mc hv hops hdecl
      refine ⟨?_, ?_⟩
      · intro y hs
        cases hs
      · intro code' env' k' mc' hs
        cases hs with
        | letVal he =>
          cases heval.symm.trans he
          obtain ⟨rest, hrest, hseg⟩ := access_run ha ic blk hf hb hblk hstmts
          refine ⟨j, by simp [hsucc], s, ks, _, cs, hn, StackSegs.of_segs hseg cs, ?_⟩
          refine ⟨body, env.bind dst (a.result ic.st mc), k, a.machine ic.st mc, rfl,
            hbody.symm, frames hABI ha hloc hk, hdepth.depth hd, ?_, ?_, ⟨blk, hblk, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simpa [hloc, IRLoc.func?] using hf
          · simpa [hloc] using hb
          · simpa [hloc] using hrest.symm
          · cases hl : a.load
            · simpa [Access.machine, Access.apply, hl] using
                store_agree hm (ic.st.vregs a.base) a.width (ic.st.vregs a.reg)
            · simpa [Access.machine, Access.apply, hl] using hm
          · cases hl : a.load
            all_goals simpa [Access.machine, hl] using hh
          · cases hl : a.load
            all_goals simpa [Access.apply, hl, IRState.setVReg, IRState.setMem] using hsp
          · cases hl : a.load
            all_goals simpa [Access.apply, hl, IRState.setVReg, IRState.setMem] using hro
          · intro p hp
            have hpv := hvars p hp
            by_cases he : p.1 = dst
            · simp only [he, ↓reduceIte] at hpv
              refine ⟨a.result ic.st mc, by simp [MonoEnv.bind, he], ?_⟩
              rw [hpv]
              have hload (hl : a.load = true) :
                  loadBytes mc.mem (ic.st.vregs a.base) a.width =
                    loadBytes ic.st.mem (ic.st.vregs a.base) a.width :=
                loadBytes_congr_bytes _ _ _ _ _ (fun k hk => hm _ (hobs a ha hl k hk))
              cases hl : a.load
              all_goals simp [Access.rep, Access.result, Access.apply, hl, okVal,
                VarRep.Matches, VarRep.MatchesList, hload]
            · simp only [he, ↓reduceIte] at hpv
              obtain ⟨v, hev, hmatch⟩ := hv p hpv.1
              refine ⟨v, by simpa [MonoEnv.bind, he] using hev, ?_⟩
              change p.2.Matches (a.apply ic.st) v
              cases hl : a.load
              all_goals simp only [Access.apply, hl, Bool.false_eq_true, ↓reduceIte]
              · exact matches_regs (s := ic.st)
                  (t := ic.st.setMem (storeBytes ic.st.mem (ic.st.vregs a.base) a.width (ic.st.vregs a.reg)))
                  rfl p.2 v hmatch
              · exact matches_write _ _ _ _ v (hpv.2 hl) hmatch
          · have hj' := jp_subset hjps hj
            change JpEnvRel ctx s.jpMap env.jps (a.apply ic.st)
            cases hl : a.load
            all_goals simp only [Access.apply, hl, Bool.false_eq_true, ↓reduceIte]
            · exact jp_regs (s := ic.st) rfl hj'
            · exact jp_write (hjwrite hl) hj' _
        | letCall he => cases heval.symm.trans he
  next => contradiction


end MemoryLift
/-- Entry/helper kinds make resolved function identity determine its optional label. -/
def checkFunctionKinds (p : Program) : Bool :=
  p.entry.isEntry && p.helpers.toList.all (fun f => !f.isEntry)

private theorem resolved_label {p : Program} (hk : checkFunctionKinds p = true)
    {a b : IRLoc} {f : Func} (ha : a.func? p = some f) (hb : b.func? p = some f) :
    a.helperLabel? = b.helperLabel? := by
  obtain ⟨he, hh⟩ := Bool.and_eq_true_iff.mp hk
  have helper_kind : ∀ l g, findHelper? p.helpers.toList l = some g → g.isEntry = false := by
    intro l g hg
    have hm := List.mem_of_find?_eq_some hg
    simpa using List.all_eq_true.mp hh g hm
  have helper_label : ∀ l g, findHelper? p.helpers.toList l = some g → g.labelPrefix = l := by
    intro l g hg
    exact eq_of_beq (List.find?_some (p := fun f : Func => f.labelPrefix == l) hg)
  cases hla : a.helperLabel? with
  | none =>
    simp only [IRLoc.func?, hla, Option.some.injEq] at ha
    subst f
    cases hlb : b.helperLabel? with
    | none => rfl
    | some l =>
      simp only [IRLoc.func?, hlb] at hb
      have hf := helper_kind l p.entry hb
      simp [he] at hf
  | some l =>
    simp only [IRLoc.func?, hla] at ha
    cases hlb : b.helperLabel? with
    | none =>
      simp only [IRLoc.func?, hlb, Option.some.injEq] at hb
      subst f
      have hf := helper_kind l p.entry ha
      simp [he] at hf
    | some r =>
      simp only [IRLoc.func?, hlb] at hb
      exact congrArg some ((helper_label l f ha).symm.trans (helper_label r f hb))

/-- Scalar returns can only discharge a scalar-mode ABI frame. -/
def checkHelperReturnABI (ctx : LowerCtx) (n : LowerNode) : Bool :=
  LowerHelpers.checkHelperReturn ctx n && decide (modeOf ctx n.irLoc.helperLabel? = none)

theorem checkHelperReturnABI_sound (ctx : LowerCtx) (n : LowerNode)
    (hkind : checkFunctionKinds ctx.target = true)
    (hABI : checkHelperReturnABI ctx n = true) : NodeSimulationABI ctx n := by
  obtain ⟨h, hscalar⟩ := Bool.and_eq_true_iff.mp hABI
  have hscalar' := of_decide_eq_true hscalar
  simp only [LowerHelpers.checkHelperReturn, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hdepth⟩, hedges⟩, h⟩ := h
  have hpositive : ∃ d, n.callDepth? = some (d + 1) := by
    cases heq : n.callDepth? with
    | none => simp [heq] at hdepth
    | some depth =>
      cases depth with
      | zero => simp [heq] at hdepth
      | succ d => exact ⟨d, rfl⟩
  obtain ⟨d, hpositive⟩ := hpositive
  split at h
  next v hcode =>
    obtain ⟨⟨r, a⟩, hsite⟩ := Option.isSome_iff_exists.mp h
    intro ks x ms ic cs hrel _
    obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb,
      ⟨blk, hblk, hstmts⟩, hm, hh, hsp, hro, hv, hj⟩ := hrel
    change Frames ctx x (modeOf ctx n.irLoc.helperLabel?) ic.st k ks cs at hk
    rw [hscalar'] at hk
    obtain ⟨ce, rv, heval, hseg, hret⟩ := scalarReturn_run hsite ic blk hf hb hblk hstmts hv
    subst ms
    rw [hc, hcode]
    refine ⟨?_, ?_⟩
    · intro y hstep
      cases hstep with
      | retTop he =>
        have hlength : ks.length = d + 1 := hd _ hpositive
        cases hk with
        | nil => simp at hlength
    · intro code' env' k' mc' hstep
      cases hstep with
      | @retFrame _ _ dst _ e0 _ _ _ he =>
        rw [heval] at he
        cases he
        cases hk with
        | @cons m st dst body e0 k fr ks caller cs parent hw _ hkont =>
          change ScalarWait ctx x dst code' e0 fr caller ks.length ∧
            (IRLoc.mk parent caller.bid 0).func? ctx.target = some caller.func ∧
            (∀ sg r, modeOf ctx parent = some sg → fr.dst? = some r → sg.out ≠ r) at hw
          obtain ⟨hw, hparent, hout⟩ := hw
          obtain ⟨lbl, args, rest, s, hcall, hs, hbody, hfunc, hb', hrest,
            hstack, hro', hvars, hjps, hdepth, hdst, hprotected⟩ := hw
          have hlabel : s.irLoc.helperLabel? = parent := resolved_label hkind hfunc hparent
          have hj : fr.retNode ∈ n.succs := by
            have hlt := Array.getElem?_eq_some_iff.mp hs
            exact List.contains_iff_mem.mp (hedges fr.retNode (List.mem_range.mpr hlt.1))
          have hkret : abiK ctx s x (callRet caller fr.dst? rest rv ic.st.mem ic.env) k' ks cs := by
            change Frames ctx x (modeOf ctx s.irLoc.helperLabel?) _ k' ks cs
            rw [hlabel]
            apply Frames.transport hkont
            intro sg hsg
            cases hr : fr.dst? with
            | none => rfl
            | some rd =>
              simp [callRet, hostResult, IRState.setVReg, IRState.setMem, hout sg rd hsg hr]
          refine ⟨fr.retNode, hj, s, ks, callRet caller fr.dst? rest rv ic.st.mem ic.env, cs,
            hs, (StackSegs.of_segs hseg _).trans (.step (.pop hcall hret) (.refl _)), ?_⟩
          refine ⟨_, _, _, _, rfl, hbody.symm, hkret, hdepth, hfunc, hb'.symm,
            ?_, ?_, hh, ?_, ?_, ?_, ?_⟩
          · obtain ⟨b, hb, htail⟩ := hrest
            exact ⟨b, hb, htail⟩
          · cases fr.dst?
            all_goals exact hm
          · cases fr.dst?
            all_goals exact hstack
          · cases fr.dst?
            all_goals exact hro'
          · intro p hp
            by_cases he : p.1 = dst
            · obtain ⟨r, hr, hrep⟩ := hdst p hp he
              refine ⟨.scalar rv, by simp [MonoEnv.bind, he], ?_⟩
              simp [callRet, hostResult, hr, hrep, VarRep.Matches, IRState.setVReg]
            · obtain ⟨val, hval, hmatch⟩ := hvars p hp he
              refine ⟨val, by simpa [MonoEnv.bind, he] using hval, ?_⟩
              cases hr : fr.dst? with
              | none => exact matches_mem caller.st ic.st.mem p.2 val hmatch
              | some r =>
                exact matches_write r rv _ p.2 val ((hprotected r hr).1 p hp he)
                  (matches_mem caller.st ic.st.mem p.2 val hmatch)
          · cases hr : fr.dst? with
            | none => exact jp_mem hjps ic.st.mem
            | some r => exact jp_write (hprotected r hr).2 (jp_mem hjps ic.st.mem) rv
  next => contradiction

theorem checkRootBindingABI_sound (m : MonoProgram) (ro : MonoRodata) (p : Program)
    (c : LowerCert) (h : LowerEndToEnd.checkRootBinding m ro p c = true) :
    EntryRelWith abiK ⟨m, ro, p, c⟩ := by
  unfold LowerEndToEnd.checkRootBinding at h
  cases hd : findDecl m m.entry with
  | none => simp [hd] at h
  | some d =>
    cases hp : d.params with
    | nil => simp [hd, hp] at h
    | cons q rest =>
      cases rest with
      | nil =>
        cases hn : c.nodes[c.entry]? with
        | none => simp [hd, hp, hn] at h
        | some n =>
          simp only [hd, hp, hn, Bool.and_eq_true, decide_eq_true_eq,
            Option.isSome_iff_exists, List.all_eq_true] at h
          obtain ⟨⟨⟨⟨⟨⟨⟨hparams, hsrc⟩, hir⟩, hjp⟩, hsite⟩, hdepth⟩, hblk⟩, hvars⟩ := h
          intro x code env k mc hinit
          have hinit' : MonoState.init m x =
              .running d.body (MonoEnv.empty.bind q (.scalar x.ptr)) []
                ⟨x.initMem, x.hostState, x.initStackSp⟩ := by
            simp [MonoState.init, hd, hp, bindAll]
          rw [hinit'] at hinit
          cases hinit
          obtain ⟨blk, hblk'⟩ := hblk
          refine ⟨blk, hblk', n, hn, ?_⟩
          refine ⟨d.body, MonoEnv.empty.bind q (.scalar x.ptr), [],
            ⟨x.initMem, x.hostState, x.initStackSp⟩, rfl, hsrc.symm, ?_, ?_, ?_, ?_,
            ⟨blk, hblk', ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [abiK, hir, modeOf]
            exact Frames.nil
          · intro dd hdd
            cases hdepth' : n.callDepth? with
            | none => simp [hdepth'] at hdd
            | some dd' =>
              cases dd' with
              | zero =>
                have hdd'' : dd = 0 := by
                  have he := Option.some.inj (hdepth'.symm.trans hdd)
                  exact he.symm
                rw [hdd'']
                rfl
              | succ dd'' =>
                simp [hdepth'] at hdepth
          · simp [hir, IRLoc.func?, initCursor]
          · simp [hir, initCursor]
          · simp [hir, initCursor]
          · intro a _
            simp [initCursor, initFuncIRState]
          · rfl
          · simp [initCursor, initFuncIRState]
          · simp [initCursor, initFuncIRState]
          · intro e he
            obtain ⟨he1, he2⟩ := hvars e he
            refine ⟨.scalar x.ptr, ?_, ?_⟩
            · simp [MonoEnv.bind, he1]
            · rw [he2]
              simp [VarRep.Matches, initCursor, initFuncIRState, bindParallelVals,
                hparams]
          · rw [hjp]
            exact JpEnvRel.nil _ _ _
      | cons q' rest' => simp [hd, hp] at h


/-- Complete syntax dispatcher. The ABI composition below checks which lifts are available. -/
def validateLowerNodeABI (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.rule with
  | .val => LowerValue.checkValue ctx n
  | .layout => LowerLayout.checkLayout ctx n || checkLayoutABI ctx n
  | .scalar => LowerScalar.checkScalar ctx n
  | .arith => false
  | .mem => LowerMemory.checkMemory ctx n
  | .syscall => LowerEffects.checkSyscall ctx n
  | .rodata => LowerRodata.checkRodataGet ctx n
  | .control => LowerControl.checkControl ctx n
  | .ret => LowerReturn.checkReturn ctx n
  | .zeroFold => LowerFold.checkZeroFold ctx n
  | .inline => LowerInline.checkInline ctx n || LowerInline.checkTailCall ctx n ||
      LowerInline.checkInlineRet ctx n
  | .helperCall => LowerHelpers.checkHelperCall ctx n || checkFallibleCall ctx n
  | .helperRet => LowerHelpers.checkHelperReturn ctx n
  | .argPack => checkArgPack ctx n
  | .fallibleRet => checkFallibleReturn ctx n
  | .arithDiamond => LowerArithmetic.checkArithmeticDiamond ctx n

/-- Conservative ABI lift gate. Unlifted rules remain available on the legacy path. -/
def checkABICore (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.rule with
  | .val => checkValueABI ctx n
  | .layout => (LayoutLift.checkLayoutLocal ctx n && checkActionABI ctx n) || checkLayoutABI ctx n
  | .scalar => ScalarLift.check ctx n
  | .mem => MemoryLift.check ctx n
  | .helperCall => checkScalarHelperCallABI ctx n || checkFallibleCall ctx n
  | .helperRet => checkHelperReturnABI ctx n
  | .argPack => checkArgPack ctx n
  | .fallibleRet => checkFallibleReturn ctx n
  | .ret => LowerReturn.checkReturn ctx n
  | _ => false

theorem checkABICore_sound (ctx : LowerCtx) (n : LowerNode)
    (hkind : checkFunctionKinds ctx.target = true) (hn : n ∈ ctx.cert.nodes.toList)
    (h : checkABICore ctx n = true) : NodeSimulationABI ctx n := by
  cases hr : n.rule with
  | val => exact checkValueABI_sound ctx n (by simpa [checkABICore, hr] using h)
  | layout =>
    have hl : (LayoutLift.checkLayoutLocal ctx n && checkActionABI ctx n) ||
        checkLayoutABI ctx n = true := by simpa [checkABICore, hr] using h
    obtain hlocal | hctor := Bool.or_eq_true_iff.mp hl
    · exact LayoutLift.sound ctx n (Bool.and_eq_true_iff.mp hlocal)
    · exact scratch_simulation (checkLayoutABI_sound ctx n hctor)
  | scalar => exact ScalarLift.check_sound ctx n (by simpa [checkABICore, hr] using h)
  | mem => exact MemoryLift.sound ctx n (by simpa [checkABICore, hr] using h)
  | helperCall =>
    have hc : checkScalarHelperCallABI ctx n || checkFallibleCall ctx n = true := by
      simpa [checkABICore, hr] using h
    obtain hs | hf := Bool.or_eq_true_iff.mp hc
    · exact checkScalarHelperCallABI_sound ctx n hs
    · exact scratch_simulation (checkFallibleCall_sound ctx n hn hf)
  | helperRet => exact checkHelperReturnABI_sound ctx n hkind (by simpa [checkABICore, hr] using h)
  | argPack => exact scratch_simulation (checkArgPack_sound ctx n hn (by simpa [checkABICore, hr] using h))
  | fallibleRet => exact scratch_simulation (checkFallibleReturn_sound ctx n (by simpa [checkABICore, hr] using h))
  | ret => exact checkReturnABI_sound ctx n (by simpa [checkABICore, hr] using h)
  | _ => simp [checkABICore, hr] at h

/-- Preserve the legacy validator and additionally accept the proven ABI core. -/
def validateLowerProgramABI (m : MonoProgram) (ro : MonoRodata) (p : Program)
    (cert : LowerCert) : Bool :=
  LowerEndToEnd.validateLowerProgram m ro p cert ||
    (checkMonoProgram m && checkProgramCFG p && OptimizeProofs.certifyLoweredProg p &&
      checkRodataCert p p.rodataTables && checkFunctionKinds p &&
      LowerEndToEnd.checkRootBinding m ro p cert && checkNodeLinksABI ⟨m, ro, p, cert⟩ &&
      cert.nodes.toList.all (fun n =>
        validateLowerNodeABI ⟨m, ro, p, cert⟩ n && checkABICore ⟨m, ro, p, cert⟩ n))

/-- Scratch ownership is required only at source states reachable from the real entry. -/
def ReachableScratch (priv : Input → Ptr → Prop) (ctx : LowerCtx) : Prop :=
  ∀ x s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
    ABIScratch ctx { x with privateRegion := priv x } s

/-- Kernel composition with an explicit input-dependent lowering scratch policy. -/
theorem validateLowerProgramABI_sound (m : MonoProgram) (ro : MonoRodata) (p : Program)
    (cert : LowerCert) (priv : Input → Ptr → Prop)
    (h : validateLowerProgramABI m ro p cert = true)
    (hscratch : ReachableScratch priv ⟨m, ro, p, cert⟩)
    (haccess : ∀ x s, MonoStepStar m ro (MonoState.init m x) s →
      LowerMemory.LoadsOutsidePrivate { x with privateRegion := priv x } s) :
    LowerRefinesOutside priv m ro p := by
  obtain hlegacy | habi := Bool.or_eq_true_iff.mp h
  · exact lowerRefines_weaken (LowerEndToEnd.validateLowerProgram_sound m ro p cert hlegacy) priv
  · simp only [Bool.and_eq_true, List.all_eq_true] at habi
    obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hkind⟩, hroot⟩, hlinks⟩, hnodes⟩ := habi
    have hentry := checkRootBindingABI_sound m ro p cert hroot
    have hsim : ∀ n ∈ cert.nodes.toList, NodeSimulationABI ⟨m, ro, p, cert⟩ n := by
      intro n hn
      exact checkABICore_sound _ n hkind hn (hnodes n hn).2
    intro x y hsource
    let xa : Input := { x with privateRegion := priv x }
    have _hgraph := checkNodeLinksABI_graph ⟨m, ro, p, cert⟩ hlinks
    obtain ⟨z, hz, ho⟩ := simulation_compose_with abi_empty (ABIInvariant ⟨m, ro, p, cert⟩)
      ⟨m, ro, p, cert⟩ hentry hsim xa y hsource
      (fun state hs => ⟨hscratch x state hs, haccess x state hs⟩)
    exact ⟨z, hz, ho⟩

open LeanSVM.Compiler.LowerHelperABI.Examples

/-- The existing six-argument fixture now passes whole-program ABI validation. -/
theorem packed_program_accepted :
    validateLowerProgramABI sixSrc [] (sixIR (-8)) (sixCtx (-8)).cert = true := by decide

theorem payload_success_program_accepted :
    validateLowerProgramABI (fallSrc 0) [] (fallIR 0 (-8)) (fallCtx 0 (-8)).cert = true := by decide

theorem payload_error_program_accepted :
    validateLowerProgramABI (fallSrc 1) [] (fallIR 1 (-8)) (fallCtx 1 (-8)).cert = true := by decide

theorem unit_program_accepted :
    validateLowerProgramABI unitCtx.source [] unitCtx.target unitCtx.cert = true := by decide

/-- A wrong reload displacement is rejected even though the mutated CFG is valid. -/
theorem result_offset_mutation_rejected :
    checkProgramCFG (fallIR 1 (-16)) = true ∧
    validateLowerProgramABI (fallSrc 1) [] (fallIR 1 (-16)) (fallCtx 1 (-8)).cert = false := by decide

def changedTag : Program :=
  { fallIR 1 (-8) with helpers := #[fallHelper 0] }

theorem tag_mutation_rejected :
    validateLowerProgramABI (fallSrc 1) [] changedTag (fallCtx 1 (-8)).cert = false := by decide

def changedPayload : Program :=
  { fallIR 1 (-8) with helpers := #[{ fallHelper 1 with blocks := #[
    ⟨0, #[], #[.store .b8 1 8 1, .constImm 2 1], .ret 2⟩] }] }

theorem payload_mutation_rejected :
    validateLowerProgramABI (fallSrc 1) [] changedPayload (fallCtx 1 (-8)).cert = false := by decide

theorem packed_overlap_mutation_rejected :
    validateLowerProgramABI sixSrc [] (sixIR (-12)) (sixCtx (-8)).cert = false := by decide

/-- A scalar helper is called while a fallible helper's output pointer is suspended. -/
def nestedSource : MonoProgram :=
  ⟨`entry, [⟨`entry, [0], fallEntry⟩,
    ⟨`fall, [10], .letBind 12 (.app `identity [.var 10]) (fallBody 1)⟩,
    ⟨`identity, [20], .ret 20⟩]⟩

def nestedTarget : Program :=
  { fallIR 1 (-8) with helpers := #[
      { fallHelper 1 with blocks := #[⟨0, #[],
        #[.call (some 3) "identity" #[0], .store .b8 1 8 0, .constImm 2 1], .ret 2⟩] },
      { name := "identity", labelPrefix := "identity", isEntry := false, params := #[0]
        blocks := #[⟨0, #[], #[], .ret 0⟩] }] }

def nestedCall : LowerNode :=
  { layoutN 1 with
    srcCode := .letBind 12 (.app `identity [.var 10]) (fallBody 1)
    rule := .helperCall, succs := [5, 6] }

def nestedCert : LowerCert :=
  ⟨#[callN, nestedCall,
      { retN 1 with irLoc := ⟨some "fall", 0, 1⟩, succs := List.range 7 }, okN, errN,
      { id := 5, srcCode := .ret 20, irLoc := ⟨some "identity", 0, 0⟩
        varMap := [(20, .reg 0)], jpMap := [], callDepth? := some 2
        rule := .helperRet, succs := List.range 7 },
      { layoutN 1 with
        id := 6
        irLoc := ⟨some "fall", 0, 1⟩
        varMap := [(10, .reg 0), (12, .reg 3)] }],
    0, #[⟨`fall, "fall", 1⟩, ⟨`identity, "identity", 5⟩]⟩

theorem nested_scalar_program_accepted :
    validateLowerProgramABI nestedSource [] nestedTarget nestedCert = true := by decide

/-- A scalar return destination cannot overwrite its enclosing fallible output pointer. -/
def clobberedOutput : Program :=
  { nestedTarget with
    helpers := nestedTarget.helpers.set! 0
      { fallHelper 1 with
        blocks := #[⟨0, #[],
          #[.call (some 1) "identity" #[0], .store .b8 1 8 0, .constImm 2 1], .ret 2⟩] } }

theorem output_pointer_mutation_rejected :
    validateLowerProgramABI nestedSource [] clobberedOutput nestedCert = false := by decide

/-- The legacy load/add/store program remains accepted. -/
theorem memory_program_accepted :
    validateLowerProgramABI LowerEndToEnd.witSource [] LowerEndToEnd.witTarget
      LowerEndToEnd.witCert = true := by decide

/-- Entry-block parameter and rodata-table structural checks remain enforced on the ABI path. -/
def malformedEntryParams : Program :=
  let v := fallIR 1 (-8)
  { v with entry := { v.entry with
      blocks := v.entry.blocks.set! 0 { v.entry.blocks[0]'(by decide) with params := #[99] } } }

def malformedRodataTable : Program :=
  { fallIR 1 (-8) with rodataTables := #[⟨0, 8, 8⟩] }

theorem malformed_entry_params_rejected :
    OptimizeProofs.certifyLoweredProg malformedEntryParams = false ∧
    validateLowerProgramABI (fallSrc 1) [] malformedEntryParams (fallCtx 1 (-8)).cert = false := by
  decide

theorem malformed_rodata_table_rejected :
    checkRodataCert malformedRodataTable malformedRodataTable.rodataTables = false ∧
    validateLowerProgramABI (fallSrc 1) [] malformedRodataTable (fallCtx 1 (-8)).cert = false := by
  decide

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerABIEndToEnd."

end LeanSVM.Compiler.LowerABIEndToEnd
