import LeanSVM.Compiler.LowerABIOrdinary
import LeanSVM.Compiler.LowerPairJoinReturn

namespace LeanSVM.Compiler.LowerABIEndToEnd

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerValue LeanSVM.Compiler.LowerLayout
open LeanSVM.Compiler.LowerHelpers LeanSVM.Compiler.LowerHelpers.Support
open LeanSVM.Compiler.LowerHelperABI LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.LowerScratchObs
open LeanSVM.Compiler.LowerRegFacts

attribute [local instance] instDecidableEqVarRep instDecidableEqMonoCode

theorem ordinary_simulation {ctx n} (h : OrdinaryLift.NodeSimulation ctx n) :
    NodeSimulationABI ctx n :=
  fun ks x ms ic cs hr _ => h ks x ms ic cs hr True.intro

/-- Pure source control changes keep the target cursor unchanged. -/
def checkControlZero (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .control && match n.srcCode with
  | .cases d alts dflt => LowerControl.checkFold ctx n d alts dflt
  | .jp j ps jb body => LowerControl.checkJp ctx n j ps jb body
  | _ => false

theorem controlZero_sound {ctx n} (h : checkControlZero ctx n = true) : NodeSimulationABI ctx n := by
  obtain ⟨_, h⟩ := Bool.and_eq_true_iff.mp h
  apply ordinary_simulation
  cases hc : n.srcCode with
  | cases d alts dflt =>
    exact OrdinaryLift.Control.checkFold_sound hc (by simpa only [hc] using h)
  | jp j ps jb body =>
    exact OrdinaryLift.Control.checkJp_sound hc (by simpa only [hc] using h)
  | _ => simp [hc] at h

/-- Control edges retain every live ABI output pointer through parallel binding. -/
def checkControlABI (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkControlZero ctx n ||
    ((OrdinaryLift.Control.checkControl ctx n && OrdinaryLift.checkJumpSafe ctx n) &&
      pendingNotAt ctx n.kont.site n.irLoc)

theorem checkControlABI_sound (ctx : LowerCtx) (n : LowerNode)
    (h : checkControlABI ctx n = true) : NodeSimulationABI ctx n := by
  obtain hz | h := Bool.or_eq_true_iff.mp h
  · exact controlZero_sound hz
  · obtain ⟨h, hg⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hc, hs⟩ := Bool.and_eq_true_iff.mp h
    letI : OrdinaryLift.JumpGuard ctx n := ⟨hs, hg⟩
    exact ordinary_simulation (OrdinaryLift.Control.checkControl_sound ctx n hc)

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
  LowerHelpers.checkHelperReturn ctx n &&
    decide (modeOf ctx n.irLoc.helperLabel? = none ∧ scalarizedOkLabel ctx n.irLoc.helperLabel? = false)

theorem checkHelperReturnABI_sound (ctx : LowerCtx) (n : LowerNode)
    (hkind : checkFunctionKinds ctx.target = true)
    (hABI : checkHelperReturnABI ctx n = true) : CoreSimulationABI ctx n := by
  obtain ⟨h, hscalar⟩ := Bool.and_eq_true_iff.mp hABI
  have hscalarFacts := of_decide_eq_true hscalar
  have hscalar' := hscalarFacts.1
  simp only [LowerHelpers.checkHelperReturn, LowerHelpers.canonicalReturnCoverage_iff, Bool.and_eq_true,
    List.all_eq_true] at h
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
          have hkret : LowerHelperABI.abiK ctx s x (callRet caller fr.dst? rest rv ic.st.mem ic.env) k' ks cs := by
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

/-- Legacy hardware frames may resume only at a direct continuation site. -/
def checkDirectBody (ctx : LowerCtx) (body : MonoCode) : Bool :=
  ctx.cert.nodes.toList.all (fun t => if t.srcCode = body then
      decide (t.kont = .direct none ∧ scalarizedOkLabel ctx t.irLoc.helperLabel? = false) else true)

/-- Legacy lifts require an ordinary continuation and exclude every label that can receive
    a suspended frame. The scalar call/return lifts handle those labels separately. -/
def checkBaseABI (ctx : LowerCtx) (n : LowerNode) : Bool :=
  (!suspendedLabel ctx n.irLoc.helperLabel? && !scalarizedOkLabel ctx n.irLoc.helperLabel? &&
    n.succs.all (fun j => match ctx.cert.nodes[j]? with
      | some t => !scalarizedOkLabel ctx t.irLoc.helperLabel?
      | none => false)) &&
    (decide (n.kont = .direct none) && match n.srcCode with
  | .letBind _ _ body =>
    n.succs.all (fun j => match ctx.cert.nodes[j]? with
      | none => false
      | some t => decide (t.kont = .direct none)) && checkDirectBody ctx body
  | .ret _ => true
  | _ => false)

private theorem directBody_sound {ctx body}
    (h : checkDirectBody ctx body = true) {j : Nat} {t : LowerNode}
    (ht : ctx.cert.nodes[j]? = some t) (hb : t.srcCode = body) :
    t.kont = .direct none ∧ scalarizedOkLabel ctx t.irLoc.helperLabel? = false := by
  have hm := Array.mem_toList_iff.mpr (Array.mem_of_getElem? ht)
  have hg := List.all_eq_true.mp h t hm
  simpa only [hb, ↓reduceIte, decide_eq_true_eq] using hg

theorem base_simulation {ctx n} (h : checkBaseABI ctx n = true)
    (sim : CoreSimulationABI ctx n) : NodeSimulationABI ctx n := by
  obtain ⟨hlabel, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hmode, hguard⟩ := Bool.and_eq_true_iff.mp h
  have hmode' := of_decide_eq_true hmode
  intro ks x ms ic cs hr hp
  obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb, hl, hm, hh, hsp, hro, hv, hj⟩ := hr
  change ABIFramesScoped ctx x _ _ n.irLoc.helperLabel? n.kont k ks cs at hk
  rw [hmode'] at hk
  cases hk with
  | base hk hdirect hok =>
    have core : StateRelWith LowerHelperABI.abiK ctx n ks x ms ic cs :=
      ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb, hl, hm, hh, hsp, hro, hv, hj⟩
    have hs := sim ks x ms ic cs core hp
    refine ⟨hs.1, ?_⟩
    intro code' env' k' mc' hstep
    obtain ⟨j, hj, t, ks', ic', cs', ht, hsegs, hrel⟩ := hs.2 _ _ _ _ hstep
    obtain ⟨c, e, kk, mm, he, hcode, hk', hd', hf', hb', hl', hm', hh', hsp', hro', hv', hj'⟩ := hrel
    cases he
    have hfacts : t.kont = .direct none ∧ DirectKont ctx k' := by
      rw [hms, hc] at hstep
      cases hsrc : n.srcCode with
      | letBind dst rhs body =>
        simp only [hsrc, Bool.and_eq_true] at hguard
        have htmode : t.kont = .direct none := by
          have hg := List.all_eq_true.mp hguard.1 j hj
          simpa only [ht, decide_eq_true_eq] using hg
        refine ⟨htmode, ?_⟩
        rw [hsrc] at hstep
        cases hstep with
        | letVal _ => exact hdirect
        | letCall _ =>
          intro d b e hmem r s hs hbody
          rcases List.mem_cons.mp hmem with hhead | htail
          · cases hhead
            exact directBody_sound hguard.2 hs hbody
          · exact hdirect d b e htail r s hs hbody
      | ret v =>
        rw [hsrc] at hstep
        cases hstep with
        | retFrame _ =>
          refine ⟨?_, ?_⟩
          · exact (hdirect _ _ _ (List.mem_cons_self ..) j t ht hcode.symm).1
          · intro d b e hm r s hs hbody
            exact hdirect d b e (List.mem_cons_of_mem _ hm) r s hs hbody
      | _ => simp [hsrc] at hguard
    refine ⟨j, hj, t, ks', ic', cs', ht, hsegs, ?_⟩
    refine ⟨_, _, _, _, rfl, hcode, ?_, hd', hf', hb', hl', hm', hh', hsp', hro', hv', hj'⟩
    change ABIFramesScoped ctx x _ _ t.irLoc.helperLabel? t.kont _ _ _
    rw [hfacts.1]
    apply ABIFramesScoped.base hk' hfacts.2
    have hg := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hlabel).2 j hj
    simpa [ht] using hg
  | scalarCall _ hl _ _ _ _ _ _ => simp [hl] at hlabel
  | okCall _ hl _ _ _ _ _ => simp [hl] at hlabel

/-- Pop either an ordinary scalar frame or a frame that suspended local recursion. -/
private theorem scalar_frames_pop {ctx x ic label dst body env k ks cs}
    (hkind : checkFunctionKinds ctx.target = true)
    (hok : scalarizedOkLabel ctx label = false)
    (h : ABIFramesScoped ctx x none ic label (.direct none) (.call dst body env :: k) ks cs) :
    ∃ fr ks' caller cs' t,
      ks = fr :: ks' ∧ cs = caller :: cs' ∧
      ScalarWait ctx x dst body env fr caller ks'.length ∧
      ctx.cert.nodes[fr.retNode]? = some t ∧
      (∀ l, Pending ctx t.kont.site l → ¬ l.AtCursor ctx.target caller) ∧
      (∀ sg r, modeOf ctx t.irLoc.helperLabel? = some sg → fr.dst? = some r → sg.out ≠ r) ∧
      ABIFramesScoped ctx x (modeOf ctx t.irLoc.helperLabel?) caller
        t.irLoc.helperLabel? t.kont k ks' cs' := by
  cases h with
  | base hk hdirect hok =>
    cases hk with
    | @cons _ _ _ _ _ _ fr ks caller cs parent hw _ hrest =>
      obtain ⟨hw, hparent, hout⟩ := hw
      obtain ⟨lbl, args, rest, t, hcall, ht, hb, hf, hwait⟩ := hw
      have hl := resolved_label hkind hf hparent
      refine ⟨fr, ks, caller, cs, t, rfl, rfl, ?_, ht, ?_, ?_, ?_⟩
      · exact ⟨lbl, args, rest, t, hcall, ht, hb, hf, hwait⟩
      · rw [(hdirect dst body env (List.mem_cons_self ..) fr.retNode t ht hb).1]
        intro l hl
        cases hl
      · simpa [hl] using hout
      · rw [(hdirect dst body env (List.mem_cons_self ..) fr.retNode t ht hb).1, hl]
        refine .base hrest (fun d b e hm => hdirect d b e (List.mem_cons_of_mem _ hm)) ?_
        simpa [hl] using (hdirect dst body env (List.mem_cons_self ..) fr.retNode t ht hb).2
  | scalarCall _ _ _ hw ht hg hp hrest => exact ⟨_, _, _, _, _, rfl, rfl, hw, ht, hg, hp, hrest⟩
  | okCall _ hl _ _ _ _ _ => simp [hok] at hl

/-- Scalar returns restore the saved continuation, including suspended loop frames. -/
def checkScalarReturnLift (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkHelperReturnABI ctx n && decide (n.kont = .direct none)

theorem checkScalarReturnLift_sound (ctx : LowerCtx) (n : LowerNode)
    (hkind : checkFunctionKinds ctx.target = true)
    (hABI : checkScalarReturnLift ctx n = true) : NodeSimulationABI ctx n := by
  obtain ⟨hABI, hmode⟩ := Bool.and_eq_true_iff.mp hABI
  have hmode' := of_decide_eq_true hmode
  obtain ⟨h, hscalar⟩ := Bool.and_eq_true_iff.mp hABI
  have hscalarFacts := of_decide_eq_true hscalar
  have hscalar' := hscalarFacts.1
  simp only [LowerHelpers.checkHelperReturn, LowerHelpers.canonicalReturnCoverage_iff, Bool.and_eq_true,
    List.all_eq_true] at h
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
    change ABIFramesScoped ctx x (modeOf ctx n.irLoc.helperLabel?) ic n.irLoc.helperLabel? n.kont k ks cs at hk
    rw [hmode'] at hk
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
        | base h _ _ =>
          cases h
          simp at hlength
    · intro code' env' k' mc' hstep
      cases hstep with
      | @retFrame _ _ dst _ e0 _ _ _ he =>
        rw [heval] at he
        cases he
        obtain ⟨fr, ks, caller, cs, s, rfl, rfl, hw, hs, hguard, hout, hkont⟩ :=
          scalar_frames_pop hkind hscalarFacts.2 hk
        obtain ⟨lbl, args, rest, s', hcall, hs', hbody, hfunc, hb', hrest,
          hstack, hro', hvars, hjps, hdepth, hdst, hprotected⟩ := hw
        cases Option.some.inj (hs.symm.trans hs')
        have hj : fr.retNode ∈ n.succs := by
          have hlt := Array.getElem?_eq_some_iff.mp hs
          exact List.contains_iff_mem.mp (hedges fr.retNode (List.mem_range.mpr hlt.1))
        have hkret : abiK ctx s x (callRet caller fr.dst? rest rv ic.st.mem ic.env) k' ks cs := by
          change ABIFramesScoped ctx x (modeOf ctx s.irLoc.helperLabel?) _ s.irLoc.helperLabel? s.kont k' ks cs
          apply ABIFramesScoped.transport hkont (.call hguard hcall)
          intro sg hsg
          cases hr : fr.dst? with
          | none => rfl
          | some rd =>
            simp [hostResult, IRState.setVReg, IRState.setMem, hout sg rd hsg hr]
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

/-- Only an actual successful step may use a scalar hardware return (including erased-unit returns
    that optionally materialize a dummy constant before `.ret`). -/
def scalarizedOkReturn? (ctx : LowerCtx) (n : LowerNode)
    (facts : List RegFact := []) : Option (MonoVar × VReg × Option (VReg × UInt64)) := do
  let .ret v := n.srcCode | none
  let rep ← n.varMap.lookup? v
  let payload ← okPayload? rep
  let f ← n.irLoc.func? ctx.target
  let b ← findBlock? f.blocks.toList n.irLoc.blockId
  let .ret r := b.term | none
  let erasedMode := scalarizedOkErasedLabel ctx n.irLoc.helperLabel?
  let boolMode := scalarizedOkBoolLabel ctx n.irLoc.helperLabel?
  if erasedMode then
    if payload == .erased then
      match b.stmts.toList.drop n.irLoc.stmtIdx with
      | [] => some (v, r, none)
      | [.constImm d c] => if d == r then some (v, r, some (d, c)) else none
      | _ => none
    else none
  else if b.stmts.size = n.irLoc.stmtIdx && checkPayloadReturn boolMode facts payload r &&
      payloadModeCompatible boolMode payload then some (v, r, none) else none

def checkScalarizedOkReturn (ctx : LowerCtx) (n : LowerNode) (facts : List RegFact := []) : Bool :=
  decide (n.kont = .direct none ∧ modeOf ctx n.irLoc.helperLabel? = none) &&
    scalarizedOkLabel ctx n.irLoc.helperLabel? &&
    (match n.callDepth? with | some (_ + 1) => true | _ => false) &&
    canonicalReturnCoverage ctx.cert.nodes.size n.succs && (scalarizedOkReturn? ctx n facts).isSome

private theorem scalarizedOkReturn_run {ctx n v r act facts}
    (hs : scalarizedOkReturn? ctx n facts = some (v, r, act))
    (ic : IRCursor) (blk : Block)
    (hf : n.irLoc.func? ctx.target = some ic.func) (hb : ic.bid = n.irLoc.blockId)
    (hblk : findBlock? ic.func.blocks.toList ic.bid = some blk)
    (hst : ic.stmts = blk.stmts.toList.drop n.irLoc.stmtIdx)
    (hfacts : FactsHold facts ic.st)
    {env : MonoEnv} (hv : ∀ p ∈ n.varMap, ∃ val, env.vars p.1 = some val ∧ p.2.Matches ic.st val) :
    n.srcCode = .ret v ∧ ∃ ce rv val, env.vars v = some (.ctor 0 [val, .erased]) ∧
      ce.st.mem = ic.st.mem ∧ ce.env = ic.env ∧
      (if scalarizedOkErasedLabel ctx n.irLoc.helperLabel? then val = .erased
       else (okResultRep (scalarizedOkBoolLabel ctx n.irLoc.helperLabel?) r).Matches ce.st val ∧
         rv = ce.st.vregs r) ∧
      IRSegs ctx.target ic ce ∧ ce.Ret rv ce.st.mem ce.env := by
  unfold scalarizedOkReturn? at hs
  split at hs
  next v' hc =>
    cases hr : n.varMap.lookup? v' with
    | none => simp [hr] at hs
    | some rep =>
      simp only [hr, Bind.bind, Option.bind] at hs
      cases hp : okPayload? rep with
      | none => simp [hp] at hs
      | some payload =>
        simp only [hp, hf, ← hb, hblk] at hs
        split at hs
        next r' ht =>
          obtain ⟨val, hval, hm⟩ := hv _ (LowerControl.lookup_mem hr)
          have hrep : rep = .ctorTag 0 [payload, .erased] := by
            unfold okPayload? at hp
            split at hp
            next => simpa using hp
            next => contradiction
          rw [hrep] at hm
          cases val
          all_goals try simp [VarRep.Matches] at hm
          next tag vs =>
            obtain ⟨rfl, hm⟩ := hm
            cases vs with
            | nil => simp [VarRep.MatchesList] at hm
            | cons val vs =>
              cases vs with
              | nil => simp [VarRep.MatchesList] at hm
              | cons state tail =>
                cases tail
                all_goals try simp [VarRep.MatchesList] at hm
                next =>
                  have hstate : state = .erased := by
                    cases state
                    all_goals simp_all [VarRep.Matches]
                  subst state
                  cases her : scalarizedOkErasedLabel ctx n.irLoc.helperLabel? with
                  | true =>
                    simp only [her, ↓reduceIte] at hs
                    split at hs
                    next hpeq =>
                      have hpe : payload = .erased := beq_iff_eq.mp hpeq
                      subst payload
                      have hve : val = .erased := by
                        cases val
                        all_goals simp_all [VarRep.Matches]
                      subst val
                      split at hs
                      next hnil =>
                        cases hs
                        refine ⟨hc, ic, ic.st.vregs r, .erased, hval, rfl, rfl, by simp,
                          .refl _, hst.trans hnil, blk, hblk, by simp [ht, evalIRTerm], rfl, rfl⟩
                      next d c htail =>
                        split at hs
                        next hdeq =>
                          have hdr : d = r' := beq_iff_eq.mp hdeq
                          cases hs
                          refine ⟨hc, { ic with stmts := [], st := ic.st.setVReg d c }, c, .erased,
                            hval, rfl, rfl, by simp,
                            IRSegs.single (.plain (hst.trans htail) rfl rfl),
                            rfl, blk, hblk, by simp [ht, evalIRTerm, hdr, IRState.setVReg], rfl, rfl⟩
                        next => contradiction
                      next => contradiction
                    next => contradiction
                  | false =>
                    simp only [her, Bool.false_eq_true, ↓reduceIte] at hs
                    split at hs
                    next hcheck =>
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
                      obtain ⟨⟨hend, hpay⟩, hmode⟩ := hcheck
                      cases hs
                      refine ⟨hc, ic, ic.st.vregs r, val, hval, rfl, rfl,
                        by simp [payloadReturn_sound hpay hmode hfacts hm.1],
                        .refl _, ?_, blk, hblk, by simp [ht, evalIRTerm], rfl, rfl⟩
                      rw [hst, ← hend]
                      simp
                    next => contradiction
        next => contradiction
  next => contradiction

private theorem scalarizedOkReturn_simulation (ctx : LowerCtx) (n : LowerNode) (facts : List RegFact)
    (h : checkScalarizedOkReturn ctx n facts = true)
    (ks : List CallFrameRel) (x : Input) (ms : MonoState) (ic : IRCursor) (cs : List IRCursor)
    (hrel : StateRelWith abiK ctx n ks x ms ic cs) (_hInv : ABIInvariant ctx x ms)
    (hfacts : FactsHold facts ic.st) :
    (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
      ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧ ObsEq x y z) ∧
    (∀ code env k mc, MonoStep ctx.source ctx.rodata ms (.running code env k mc) →
      ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
        StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
        StateRelWith abiK ctx n' ks' x (.running code env k mc) ic' cs') := by
  simp only [checkScalarizedOkReturn, LowerHelpers.canonicalReturnCoverage_iff, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hmode, hscalar⟩, hok⟩, hdepth⟩, hedges⟩, hsite⟩ := h
  obtain ⟨⟨v, r, act⟩, hsite⟩ := Option.isSome_iff_exists.mp hsite
  have hpositive : ∃ d, n.callDepth? = some (d + 1) := by
    cases heq : n.callDepth? with
    | none => simp [heq] at hdepth
    | some depth =>
      cases depth with
      | zero => simp [heq] at hdepth
      | succ d => exact ⟨d, rfl⟩
  obtain ⟨d, hpositive⟩ := hpositive
  obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb,
    ⟨blk, hblk, hstmts⟩, hm, hh, hsp, hro, hv, hj⟩ := hrel
  change ABIFramesScoped ctx x (modeOf ctx n.irLoc.helperLabel?) ic n.irLoc.helperLabel? n.kont k ks cs at hk
  rw [hmode, hscalar] at hk
  obtain ⟨hcode, ce, rv, val, heval, hcmem, hcenv, hmatch, hseg, hret⟩ :=
    scalarizedOkReturn_run hsite ic blk hf hb hblk hstmts hfacts hv
  subst ms
  rw [hc, hcode]
  refine ⟨?_, ?_⟩
  · intro y hstep
    cases hstep with
    | retTop he =>
      have hlength : ks.length = d + 1 := hd _ hpositive
      cases hk with
      | base h _ _ =>
        cases h
        simp at hlength
  · intro code' env' k' mc' hstep
    cases hstep with
    | @retFrame _ _ dst _ e0 _ _ _ he =>
      rw [heval] at he
      cases he
      cases hk with
      | base _ _ ho => simp [hok] at ho
      | scalarCall _ _ ho _ _ _ _ _ => simp [hok] at ho
      | @okCall _ _ _ _ _ _ _ fr ks caller cs s _ _ hw hs hguard hout hkont =>
        obtain ⟨lbl, args, rest, s', hcall, hs', hbody, hfunc, hb', hrest,
          hstack, hro', hvars, hjps, hdepth, hdst, hprotected⟩ := hw
        cases Option.some.inj (hs.symm.trans hs')
        have hj : fr.retNode ∈ n.succs := by
          have hlt := Array.getElem?_eq_some_iff.mp hs
          exact List.contains_iff_mem.mp (hedges fr.retNode (List.mem_range.mpr hlt.1))
        have hkret : abiK ctx s x (callRet caller fr.dst? rest rv ce.st.mem ce.env) k' ks cs := by
          change ABIFramesScoped ctx x (modeOf ctx s.irLoc.helperLabel?) _ s.irLoc.helperLabel? s.kont k' ks cs
          apply ABIFramesScoped.transport hkont (.call hguard hcall)
          intro sg hsg
          cases hr : fr.dst? with
          | none => rfl
          | some rd =>
            simp [hostResult, IRState.setVReg, IRState.setMem, hout sg rd hsg hr]
        refine ⟨fr.retNode, hj, s, ks, callRet caller fr.dst? rest rv ce.st.mem ce.env, cs,
          hs, (StackSegs.of_segs hseg _).trans (.step (.pop hcall hret) (.refl _)), ?_⟩
        refine ⟨_, _, _, _, rfl, hbody.symm, hkret, hdepth, hfunc, hb'.symm,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · obtain ⟨b, hb, htail⟩ := hrest
          exact ⟨b, hb, htail⟩
        · rw [hcmem]
          cases fr.dst?
          all_goals exact hm
        · rw [hcenv]
          cases fr.dst?
          all_goals exact hh
        · cases fr.dst?
          all_goals exact hstack
        · cases fr.dst?
          all_goals exact hro'
        · intro p hp
          by_cases he : p.1 = dst
          · have hdp := hdst p hp he
            cases her : scalarizedOkErasedLabel ctx n.irLoc.helperLabel? with
            | true =>
              simp only [her, ↓reduceIte] at hdp hmatch
              subst val
              refine ⟨.ctor 0 [.erased, .erased], by simp [MonoEnv.bind, he], ?_⟩
              simp [hdp, VarRep.Matches, VarRep.MatchesList]
            | false =>
              simp only [her, Bool.false_eq_true, ↓reduceIte] at hdp hmatch
              obtain ⟨rd, hr, hrep⟩ := hdp
              obtain ⟨hvm, hrv⟩ := hmatch
              refine ⟨.ctor 0 [val, .erased], by simp [MonoEnv.bind, he], ?_⟩
              rw [hrep]
              have hmatch' : (okResultRep (scalarizedOkBoolLabel ctx n.irLoc.helperLabel?) rd).Matches
                  (hostResult caller.st (some rd) rv ce.st.mem) val := by
                cases hmBool : scalarizedOkBoolLabel ctx n.irLoc.helperLabel?
                all_goals cases val
                all_goals simp_all [okResultRep, VarRep.Matches, hostResult, IRState.setVReg]
              simpa [callRet, hr, VarRep.Matches, VarRep.MatchesList] using hmatch'
          · obtain ⟨val, hval, hmatch⟩ := hvars p hp he
            refine ⟨val, by simpa [MonoEnv.bind, he] using hval, ?_⟩
            cases hr : fr.dst? with
            | none => exact matches_mem caller.st ce.st.mem p.2 val hmatch
            | some r =>
              exact matches_write r rv _ p.2 val ((hprotected r hr).1 p hp he)
                (matches_mem caller.st ce.st.mem p.2 val hmatch)
        · cases hr : fr.dst? with
          | none => exact jp_mem hjps ce.st.mem
          | some r => exact jp_write (hprotected r hr).2 (jp_mem hjps ce.st.mem) rv

theorem checkScalarizedOkReturn_sound (ctx : LowerCtx) (n : LowerNode)
    (h : checkScalarizedOkReturn ctx n = true) : NodeSimulationABI ctx n := by
  intro ks x ms ic cs hr hp
  exact scalarizedOkReturn_simulation ctx n [] h ks x ms ic cs hr hp (by simp [FactsHold])

theorem checkScalarizedOkReturnFacts_sound (ctx : LowerCtx) (n : LowerNode)
    (h : checkScalarizedOkReturn ctx n (atLoc ctx.target (computeRegFacts ctx.target) n.irLoc) = true) :
    NodeSimulationWith (withFacts abiK) (ABIInvariant ctx) ctx n := by
  intro ks x ms ic cs hr hp
  obtain ⟨hr, hfacts⟩ := withFacts_rel.mp hr
  have hhere : FactsHold (atLoc ctx.target (computeRegFacts ctx.target) n.irLoc) ic.st := by
    obtain ⟨_, _, _, _, _, _, _, _, hf, hb, ⟨blk, hblk, hstmts⟩, _⟩ := hr
    exact cursor_atLoc (hfacts ic List.mem_cons_self) hf hb hblk hstmts
  obtain ⟨ht, hn⟩ := scalarizedOkReturn_simulation ctx n _ h ks x ms ic cs hr hp hhere
  refine ⟨ht, ?_⟩
  intro code env k mc hs
  obtain ⟨j, hj, n', ks', ic', cs', hnode, hseg, hr'⟩ := hn code env k mc hs
  exact ⟨j, hj, n', ks', ic', cs', hnode, hseg,
    withFacts_rel.mpr ⟨hr', StackSegs_preserves_facts (compute_checked ctx.target) hseg hfacts⟩⟩

def checkRootBindingABI (m : MonoProgram) (ro : MonoRodata) (p : Program) (c : LowerCert) : Bool :=
  LowerEndToEnd.checkRootBinding m ro p c && !scalarizedOkLabel ⟨m, ro, p, c⟩ none

theorem checkRootBindingABI_sound (m : MonoProgram) (ro : MonoRodata) (p : Program)
    (c : LowerCert) (h : checkRootBindingABI m ro p c = true) :
    EntryRelWith abiK ⟨m, ro, p, c⟩ := by
  obtain ⟨h, hok⟩ := Bool.and_eq_true_iff.mp h
  have hok : scalarizedOkLabel ⟨m, ro, p, c⟩ none = false := by simpa using hok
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
          · change ABIFramesScoped _ _ _ _ n.irLoc.helperLabel? n.kont [] [] []
            apply ABIFramesScoped.start hsite
            rw [hir]
            refine .base Frames.nil (by
              intro dst body env hmem
              cases hmem) hok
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


namespace InlineLift
open LeanSVM.Compiler.LowerInline
abbrev StateRel := StateRelWith abiK
abbrev NodeSimulation := NodeSimulationABI
abbrev RuleSound (check : LowerCtx → LowerNode → Bool) :=
  ∀ ctx n, check ctx n = true → NodeSimulation ctx n

theorem checkDirect_sound : RuleSound checkDirect := by
  intro ctx n h
  unfold checkDirect at h
  split at h
  next j dst v hmode hcode =>
    split at h
    next t r ht hr =>
      obtain ⟨hj, hloc, _, hdst⟩ := of_decide_eq_true h
      intro ks x ms ic cs hrel _
      obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb, hl,
        hmem, hen, hsp, hro, hv, hjp⟩ := hrel
      change ABIFramesScoped ctx x _ _ n.irLoc.helperLabel? n.kont _ _ _ at hk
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
            refine ⟨_, _, _, _, rfl, hbody.symm, (by simpa only [abiK, abiScopedK, hloc] using hrest), hdepth,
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
      headNotCall ctx n = true ∧ t.irLoc.helperLabel? = n.irLoc.helperLabel?)
  | _, _ => false

def checkInlineBody (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkInlineBodyWith LowerInline.savedTo ctx n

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
      hflow, hsave, hu, hp, _, hparent⟩ := of_decide_eq_true h
    intro ks x ms ic cs hrel _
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
        · change ABIFramesScoped ctx x _ _ s.irLoc.helperLabel? s.kont _ _ _
          rw [hmode]
          refine .inline ht hcont htjp (hflow.depth hd) ?_ ?_
          · intro p hp hpd
            obtain ⟨hp', hstable⟩ := hsave p hp hpd
            obtain ⟨v, hv, hm⟩ := hv p hp'
            exact ⟨v, hv, LowerInline.savedTo_sound hstable hm hf hb hl⟩
          · simpa only [abiK, abiScopedK, hloc, hparent, hflow.1] using hk
        · intro d hs
          exact hd d (hdep.symm.trans hs)
        · rw [hsjp]
          exact JpEnvRel.nil _ _ _
  next => contradiction

/-- The preheader consumes no source step. Its first value binding supplies that step. -/
def checkRecursiveHeader (ctx : LowerCtx) (n : LowerNode) : Bool :=
  pendingNotAt ctx n.kont.site n.irLoc && (OrdinaryLift.checkJumpSafe ctx n && n.rule == .inline &&
    match n.srcCode, n.succs with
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
      checkValueABI ctx v
  | _, _ => false)

theorem checkRecursiveHeader_sound : RuleSound checkRecursiveHeader := by
  intro ctx n h
  obtain ⟨hguard, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hprefix, h⟩ := Bool.and_eq_true_iff.mp h
  have hsafe := (Bool.and_eq_true_iff.mp hprefix).1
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
    intro ks x ms ic cs hr hinv
    obtain ⟨code, env, k, mc, he, hc, hk, hd, hfunc, hbid,
      ⟨blk0, hb0, hstmts⟩, hm, hen, hsp, hro, hv, hj⟩ := hr
    change ABIFramesScoped ctx x _ _ n.irLoc.helperLabel? n.kont k ks cs at hk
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
    have hstep : IRStep ctx.target ic out :=
      .jump hempty hb0 (by simp [ht, evalIRTerm]) hh' (by simpa using hsize.symm)
    have hjump := IRSegs.single hstep
    have hv' := header_values hv hparams hn hp hkeys
    have hr' : StateRel ctx (headerView n s dst) ks x ms out cs := by
      refine ⟨code, env, k, mc, he, hc, ?_, hd, ?_, ?_, ⟨hdr, hh', ?_⟩,
        ?_, hen, ?_, ?_, hv', ?_⟩
      · change ABIFramesScoped ctx x (modeOf ctx s.irLoc.helperLabel?) out s.irLoc.helperLabel? s.kont k ks cs
        rw [hlabel]
        have hstable : stable (modeOf ctx n.irLoc.helperLabel?) ic.st out.st := by
          intro sg hsg
          have hh := hsafe
          simp only [OrdinaryLift.checkJumpSafe, hsg, hfunc] at hh
          have hn := of_decide_eq_true
            (List.all_eq_true.mp hh hdr (List.mem_of_find?_eq_some hh'))
          apply Eq.symm
          apply bindParallelVals_vregs_not_mem
          intro r v hr he
          exact hn (he ▸ (List.of_mem_zip hr).1)
        have hk' := ABIFramesScoped.transport hk
          (.single_checked hguard ⟨hfunc, hbid, blk, hb0, hstmts⟩ hstep) hstable
        rw [hmode] at hk'
        cases hsk : s.kont with
        | direct site =>
          have heq : site = n.kont.site := by simpa [hsk, KontMode.site] using hsite
          simpa [heq] using hk'
        | loop site ds =>
          have heq : site = n.kont.site := by simpa [hsk, KontMode.site] using hsite
          apply ABIFramesScoped.lift
          simpa [heq] using hk'
      · simpa [headerView, IRLoc.func?, hlabel] using hfunc
      · exact htarget
      · simp [headerView, out]
      · simpa [out, LowerProofs.bindBlockParams] using hm
      · simpa [out, LowerProofs.bindBlockParams] using hsp
      · simpa [out, LowerProofs.bindBlockParams] using hro
      · rw [show (headerView n s dst).jpMap = [] from hjp]
        exact JpEnvRel.nil _ _ _
    obtain ⟨ha, hb⟩ := checkValueABI_sound ctx _ hval ks x ms out cs hr' hinv
    constructor
    · intro y hy
      obtain ⟨ic', z, hz, hret, hobs⟩ := ha y hy
      exact ⟨ic', z, hjump.trans hz, hret, hobs⟩
    · intro c e k m hm
      obtain ⟨j', hj', n', ks', ic', cs', hn', hseg, hrel⟩ := hb c e k m hm
      exact ⟨j', hj', n', ks', ic', cs', hn', (StackSegs.of_segs hjump cs).trans hseg, hrel⟩
  next => contradiction

def checkJumpValue (ctx : LowerCtx) (n : LowerNode) : Bool :=
  pendingNotAt ctx n.kont.site n.irLoc && (  n.rule == .inline && match n.srcCode with
  | .letBind _ _ _ => Id.run do
    let some f := n.irLoc.func? ctx.target | return false
    let some blk := findBlock? f.blocks.toList n.irLoc.blockId | return false
    let .jmp tgt args := blk.term | return false
    let some hdr := findBlock? f.blocks.toList tgt | return false
    return decide (n.irLoc.stmtIdx = blk.stmts.size ∧ args = #[] ∧ hdr.params = #[]) &&
      checkValueABI ctx (jumpValueView n tgt)
  | _ => false)

theorem checkJumpValue_sound : RuleSound checkJumpValue := by
  intro ctx n h
  obtain ⟨hguard, h⟩ := Bool.and_eq_true_iff.mp h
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
    intro ks x ms ic cs hr hinv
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
    have hjumpStep : IRStep ctx.target ic out := by
      have hs := IRStep.jump (p := ctx.target) (args := #[]) hempty hb0
        (by simp [ht, evalIRTerm]) hh' (by simp [hparams])
      simpa [hparams, bindBlockParams_empty, out] using hs
    have hjump := IRSegs.single hjumpStep
    have hr' : StateRel ctx (jumpValueView n tgt) ks x ms out cs := by
      refine ⟨code, env, k, mc, he, hc, ?_, hd, hfunc, rfl, ⟨hdr, hh', rfl⟩,
        hm, hen, hsp, hro, hv, hj⟩
      exact ABIFramesScoped.transport hk
        (.single_checked hguard ⟨hfunc, hbid, blk, hb0, hstmts⟩ hjumpStep) (fun _ _ => rfl)
    obtain ⟨ha, hb⟩ := checkValueABI_sound ctx _ hval ks x ms out cs hr' hinv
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
  OrdinaryLift.checkJumpSafe ctx n && n.rule == .inline && match n.srcCode, n.succs with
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

/-- Loop entry must guard the new frame as well as all of its parents. -/
def checkEntryPending (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.succs with
  | [j] => match ctx.cert.nodes[j]? with
    | some s => pendingNotAt ctx s.kont.site n.irLoc
    | none => false
  | _ => false

def checkInlineLoopEntry (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkInlineLoopEntryWith savedTo ctx n && checkEntryPending ctx n

theorem checkInlineLoopEntry_sound : RuleSound checkInlineLoopEntry := by
  intro ctx n h
  obtain ⟨h, hguard⟩ := Bool.and_eq_true_iff.mp h
  unfold checkInlineLoopEntryWith at h
  obtain ⟨hprefix, h⟩ := Bool.and_eq_true_iff.mp h
  have hsafe := (Bool.and_eq_true_iff.mp hprefix).1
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
    have hguard : pendingNotAt ctx (some (jr, retDst)) n.irLoc = true := by
      simpa only [checkEntryPending, hsucc, hnodeS, hmode, KontMode.site] using hguard
    intro ks x ms ic cs hrel _
    obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb,
      ⟨blk0, hblk0, hstmts⟩, hmem2, henv, hsp, hro, hv, hjp2⟩ := hrel
    change ABIFramesScoped ctx x _ _ n.irLoc.helperLabel? n.kont _ _ _ at hk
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
        · change ABIFramesScoped ctx x (modeOf ctx s.irLoc.helperLabel?) _ s.irLoc.helperLabel? s.kont _ _ _
          rw [hmode, hslabel]
          apply ABIFramesWith.lift
          have hentry : ABIFramesScoped ctx x (modeOf ctx n.irLoc.helperLabel?) ic
              n.irLoc.helperLabel? (.direct (some (jr, retDst))) (.call retDst cont env :: k) ks cs := by
            refine .inline ht hcont htjp (hflow.depth hd) ?_ ?_
            · intro p hp hpd
              obtain ⟨hp', hsave⟩ := hsave p hp hpd
              obtain ⟨v, he, hm⟩ := hv p hp'
              exact ⟨v, he, savedTo_sound hsave hm hf hb ⟨blk, hblk0, hstmts⟩⟩
            · rw [hflow.1]
              exact hk
          apply ABIFramesScoped.transport hentry
            (.single_checked (by simpa only [hmode, KontMode.site] using hguard) ⟨hf, hb, blk, hblk0, hstmts⟩ hjump)
          intro sg hsg
          have hs := hsafe
          simp only [OrdinaryLift.checkJumpSafe, hsg, hf] at hs
          have hn := of_decide_eq_true
            (List.all_eq_true.mp hs hdrBlk (List.mem_of_find?_eq_some htarget))
          apply Eq.symm
          apply bindParallelVals_vregs_not_mem
          intro r v hr he
          exact hn (he ▸ (List.of_mem_zip hr).1)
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


/-- Recursive preheaders establish a local loop convention after the hardware call. -/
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
  pendingNotAt ctx n.kont.site n.irLoc && (OrdinaryLift.checkJumpSafe ctx n && n.rule == .inline &&
    match n.srcCode, n.succs, n.kont with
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
  | _, _, _ => false)

theorem checkTailCall_sound : RuleSound checkTailCall := by
  intro ctx n h
  obtain ⟨hguard, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hprefix, h⟩ := Bool.and_eq_true_iff.mp h
  have hsafe := (Bool.and_eq_true_iff.mp hprefix).1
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
    intro ks x ms ic cs hrel _
    obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb,
      ⟨blk0, hblk0, hstmts⟩, hmem2, henv, hsp, hro, hv, hjp2⟩ := hrel
    change ABIFramesScoped ctx x _ _ n.irLoc.helperLabel? n.kont _ _ _ at hk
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
        · change ABIFramesScoped ctx x (modeOf ctx s.irLoc.helperLabel?) _ s.irLoc.helperLabel? s.kont _ _ _
          rw [hmode', hslabel]
          apply ABIFramesScoped.tail hdst
          apply ABIFramesScoped.transport hk
            (.single_checked (by simpa only [hmode, KontMode.site] using hguard) ⟨hf, hb, blk, hblk0, hstmts⟩ hjump)
          intro sg hsg
          have hs := hsafe
          simp only [OrdinaryLift.checkJumpSafe, hsg, hf] at hs
          have hn := of_decide_eq_true
            (List.all_eq_true.mp hs hdrBlk (List.mem_of_find?_eq_some htarget))
          apply Eq.symm
          apply bindParallelVals_vregs_not_mem
          intro r v hr he
          exact hn (he ▸ (List.of_mem_zip hr).1)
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

theorem unwind_sound {ctx : LowerCtx} {n : LowerNode} {i : InlineSite} {ds : List MonoVar}
    (hm : n.kont = .loop i ds) (hu : checkUnwind ctx n ds = true)
    (base : NodeSimulation ctx {n with kont := .direct i}) : NodeSimulation ctx n := by
  intro ks x ms ic cs hr hp
  obtain ⟨code, env, k, mc, he, hc, hk, hd,
    hf, hb, hl, hmem, hen, hsp, hro, hv, hjp⟩ := hr
  change ABIFramesScoped ctx x _ _ n.irLoc.helperLabel? n.kont _ _ _ at hk
  rw [hm] at hk
  cases hk with
  | lift h =>
    exact base ks x ms ic cs
      ⟨code, env, k, mc, he, hc, h, hd, hf, hb, hl, hmem, hen, hsp, hro, hv, hjp⟩ hp
  | @tail _ _ _ _ _ dst e0 k _ _ hdmem h =>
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
          · change ABIFramesScoped ctx x _ _ t.irLoc.helperLabel? t.kont _ _ _
            rw [htmode, hm, hloc]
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
def checkJoinedStepReturnSyntax (ctx : LowerCtx) (n : LowerNode) : Bool :=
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
      (∀ p ∈ t.varMap, p.1 = dst → p.2 = rep) ∧
      ∀ sg ∈ (modeOf ctx n.irLoc.helperLabel?).toList,
        sg.out ≠ tr ∧ sg.out ≠ tagReg ∧ sg.out ≠ payloadReg)
  | _, _ => false

/-- Joined returns guard both departures against the complete pending chain. -/
def checkJoinedStepReturn (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkJoinedStepReturnSyntax ctx n && pendingNotAt ctx n.kont.site n.irLoc &&
    pendingNotAt ctx n.kont.site { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 1 }

theorem checkJoinedStepReturn_sound : RuleSound checkJoinedStepReturn := by
  intro ctx n h
  unfold checkJoinedStepReturn at h
  obtain ⟨hfirst, hguardMid⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, hguard⟩ := Bool.and_eq_true_iff.mp hfirst
  unfold checkJoinedStepReturnSyntax at h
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
    obtain ⟨hj, htag, rfl, hne, hregs, rfl, hparams, hloc, hrep, hdst, hsafe⟩ := of_decide_eq_true h
    intro ks x ms ic cs hrel _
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
    have hguarded : GuardedFuture ctx n.kont.site ic out := by
      have hg := GuardedFuture.single_checked hguard ⟨hf, hb, b, hblk, hstmts⟩ hfirst
      apply hg.trans
      apply GuardedFuture.single_checked hguardMid ?_ hsecond
      refine ⟨hf, hb, b, hblk, ?_⟩
      change [] = b.stmts.toList.drop (n.irLoc.stmtIdx + 1)
      have hm : (b.stmts.toList.drop n.irLoc.stmtIdx).drop 1 = [] := by
        rw [hss]
        rfl
      simpa only [List.drop_drop] using hm.symm
    rw [hmode] at hguarded
    change ABIFramesScoped ctx x _ _ n.irLoc.helperLabel? n.kont _ _ _ at hk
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
          · change ABIFramesScoped ctx x (modeOf ctx t.irLoc.helperLabel?) out t.irLoc.helperLabel? t.kont _ _ _
            rw [hloc]
            apply ABIFramesScoped.transport hrest (hguarded.pop ht)
            intro sg hsg
            obtain ⟨htr, htag, hpay⟩ := hsafe sg (by simp [hsg])
            simp [out, mid, LowerProofs.bindBlockParams, bindParallelVals, hparams, IRState.setVReg,
              htr, htag, hpay]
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
              exact ⟨val, by simpa [MonoEnv.bind, he] using hval, hm out (hguarded.2 _ (.head ht))⟩
          · rw [htjp]
            exact JpEnvRel.nil _ _ _
  next => contradiction


/-- A constructor return materializes its tag and joins the caller's two block parameters. -/
def checkBoolJoinedStepReturnSyntax (ctx : LowerCtx) (n : LowerNode)
    (facts : List RegFact := []) : Bool :=
  match n.kont, n.srcCode with
  | .direct (some (j, dst)), .ret v => Id.run do
    let some t := ctx.cert.nodes[j]? | return false
    let some (.ctorTag tag [payRep, .erased]) := n.varMap.lookup? v | return false
    let some rep := t.varMap.lookup? dst | return false
    let some f := n.irLoc.func? ctx.target | return false
    let some b := findBlock? f.blocks.toList n.irLoc.blockId | return false
    let [.constImm tr imm] := b.stmts.toList.drop n.irLoc.stmtIdx | return false
    let .jmp target args := b.term | return false
    let [tagArg, payload] := args.toList | return false
    let some tb := findBlock? f.blocks.toList target | return false
    let [tagReg, payloadReg] := tb.params.toList | return false
    return checkPayloadReturn true facts payRep payload && decide (j ∈ n.succs ∧ (tag = 0 ∨ tag = 1) ∧
      imm = (if tag = 0 then 0 else 1) ∧ tagArg = tr ∧ tr ≠ payload ∧ tagReg ≠ payloadReg ∧
      args = #[tr, payload] ∧ tb.params = #[tagReg, payloadReg] ∧
      t.irLoc = ⟨n.irLoc.helperLabel?, target, 0⟩ ∧
      rep = .ctorTag tag [.boolReg payloadReg, .erased] ∧
      (∀ p ∈ t.varMap, p.1 = dst → p.2 = rep) ∧
      ∀ sg ∈ (modeOf ctx n.irLoc.helperLabel?).toList,
        sg.out ≠ tr ∧ sg.out ≠ tagReg ∧ sg.out ≠ payloadReg)
  | _, _ => false

/-- Joined returns guard both departures against the complete pending chain. -/
def checkBoolJoinedStepReturn (ctx : LowerCtx) (n : LowerNode)
    (facts : List RegFact := []) : Bool :=
  checkBoolJoinedStepReturnSyntax ctx n facts && pendingNotAt ctx n.kont.site n.irLoc &&
    pendingNotAt ctx n.kont.site { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 1 }

private theorem boolJoinedReturn_simulation (ctx : LowerCtx) (n : LowerNode) (facts : List RegFact)
    (h : checkBoolJoinedStepReturn ctx n facts = true)
    (ks : List CallFrameRel) (x : Input) (ms : MonoState) (ic : IRCursor) (cs : List IRCursor)
    (hrel : StateRelWith abiK ctx n ks x ms ic cs) (_hInv : ABIInvariant ctx x ms)
    (hfacts : FactsHold facts ic.st) :
    (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
      ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧ ObsEq x y z) ∧
    (∀ code env k mc, MonoStep ctx.source ctx.rodata ms (.running code env k mc) →
      ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
        StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
        StateRelWith abiK ctx n' ks' x (.running code env k mc) ic' cs') := by
  unfold checkBoolJoinedStepReturn at h
  obtain ⟨hfirst, hguardMid⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, hguard⟩ := Bool.and_eq_true_iff.mp hfirst
  unfold checkBoolJoinedStepReturnSyntax at h
  split at h
  next j dst v hmode hcode =>
    dsimp only [Id.run, Bind.bind, Pure.pure] at h
    split at h
    all_goals try contradiction
    rename_i t ht
    split at h
    all_goals try contradiction
    rename_i tag payRep hr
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
    rename_i tagArg payload hargs
    split at h
    all_goals try contradiction
    rename_i tb htb
    split at h
    all_goals try contradiction
    rename_i tagReg payloadReg hps
    obtain ⟨hpay, h⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hj, _htag, rfl, _htagArg, hne, hregs, rfl, hparams, hloc, hrep, hdst, hsafe⟩ :=
      of_decide_eq_true h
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
    have hguarded : GuardedFuture ctx n.kont.site ic out := by
      have hg := GuardedFuture.single_checked hguard ⟨hf, hb, b, hblk, hstmts⟩ hfirst
      apply hg.trans
      apply GuardedFuture.single_checked hguardMid ?_ hsecond
      refine ⟨hf, hb, b, hblk, ?_⟩
      change [] = b.stmts.toList.drop (n.irLoc.stmtIdx + 1)
      have hm : (b.stmts.toList.drop n.irLoc.stmtIdx).drop 1 = [] := by
        rw [hss]
        rfl
      simpa only [List.drop_drop] using hm.symm
    rw [hmode] at hguarded
    change ABIFramesScoped ctx x _ _ n.irLoc.helperLabel? n.kont _ _ _ at hk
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
          · change ABIFramesScoped ctx x (modeOf ctx t.irLoc.helperLabel?) out t.irLoc.helperLabel? t.kont _ _ _
            rw [hloc]
            apply ABIFramesScoped.transport hrest (hguarded.pop ht)
            intro sg hsg
            obtain ⟨htr, htag, hpay⟩ := hsafe sg (by simp [hsg])
            simp [out, mid, LowerProofs.bindBlockParams, bindParallelVals, hparams, IRState.setVReg,
              htr, htag, hpay]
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
              rw [hrep]
              simpa only [out, mid, hparams] using
                LowerFoldedBoolArm.joined_bool_ctor_transport hne hregs hpay hfacts hm
            · obtain ⟨val, hval, hm⟩ := hsave p hp he
              exact ⟨val, by simpa [MonoEnv.bind, he] using hval, hm out (hguarded.2 _ (.head ht))⟩
          · rw [htjp]
            exact JpEnvRel.nil _ _ _
  next => contradiction


theorem checkBoolJoinedStepReturn_sound (ctx : LowerCtx) (n : LowerNode)
    (h : checkBoolJoinedStepReturn ctx n = true) : NodeSimulationABI ctx n := by
  intro ks x ms ic cs hr hp
  exact boolJoinedReturn_simulation ctx n [] h ks x ms ic cs hr hp (by simp [FactsHold])

theorem checkBoolJoinedStepReturnFacts_sound (ctx : LowerCtx) (n : LowerNode)
    (h : checkBoolJoinedStepReturn ctx n (atLoc ctx.target (computeRegFacts ctx.target) n.irLoc) = true) :
    NodeSimulationWith (withFacts abiK) (ABIInvariant ctx) ctx n := by
  intro ks x ms ic cs hr hp
  obtain ⟨hr, hfacts⟩ := withFacts_rel.mp hr
  have hhere : FactsHold (atLoc ctx.target (computeRegFacts ctx.target) n.irLoc) ic.st := by
    obtain ⟨_, _, _, _, _, _, _, _, hf, hb, ⟨blk, hblk, hstmts⟩, _⟩ := hr
    exact cursor_atLoc (hfacts ic List.mem_cons_self) hf hb hblk hstmts
  obtain ⟨ht, hn⟩ := boolJoinedReturn_simulation ctx n _ h ks x ms ic cs hr hp hhere
  refine ⟨ht, ?_⟩
  intro code env k mc hs
  obtain ⟨j, hj, n', ks', ic', cs', hnode, hseg, hr'⟩ := hn code env k mc hs
  exact ⟨j, hj, n', ks', ic', cs', hnode, hseg,
    withFacts_rel.mpr ⟨hr', StackSegs_preserves_facts (compute_checked ctx.target) hseg hfacts⟩⟩


def checkBase (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkScalarizedOkReturn ctx n ||
    (checkJoinedStepReturn ctx n || LowerPairJoinReturn.checkPairJoinReturn ctx n || checkDirect ctx n) ||
    (checkBaseABI ctx n &&
      (LowerReturn.checkReturn ctx {n with rule := .ret} ||
        checkHelperReturnABI ctx {n with rule := .helperRet} ||
        checkFallibleReturn ctx {n with rule := .fallibleRet}))

theorem checkBase_sound (ctx : LowerCtx) (n : LowerNode)
    (hkind : checkFunctionKinds ctx.target = true) (h : checkBase ctx n = true) :
    NodeSimulation ctx n := by
  obtain hnew | hb := Bool.or_eq_true_iff.mp h
  · obtain hok | hd := Bool.or_eq_true_iff.mp hnew
    · exact checkScalarizedOkReturn_sound ctx n hok
    · obtain hjp | hd := Bool.or_eq_true_iff.mp hd
      · obtain hj | hp := Bool.or_eq_true_iff.mp hjp
        · exact checkJoinedStepReturn_sound ctx n hj
        · exact LowerPairJoinReturn.checkPairJoinReturn_sound ctx n hp
      · exact checkDirect_sound ctx n hd
  · obtain ⟨hg, hb⟩ := Bool.and_eq_true_iff.mp hb
    apply base_simulation hg
    rcases Bool.or_eq_true_iff.mp hb with hab | hf
    · obtain ha | hb := Bool.or_eq_true_iff.mp hab
      · exact checkReturnABI_sound ctx {n with rule := .ret} ha
      · exact checkHelperReturnABI_sound ctx {n with rule := .helperRet} hkind hb
    · exact scratch_simulation (checkFallibleReturn_sound ctx {n with rule := .fallibleRet} hf)

def checkInlineRet (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .inline && match n.kont with
  | .direct _ => checkJoinedStepReturn ctx n || checkDirect ctx n
  | .loop i ds => checkUnwind ctx n ds && checkBase ctx {n with kont := .direct i}

theorem checkInlineRet_sound (ctx : LowerCtx) (n : LowerNode)
    (hkind : checkFunctionKinds ctx.target = true) (h : checkInlineRet ctx n = true) :
    NodeSimulation ctx n := by
  obtain ⟨_, h⟩ := Bool.and_eq_true_iff.mp h
  split at h
  · obtain h | h := Bool.or_eq_true_iff.mp h
    · exact checkJoinedStepReturn_sound _ _ h
    · exact checkDirect_sound _ _ h
  next i ds he =>
    obtain ⟨hu, hb⟩ := Bool.and_eq_true_iff.mp h
    exact unwind_sound he hu (checkBase_sound _ _ hkind hb)

/-- Recursive back edges keep the suspended inline site and hardware stack. -/
theorem checkInlineLoopBackEdge_sound : RuleSound checkTailCall := checkTailCall_sound

/-- Loop exits retain the ABI function-kind gate. -/
theorem checkInlineLoopExit_sound (ctx : LowerCtx) (n : LowerNode)
    (hkind : checkFunctionKinds ctx.target = true) (h : checkInlineRet ctx n = true) :
    NodeSimulation ctx n := checkInlineRet_sound ctx n hkind h

/-- ABI transport retains saved captures along the entire recursive execution. -/
theorem inlineLoop_preserves_suspended_caller {ctx x m a b label km k ks cs}
    (h : ABIFrames ctx x m a label km k ks cs) (hr : InlineFuture ctx.target a b)
    (hs : LowerHelperABI.stable m a.st b.st) : ABIFrames ctx x m b label km k ks cs :=
  h.transport hr hs

end InlineLift

namespace ScopedInlineLift
open LeanSVM.Compiler.LowerInline
abbrev NodeSimulation (ctx : LowerCtx) (n : LowerNode) :=
  NodeSimulationWith abiScopedK (ABIInvariant ctx) ctx n
abbrev RuleSound (check : LowerCtx → LowerNode → Bool) :=
  ∀ ctx n, check ctx n = true → NodeSimulation ctx n

/-- Scoped body entry uses the capture check factored from the legacy ABI entry. -/
def checkInlineBody (ctx : LowerCtx) (n : LowerNode) : Bool :=
  InlineLift.checkInlineBodyWith savedTo ctx n

theorem checkInlineBody_sound : RuleSound checkInlineBody := by
  intro ctx n h
  unfold checkInlineBody InlineLift.checkInlineBodyWith at h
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
      hflow, hsave, hu, hp, _, hparent⟩ := of_decide_eq_true h
    intro ks x ms ic cs hrel _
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
        · change ABIFramesScoped ctx x _ _ s.irLoc.helperLabel? s.kont _ _ _
          rw [hmode]
          refine .inline ht hcont htjp (hflow.depth hd) ?_ ?_
          · intro p hp hpd
            obtain ⟨hp', hstable⟩ := hsave p hp hpd
            obtain ⟨v, hv, hm⟩ := hv p hp'
            exact ⟨v, hv, LowerInline.savedTo_sound hstable hm hf hb hl⟩
          · simpa only [abiScopedK, hloc, hparent, hflow.1] using hk
        · intro d hs
          exact hd d (hdep.symm.trans hs)
        · rw [hsjp]
          exact JpEnvRel.nil _ _ _
  next => contradiction

/-- Loop entry must guard the new frame as well as all of its parents. -/
def checkEntryPending (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.succs with
  | [j] => match ctx.cert.nodes[j]? with
    | some s => pendingNotAt ctx s.kont.site n.irLoc
    | none => false
  | _ => false

def checkInlineLoopEntry (ctx : LowerCtx) (n : LowerNode) : Bool :=
  InlineLift.checkInlineLoopEntryWith savedTo ctx n && checkEntryPending ctx n

theorem checkInlineLoopEntry_sound : RuleSound checkInlineLoopEntry := by
  intro ctx n h
  obtain ⟨h, hguard⟩ := Bool.and_eq_true_iff.mp h
  unfold InlineLift.checkInlineLoopEntryWith at h
  obtain ⟨hprefix, h⟩ := Bool.and_eq_true_iff.mp h
  have hsafe := (Bool.and_eq_true_iff.mp hprefix).1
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
    have hguard : pendingNotAt ctx (some (jr, retDst)) n.irLoc = true := by
      simpa only [checkEntryPending, hsucc, hnodeS, hmode, KontMode.site] using hguard
    intro ks x ms ic cs hrel _
    obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb,
      ⟨blk0, hblk0, hstmts⟩, hmem2, henv, hsp, hro, hv, hjp2⟩ := hrel
    change ABIFramesScoped ctx x _ _ n.irLoc.helperLabel? n.kont _ _ _ at hk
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
        · change ABIFramesScoped ctx x (modeOf ctx s.irLoc.helperLabel?) _ s.irLoc.helperLabel? s.kont _ _ _
          rw [hmode, hslabel]
          apply ABIFramesWith.lift
          have hentry : ABIFramesScoped ctx x (modeOf ctx n.irLoc.helperLabel?) ic
              n.irLoc.helperLabel? (.direct (some (jr, retDst))) (.call retDst cont env :: k) ks cs := by
            refine .inline ht hcont htjp (hflow.depth hd) ?_ ?_
            · intro p hp hpd
              obtain ⟨hp', hsave⟩ := hsave p hp hpd
              obtain ⟨v, he, hm⟩ := hv p hp'
              exact ⟨v, he, savedTo_sound hsave hm hf hb ⟨blk, hblk0, hstmts⟩⟩
            · rw [hflow.1]
              exact hk
          apply ABIFramesScoped.transport hentry
            (.single_checked (by simpa only [hmode, KontMode.site] using hguard) ⟨hf, hb, blk, hblk0, hstmts⟩ hjump)
          intro sg hsg
          have hs := hsafe
          simp only [OrdinaryLift.checkJumpSafe, hsg, hf] at hs
          have hn := of_decide_eq_true
            (List.all_eq_true.mp hs hdrBlk (List.mem_of_find?_eq_some htarget))
          apply Eq.symm
          apply bindParallelVals_vregs_not_mem
          intro r v hr he
          exact hn (he ▸ (List.of_mem_zip hr).1)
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


theorem checkDirect_sound : RuleSound checkDirect := by
  intro ctx n h
  unfold checkDirect at h
  split at h
  next j dst v hmode hcode =>
    split at h
    next t r ht hr =>
      obtain ⟨hj, hloc, _, hdst⟩ := of_decide_eq_true h
      intro ks x ms ic cs hrel _
      obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb, hl,
        hmem, hen, hsp, hro, hv, hjp⟩ := hrel
      change ABIFramesScoped ctx x _ _ n.irLoc.helperLabel? n.kont _ _ _ at hk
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
            refine ⟨_, _, _, _, rfl, hbody.symm, (by simpa only [abiScopedK, hloc] using hrest), hdepth,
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

abbrev checkJoinedStepReturn := InlineLift.checkJoinedStepReturn
abbrev checkJoinedStepReturn_sound := InlineLift.checkJoinedStepReturn_sound

end ScopedInlineLift


end LeanSVM.Compiler.LowerABIEndToEnd
