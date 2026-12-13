import LeanSVM.Compiler.LowerEndToEnd
import LeanSVM.Compiler.LowerScratchCore
import LeanSVM.Compiler.LowerStackAlloc
import LeanSVM.Compiler.LowerFoldedBoolArm

/-!
ABI whole-program composition with explicit reachable scratch ownership.
The ABI path currently supports value actions, layouts, scalar operations, observable memory,
scalar helper calls and returns, packed calls, fallible calls, tagged returns, entry returns,
control flow, zero folds, arithmetic diamonds, immutable rodata, memset, and log64.
Inline source frames retain the surrounding hardware ABI stack and its hidden output pointer.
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
open LeanSVM.Compiler.LowerRegFacts

attribute [local instance] instDecidableEqVarRep instDecidableEqMonoCode

/-- Source reachability provides scratch ownership and separation of observable loads. -/
def ABIInvariant (ctx : LowerCtx) (x : Input) (ms : MonoState) : Prop :=
  ABIScratch ctx x ms ∧ LowerMemory.LoadsOutsidePrivate x ms

/-- A scalarized call is identified by its checked resume representation. -/
def scalarizedOkLabel (ctx : LowerCtx) (label : Option String) : Bool :=
  ctx.cert.nodes.toList.any fun n =>
    match n.srcCode, n.succs with
    | .letBind dst (.app _ _) _, [jc, jr] =>
      match ctx.cert.nodes[jc]?, ctx.cert.nodes[jr]? with
      | some c, some r => decide (c.irLoc.helperLabel? = label) &&
        match r.varMap.lookup? dst with
        | some (.ctorTag 0 [.reg _, .erased]) | some (.ctorTag 0 [.boolReg _, .erased]) => true
        | _ => false
      | _, _ => false
    | _, _ => false

/-- All callers of this label agree on a Bool payload when any caller requires one. -/
def scalarizedOkBoolLabel (ctx : LowerCtx) (label : Option String) : Bool :=
  ctx.cert.nodes.toList.any fun n =>
    match n.srcCode, n.succs with
    | .letBind dst (.app _ _) _, [jc, jr] =>
      match ctx.cert.nodes[jc]?, ctx.cert.nodes[jr]? with
      | some c, some r => decide (c.irLoc.helperLabel? = label) &&
        match r.varMap.lookup? dst with
        | some (.ctorTag 0 [.boolReg _, .erased]) => true
        | _ => false
      | _, _ => false
    | _, _ => false

/-- Hardware continuations resume at ordinary source sites. Inline frames live in the layer below. -/
def DirectKont (ctx : LowerCtx) (k : MonoKont) : Prop :=
  ∀ dst body env, MonoFrame.call dst body env ∈ k →
    ∀ (j : Nat) (t : LowerNode), ctx.cert.nodes[j]? = some t → t.srcCode = body →
      t.kont = .direct none ∧ scalarizedOkLabel ctx t.irLoc.helperLabel? = false

/-- Labels entered by hardware calls that suspend a source-only continuation. -/
def suspendedLabel (ctx : LowerCtx) (label : Option String) : Bool :=
  ctx.cert.nodes.toList.any fun n =>
    n.rule == .helperCall && decide (n.kont ≠ .direct none) &&
      match n.succs with
      | j :: _ => match ctx.cert.nodes[j]? with
        | some c => decide (c.irLoc.helperLabel? = label)
        | none => false
      | [] => false

def ScalarizedOkWait (ctx : LowerCtx) (x : Input) (dst : MonoVar) (body : MonoCode) (e : MonoEnv)
    (fr : CallFrameRel) (c : IRCursor) (depth : Nat) (boolMode : Bool) : Prop :=
  ∃ lbl args rest s,
    c.stmts = .call fr.dst? lbl args :: rest ∧ ctx.cert.nodes[fr.retNode]? = some s ∧
    s.srcCode = body ∧ s.irLoc.func? ctx.target = some c.func ∧ s.irLoc.blockId = c.bid ∧
    (∃ blk, findBlock? c.func.blocks.toList c.bid = some blk ∧
      rest = blk.stmts.toList.drop s.irLoc.stmtIdx) ∧
    c.st.stackPtr = x.initStackSp + UInt64.ofNat (4096 * depth) ∧
    c.st.rodataBytes = ctx.target.rodata ∧
    (∀ p ∈ s.varMap, p.1 ≠ dst → ∃ v, e.vars p.1 = some v ∧ p.2.Matches c.st v) ∧
    JpEnvRel ctx s.jpMap e.jps c.st ∧
    (∀ d, s.callDepth? = some d → depth = d) ∧
    (∀ p ∈ s.varMap, p.1 = dst → ∃ r, fr.dst? = some r ∧ p.2 = .ctorTag 0 [okResultRep boolMode r, .erased]) ∧
    (∀ r, fr.dst? = some r →
      (∀ p ∈ s.varMap, p.1 ≠ dst → avoids r p.2 = true) ∧ jpProtected ctx r s.jpMap)

/-- Source-only continuations surround the existing hardware ABI stack. -/
inductive ABIFramesWith
    (cap : LowerCtx → IRLoc → IRCursor → VarRep → MonoVal → Prop) (ctx : LowerCtx) (x : Input) :
    Mode → IRCursor → Option String → KontMode → MonoKont → List CallFrameRel → List IRCursor → Prop
  | base {m ic label k ks cs} : Frames ctx x m ic.st k ks cs → DirectKont ctx k →
      scalarizedOkLabel ctx label = false →
      ABIFramesWith cap ctx x m ic label (.direct none) k ks cs
  | inline {m ic label j dst body env k ks cs t} :
      ctx.cert.nodes[j]? = some t → t.srcCode = body → t.jpMap = [] →
      (∀ d, t.callDepth? = some d → ks.length = d) →
      (∀ p ∈ t.varMap, p.1 ≠ dst →
        ∃ v, env.vars p.1 = some v ∧ cap ctx t.irLoc ic p.2 v) →
      ABIFramesWith cap ctx x m ic label t.kont k ks cs →
      ABIFramesWith cap ctx x m ic label (.direct (some (j, dst))) (.call dst body env :: k) ks cs
  | lift {m ic label i ds k ks cs} : ABIFramesWith cap ctx x m ic label (.direct i) k ks cs →
      ABIFramesWith cap ctx x m ic label (.loop i ds) k ks cs
  | tail {m ic label i ds dst env k ks cs} : dst ∈ ds → ABIFramesWith cap ctx x m ic label (.loop i ds) k ks cs →
      ABIFramesWith cap ctx x m ic label (.loop i ds) (.call dst (.ret dst) env :: k) ks cs
  | scalarCall {m ic label dst body env k fr ks caller cs t} :
      m = none → suspendedLabel ctx label = true → scalarizedOkLabel ctx label = false →
      ScalarWait ctx x dst body env fr caller ks.length →
      ctx.cert.nodes[fr.retNode]? = some t →
      (∀ l, Pending ctx t.kont.site l → ¬ l.AtCursor ctx.target caller) →
      (∀ sg r, modeOf ctx t.irLoc.helperLabel? = some sg → fr.dst? = some r → sg.out ≠ r) →
      ABIFramesWith cap ctx x (modeOf ctx t.irLoc.helperLabel?) caller t.irLoc.helperLabel? t.kont k ks cs →
      ABIFramesWith cap ctx x m ic label (.direct none) (.call dst body env :: k) (fr :: ks) (caller :: cs)
  | okCall {m ic label dst body env k fr ks caller cs t} :
      m = none → scalarizedOkLabel ctx label = true →
      ScalarizedOkWait ctx x dst body env fr caller ks.length (scalarizedOkBoolLabel ctx label) →
      ctx.cert.nodes[fr.retNode]? = some t →
      (∀ l, Pending ctx t.kont.site l → ¬ l.AtCursor ctx.target caller) →
      (∀ sg r, modeOf ctx t.irLoc.helperLabel? = some sg → fr.dst? = some r → sg.out ≠ r) →
      ABIFramesWith cap ctx x (modeOf ctx t.irLoc.helperLabel?) caller t.irLoc.helperLabel? t.kont k ks cs →
      ABIFramesWith cap ctx x m ic label (.direct none) (.call dst body env :: k) (fr :: ks) (caller :: cs)

/-- Legacy frames keep unrestricted capture preservation. -/
abbrev ABIFrames := ABIFramesWith (fun ctx _ => InlineSaved ctx)

/-- Scoped frames preserve each capture only until its own matching resume. -/
abbrev ABIFramesScoped := ABIFramesWith InlineSavedTo

namespace ABIFrames
abbrev base := @ABIFramesWith.base (fun ctx _ => InlineSaved ctx)
abbrev inline := @ABIFramesWith.inline (fun ctx _ => InlineSaved ctx)
abbrev lift := @ABIFramesWith.lift (fun ctx _ => InlineSaved ctx)
abbrev tail := @ABIFramesWith.tail (fun ctx _ => InlineSaved ctx)
abbrev scalarCall := @ABIFramesWith.scalarCall (fun ctx _ => InlineSaved ctx)
abbrev okCall := @ABIFramesWith.okCall (fun ctx _ => InlineSaved ctx)
end ABIFrames

namespace ABIFramesScoped
abbrev base := @ABIFramesWith.base InlineSavedTo
abbrev inline := @ABIFramesWith.inline InlineSavedTo
abbrev lift := @ABIFramesWith.lift InlineSavedTo
abbrev tail := @ABIFramesWith.tail InlineSavedTo
abbrev scalarCall := @ABIFramesWith.scalarCall InlineSavedTo
abbrev okCall := @ABIFramesWith.okCall InlineSavedTo
end ABIFramesScoped

theorem ABIFramesScoped.transport {ctx x m ic ic' label km k ks cs}
    (h : ABIFramesScoped ctx x m ic label km k ks cs) (hr : GuardedFuture ctx km.site ic ic')
    (hs : stable m ic.st ic'.st) : ABIFramesScoped ctx x m ic' label km k ks cs := by
  induction h generalizing ic' with
  | base hk hd ho => exact .base (Frames.transport hk hs) hd ho
  | inline ht hb hj hd hv _ ih =>
    refine .inline ht hb hj hd ?_ (ih (hr.pop ht) hs)
    intro p hp hn
    obtain ⟨v, he, hm⟩ := hv p hp hn
    exact ⟨v, he, hm.transport (hr.2 _ (.head ht))⟩
  | lift _ ih => exact .lift (ih hr hs)
  | tail hd _ ih => exact .tail hd (ih hr hs)
  | scalarCall hm hl ho hw ht hg hp hk _ => exact .scalarCall hm hl ho hw ht hg hp hk
  | okCall hm hl hw ht hg hp hk _ => exact .okCall hm hl hw ht hg hp hk

theorem ABIFrames.transport {ctx x m ic ic' label km k ks cs}
    (h : ABIFrames ctx x m ic label km k ks cs) (hr : InlineFuture ctx.target ic ic')
    (hs : stable m ic.st ic'.st) :
    ABIFrames ctx x m ic' label km k ks cs := by
  induction h generalizing ic' with
  | base hk hd ho => exact .base (Frames.transport hk hs) hd ho
  | inline ht hb hj hd hv _ ih =>
    refine .inline ht hb hj hd ?_ (ih hr hs)
    intro p hp hn
    obtain ⟨v, he, hm⟩ := hv p hp hn
    exact ⟨v, he, fun c hc => hm c (.trans hr hc)⟩
  | lift _ ih => exact .lift (ih hr hs)
  | tail hd _ ih => exact .tail hd (ih hr hs)
  | scalarCall hm hl ho hw ht hg hp hk _ => exact .scalarCall hm hl ho hw ht hg hp hk
  | okCall hm hl hw ht hg hp hk _ => exact .okCall hm hl hw ht hg hp hk

theorem ABIFramesWith.start {cap ctx x m ic label km k ks cs}
    (hsite : km.site = none) (h : ABIFramesWith cap ctx x m ic label (.direct none) k ks cs) :
    ABIFramesWith cap ctx x m ic label km k ks cs := by
  cases km with
  | direct i =>
    change i = none at hsite
    subst i
    exact h
  | loop i ds =>
    change i = none at hsite
    subst i
    exact .lift h

abbrev ABIFrames.start := @ABIFramesWith.start (fun ctx _ => InlineSaved ctx)
abbrev ABIFramesScoped.start := @ABIFramesWith.start InlineSavedTo

def abiScopedK : KontSpec :=
  fun ctx n x ic => ABIFramesScoped ctx x (modeOf ctx n.irLoc.helperLabel?) ic n.irLoc.helperLabel? n.kont

abbrev abiK := abiScopedK

theorem ABIFramesScoped.empty {ctx x m ic label km k ks cs}
    (h : ABIFramesScoped ctx x m ic label km k ks cs) (he : k = []) : ks = [] ∧ cs = [] := by
  induction h with
  | base h _ _ =>
    cases he
    cases h
    exact ⟨rfl, rfl⟩
  | inline => cases he
  | lift _ ih => exact ih he
  | tail => cases he
  | scalarCall => cases he
  | okCall => cases he

theorem abi_empty : EmptyOK abiK := by
  intro ctx n x ic ks cs hk
  exact ABIFramesScoped.empty hk rfl

abbrev NodeSimulationABI (ctx : LowerCtx) (n : LowerNode) :=
  NodeSimulationWith abiK (ABIInvariant ctx) ctx n

abbrev CoreSimulationABI (ctx : LowerCtx) (n : LowerNode) :=
  NodeSimulationWith LowerHelperABI.abiK (ABIInvariant ctx) ctx n

private theorem scratch_simulation {ctx n} (h : ABISim ctx n) : CoreSimulationABI ctx n :=
  fun ks x ms ic cs hr hp => h ks x ms ic cs hr hp.1

private theorem action_guarded {ctx : LowerCtx} {n s : LowerNode} {act : Action}
    (hguard : s.irLoc = n.irLoc ∨ pendingNotAt ctx n.kont.site n.irLoc = true)
    (ha : action? ctx n s = some act) (ic : IRCursor) (blk : Block)
    (hf : n.irLoc.func? ctx.target = some ic.func) (hb : ic.bid = n.irLoc.blockId)
    (hblk : findBlock? ic.func.blocks.toList ic.bid = some blk)
    (hs : ic.stmts = blk.stmts.toList.drop n.irLoc.stmtIdx) :
    s.irLoc.func? ctx.target = some ic.func ∧ ic.bid = s.irLoc.blockId ∧
    GuardedFuture ctx n.kont.site ic
      { ic with stmts := blk.stmts.toList.drop s.irLoc.stmtIdx, st := act.apply ic.st } := by
  unfold action? at ha
  by_cases he : s.irLoc = n.irLoc
  · simp [he] at ha
    subst act
    exact ⟨he ▸ hf, he ▸ hb, by simpa [he, Action.apply, ← hs] using GuardedFuture.refl ic⟩
  · have hguard := hguard.resolve_left he
    have hg : s.irLoc = { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 1 } := by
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
        exact GuardedFuture.single_checked hguard ⟨hf, hb, blk, hblk, hs⟩
          (IRStep.plain (hs.trans hd) rfl rfl)


/-- A value action must preserve the hidden output pointer and the helper identity. -/
def checkActionABI (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.succs.all (fun j => match ctx.cert.nodes[j]? with
      | none => false
      | some s => decide (s.irLoc.helperLabel? = n.irLoc.helperLabel?) &&
        (match action? ctx n s, modeOf ctx n.irLoc.helperLabel? with
        | some act, some sg => decide (act.write ≠ some sg.out)
        | some _, none => true
        | none, _ => false) &&
        (decide (s.irLoc = n.irLoc) || pendingNotAt ctx n.kont.site n.irLoc))

private theorem action_guard_check {ctx n s} (h : checkActionABI ctx n = true)
    (j : Nat) (hj : j ∈ n.succs) (hn : ctx.cert.nodes[j]? = some s) :
    s.irLoc = n.irLoc ∨ pendingNotAt ctx n.kont.site n.irLoc = true := by
  have hg := List.all_eq_true.mp h j hj
  rw [hn] at hg
  obtain ha | hg := Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp hg).2
  · exact Or.inl (of_decide_eq_true ha)
  · exact Or.inr hg

def checkValueABI (ctx : LowerCtx) (n : LowerNode) : Bool :=
  LowerValue.checkValue ctx n && checkActionABI ctx n

private theorem value_frames {ctx n s x ic k ks cs act rest}
    (h : checkActionABI ctx n = true) (j : Nat) (hj : j ∈ n.succs)
    (hn : ctx.cert.nodes[j]? = some s) (ha : action? ctx n s = some act)
    (hflow : Flow n s) (hk : abiK ctx n x ic k ks cs)
    (hfuture : GuardedFuture ctx n.kont.site ic { ic with stmts := rest, st := act.apply ic.st }) :
    ABIFramesScoped ctx x (modeOf ctx s.irLoc.helperLabel?)
      { ic with stmts := rest, st := act.apply ic.st } s.irLoc.helperLabel? s.kont k ks cs := by
  have hg := List.all_eq_true.mp h j hj
  rw [hn] at hg
  obtain ⟨hl, hw⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hg).1
  rw [of_decide_eq_true hl, hflow.1]
  apply ABIFramesScoped.transport hk hfuture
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
              (value_frames (Bool.and_eq_true_iff.mp hABI).2 j (by simp [hsucc]) hn ha hdepth hk
                (action_guarded (action_guard_check (Bool.and_eq_true_iff.mp hABI).2 j (by simp [hsucc]) hn)
                  ha ic blk hf hb hblk hstmts).2.2),
              hdepth.depth hd, hf', hb',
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
    (h : LowerReturn.checkReturn ctx n = true) : CoreSimulationABI ctx n := by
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
  have hcs := (LowerHelperABI.abi_empty hk).2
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



namespace BoolCtorLift

open LowerBoolMaterialize

theorem checkBoolCtorMaterialize_sound (ctx : LowerCtx) (n : LowerNode)
    (hABI : checkBoolCtorMaterialize ctx n = true ∧ checkActionABI ctx n = true) :
    NodeSimulationABI ctx n := by
  have h := hABI.1
  simp only [checkBoolCtorMaterialize, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  next dst tag body j hcode hsucc =>
    obtain ⟨htag, h⟩ := Bool.and_eq_true_iff.mp h
    have htag := of_decide_eq_true htag
    split at h
    next s hn =>
      split at h
      next r w ha =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨⟨⟨rfl, hbody, hflow⟩, hjps⟩, hwrite⟩, _⟩, hvars⟩ := h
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
            simp only [evalRhs, evalAtoms] at heval
            cases heval
            obtain ⟨hf', hb', hseg⟩ := action_run ha ic blk hf hb hblk hstmts
            refine ⟨j, by simp [hsucc], s, ks, _, cs, hn, StackSegs.of_segs hseg cs, ?_⟩
            refine ⟨body, env.bind dst (.ctor tag []), k, mc, rfl, hbody.symm,
              (value_frames hABI.2 j (by simp [hsucc]) hn ha hflow hk
                (action_guarded (action_guard_check hABI.2 j (by simp [hsucc]) hn) ha ic blk hf hb hblk hstmts).2.2),
              hflow.depth hd, hf', hb', ⟨blk, hblk, rfl⟩, hm, hh, hsp, hro, ?_, ?_⟩
            · intro p hp
              have hpv := hvars p hp
              by_cases he : p.1 = dst
              · simp only [he, ↓reduceIte, decide_eq_true_eq] at hpv
                rw [hpv]
                exact ⟨.ctor tag [], by simp [MonoEnv.bind, he],
                  bool_materialize_matches r tag ic.st htag⟩
              · simp only [he, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hpv
                obtain ⟨v, hev, hmatch⟩ := hv p hpv.1
                exact ⟨v, by simpa [MonoEnv.bind, he] using hev,
                  (bool_constImm_step r tag ic.st htag p.2 v hpv.2 hmatch).2.2⟩
            · exact jp_write hwrite (jp_subset hjps hj) _
          | letCall heval => simp [evalRhs, evalAtoms] at heval
      next => contradiction
    next => contradiction
  next => contradiction

end BoolCtorLift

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
        | some r => decide (jpProtected ctx r s.jpMap)) &&
        s.varMap.all (fun p =>
          if p.1 = dst then
            match act.write with
            | none => checkResult n.varMap rhs p.2
            | some r => (decide (p.2 = .reg r) && checkResult n.varMap rhs act.input) ||
                (checkResult n.varMap rhs p.2 && avoids r p.2)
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
              (value_frames hABI.2 j (by simp [hsucc]) hn ha hdepth hk
                (action_guarded (action_guard_check hABI.2 j (by simp [hsucc]) hn) ha ic blk hf hb hblk hstmts).2.2),
              hdepth.depth hd, hf', hb',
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
                  obtain hreg | hstatic := Bool.or_eq_true_iff.mp hpv
                  · obtain ⟨hpreg, hinput⟩ := Bool.and_eq_true_iff.mp hreg
                    rw [of_decide_eq_true hpreg]
                    obtain ⟨v, hev, hmatch⟩ := result_sound hv hinput ctx mc
                    have heq := RhsOut.val.inj (hev.symm.trans heval)
                    obtain ⟨rfl, _⟩ := heq
                    exact action_matches act ic.st r _ hw hmatch
                  · obtain ⟨hresult, hav⟩ := Bool.and_eq_true_iff.mp hstatic
                    obtain ⟨v, hev, hmatch⟩ := result_sound hv hresult ctx mc
                    have heq := RhsOut.val.inj (hev.symm.trans heval)
                    obtain ⟨rfl, _⟩ := heq
                    apply action_preserves act ic.st p.2 _ ?_ hmatch
                    rw [hw]
                    exact hav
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
                simp only [Action.write, decide_eq_true_eq] at hwrite
                exact jp_write hwrite hj' v
              | mov r t =>
                simp only [Action.write, decide_eq_true_eq] at hwrite
                exact jp_write hwrite hj' (ic.st.vregs t)
          | letCall heval => exact False.elim ((layout_pure hkind ctx env mc).2 _ _ heval)
  next => contradiction


end LayoutLift

/-- Check every statement departure in a straight-line slice. -/
def checkSliceGuard (ctx : LowerCtx) (site : Option (Nat × MonoVar)) (loc : IRLoc) (len : Nat) : Bool :=
  (List.range len).all fun i => pendingNotAt ctx site { loc with stmtIdx := loc.stmtIdx + i }

private theorem guarded_eval {ctx : LowerCtx} {site : Option (Nat × MonoVar)} :
    ∀ (l : List Stmt) (c : IRCursor) (rest : List Stmt) (st' : IRState) (loc : IRLoc),
    c.stmts = l ++ rest → (∀ s ∈ l, LowerScalar.isAlu s = true) →
    evalIRStmts l c.st = some st' → loc.AtCursor ctx.target c →
    checkSliceGuard ctx site loc l.length = true →
    GuardedFuture ctx site c { c with stmts := rest, st := st' }
  | [], c, rest, st', loc, hc, _, he, _, _ => by
    simp only [evalIRStmts, Option.some.injEq] at he
    subst st'
    simp only [List.nil_append] at hc
    simpa [← hc] using GuardedFuture.refl (ctx := ctx) (site := site) c
  | stmt :: tail, c, rest, st', loc, hc, halu, he, hloc, hg => by
    obtain ⟨d, v, _, hev⟩ := LowerScalar.eval_alu stmt (halu stmt (by simp)) c.st
    simp only [evalIRStmts, hev] at he
    have hs := IRStep.plain (p := ctx.target) hc
      (LowerScalar.isAlu_plain stmt (halu stmt (by simp))) hev
    have hguards := List.all_eq_true.mp hg
    have hzero : pendingNotAt ctx site loc = true := by
      simpa using hguards 0 (by simp)
    apply (GuardedFuture.single_checked hzero hloc hs).trans
    apply guarded_eval tail _ rest st' { loc with stmtIdx := loc.stmtIdx + 1 } rfl
      (fun x hx => halu x (by simp [hx])) he
    · obtain ⟨hf, hb, blk, hblk, hstmts⟩ := hloc
      refine ⟨hf, hb, blk, hblk, ?_⟩
      have ht := congrArg (List.drop 1) (hstmts.symm.trans hc)
      simpa [List.drop_drop] using ht.symm
    · apply List.all_eq_true.mpr
      intro i hi
      have hit : i < tail.length := List.mem_range.mp hi
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using
        hguards (i + 1) (List.mem_range.mpr (by simp [hit]))

private theorem slice_guard {ctx site loc len i}
    (hg : checkSliceGuard ctx site loc len = true) (hi : i < len) :
    pendingNotAt ctx site { loc with stmtIdx := loc.stmtIdx + i } = true :=
  List.all_eq_true.mp hg i (List.mem_range.mpr hi)

private theorem advance_loc {p : Program} {loc : IRLoc} {c d : IRCursor} {count : Nat}
    (h : loc.AtCursor p c) (hf : d.func = c.func) (hb : d.bid = c.bid)
    (hs : d.stmts = c.stmts.drop count) :
    ({ loc with stmtIdx := loc.stmtIdx + count } : IRLoc).AtCursor p d := by
  obtain ⟨hfunc, hbid, blk, hblk, hstmts⟩ := h
  refine ⟨by simpa only [IRLoc.func?, hf] using hfunc, hb.trans hbid, blk, ?_, ?_⟩
  · simpa only [hf, hb] using hblk
  · simpa only [hstmts, List.drop_drop] using hs

private abbrev ScopedSegs (ctx : LowerCtx) (site : Option (Nat × MonoVar)) (a b : IRCursor) :=
  IRSegs ctx.target a b ∧ GuardedFuture ctx site a b

private theorem ScopedSegs.refl {ctx site} (a : IRCursor) : ScopedSegs ctx site a a :=
  ⟨.refl a, .refl a⟩

private theorem ScopedSegs.single_checked {ctx site loc a b}
    (hg : pendingNotAt ctx site loc = true) (hl : loc.AtCursor ctx.target a)
    (hs : IRStep ctx.target a b) : ScopedSegs ctx site a b :=
  ⟨.single hs, .single_checked hg hl hs⟩

private theorem ScopedSegs.trans {ctx site a b c} (h : ScopedSegs ctx site a b)
    (h' : ScopedSegs ctx site b c) : ScopedSegs ctx site a c :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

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
              (slot (blk.stmts.toList.drop n.irLoc.stmtIdx) (sh.len - 1))) &&
          checkSliceGuard ctx n.kont.site n.irLoc sh.len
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
        obtain ⟨h, hguard⟩ := Bool.and_eq_true_iff.mp h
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
            · change ABIFramesScoped ctx x (modeOf ctx s.irLoc.helperLabel?) _ s.irLoc.helperLabel? s.kont k ks cs
              have hlabel : s.irLoc.helperLabel? = n.irLoc.helperLabel? := by simp [hloc]
              rw [hlabel, hdepth.1]
              apply ABIFramesScoped.transport hk
                (guarded_eval _ ic _ st' n.irLoc hrest halu hev ⟨hf, hb', blk, hblkc, hstmts⟩
                    (by simpa only [Shape.stmts_length] using hguard))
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

def checkFactsWith (production : Bool) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .scalar && match n.srcCode, n.succs with
  | .letBind dst (.app fn args) body, [j] =>
    match ctx.cert.nodes[j]?, n.irLoc.func? ctx.target with
    | some s, some f =>
      match findBlock? f.blocks.toList n.irLoc.blockId with
      | some blk =>
        (planWithFacts production (atLoc ctx.target (computeRegFacts ctx.target) n.irLoc)
          n.varMap fn args).any fun (sh, a, b) =>
          sliceOk ctx n s dst fn body sh a b blk &&
          decide (∀ sg, modeOf ctx n.irLoc.helperLabel? = some sg →
            sg.out ∉ sh.writes (slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 0)
              (slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 1)
              (slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 2)
              (slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 3)
              (slot (blk.stmts.toList.drop n.irLoc.stmtIdx) (sh.len - 1))) &&
          checkSliceGuard ctx n.kont.site n.irLoc sh.len
      | none => false
    | _, _ => false
  | _, _ => false

theorem facts_sound (production : Bool) (ctx : LowerCtx) (n : LowerNode)
    (h : checkFactsWith production ctx n = true) : NodeSimulationWith (withFacts abiK) (ABIInvariant ctx) ctx n := by
  simp only [checkFactsWith, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  next dst fn args body j hcode hsucc =>
    split at h
    next s f hn hfc =>
      split at h
      next blk hblkc =>
        obtain ⟨⟨sh, a, b⟩, hplan, h⟩ := List.any_eq_true.mp h
        obtain ⟨h, hguard⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨h, hprotect⟩ := Bool.and_eq_true_iff.mp h
        have hout := of_decide_eq_true hprotect
        simp only [sliceOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdecl, hsafe⟩, hslice⟩, hloc⟩, hnd⟩, ha⟩, hb⟩, hbody⟩, hdepth⟩, hjps⟩,
          hjp⟩, hvars⟩ := h
        intro ks x ms ic cs hrel _
        obtain ⟨code, env, k, mc, hms, hc, ⟨hk, hfacts⟩, hd, hf, hb', ⟨blk', hblk', hstmts⟩,
          hm, hh, hsp, hro, hv, hj⟩ := hrel
        have hhere := cursor_atLoc (hfacts ic List.mem_cons_self) hf hb' hblk' hstmts
        subst ms
        rw [hc, hcode]
        refine ⟨?_, ?_⟩
        · intro y hstep
          cases hstep
        · intro code' env' k' mc' hstep
          obtain ⟨xs, hxs, hprim⟩ := planWithFacts_sound hhere hv hplan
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
            · constructor
              · change ABIFramesScoped ctx x (modeOf ctx s.irLoc.helperLabel?) _ s.irLoc.helperLabel? s.kont k ks cs
                have hlabel : s.irLoc.helperLabel? = n.irLoc.helperLabel? := by simp [hloc]
                rw [hlabel, hdepth.1]
                apply ABIFramesScoped.transport hk
                  (guarded_eval _ ic _ st' n.irLoc hrest halu hev ⟨hf, hb', blk, hblkc, hstmts⟩
                    (by simpa only [Shape.stmts_length] using hguard))
                intro sg hsg
                have hav : ∀ w ∈ sh.writes w1 w2 w3 w4 rd, avoids w (.reg sg.out) = true := by
                  intro w hw
                  have hn : w ≠ sg.out := fun he => hout sg hsg (he ▸ hw)
                  simpa [avoids] using hn
                exact (hch.matches (.reg sg.out) (.scalar (ic.st.vregs sg.out)) hav rfl).symm
              · exact StackSegs_preserves_facts (compute_checked ctx.target)
                  (StackSegs.of_segs hseg cs) hfacts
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


theorem checkWidenZeroStep_sound_abi {ctx n}
    (h : LowerWidenZeroStep.checkWidenZeroStep ctx n = true) :
    NodeSimulationWith (withFacts abiK) (ABIInvariant ctx) ctx n := by
  apply LowerWidenZeroStep.checkWidenZeroStep_sound_with (fun hloc hkont hk => ?_) h
  simpa only [abiK, abiScopedK, hloc, hkont] using hk

def checkFacts (ctx : LowerCtx) (n : LowerNode) : Bool :=
  LowerWidenZeroStep.checkWidenZeroStep ctx n ||
    (checkFactsWith false ctx n || checkFactsWith true ctx n)

theorem checkFacts_sound (ctx : LowerCtx) (n : LowerNode) (h : checkFacts ctx n = true) :
    NodeSimulationWith (withFacts abiK) (ABIInvariant ctx) ctx n := by
  obtain hz | h := Bool.or_eq_true_iff.mp h
  · exact checkWidenZeroStep_sound_abi hz
  obtain h | h := Bool.or_eq_true_iff.mp h
  · exact facts_sound false ctx n h
  · exact facts_sound true ctx n h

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

/-- Scalar helper calls independently check the maximal zero-store prefix. -/
def checkScalarHelperPrefix (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .helperCall && match n.srcCode, n.succs with
  | .letBind dst (.app fn args) _, [jc, jr] => Id.run do
    let some decl := findDecl ctx.source fn | return false
    let some f := n.irLoc.func? ctx.target | return false
    let some b := findBlock? f.blocks.toList n.irLoc.blockId | return false
    let .call rd lbl regs :: _ := b.stmts.toList.drop n.irLoc.stmtIdx | return false
    let some hf := findHelper? ctx.target.helpers.toList lbl | return false
    let some cb := findBlock? hf.blocks.toList 0 | return false
    let some zeros := zeroPrefix? hf cb.stmts.toList | return false
    let some c := ctx.cert.nodes[jc]? | return false
    let some s := ctx.cert.nodes[jr]? | return false
    let some rs := argumentReps n.varMap args regs.toList | return false
    let some sm := bindReps [] decl.params rs | return false
    let some im := bindReps [] hf.params.toList (regs.toList.map VarRep.reg) | return false
    return ctx.cert.helpers.toList.any (fun hb =>
      decide (hb.declName = fn ∧ hb.helperLabel = lbl ∧ hb.entryNode = jc)) &&
      decide (hf.isEntry = false ∧ decl.params.length = args.length ∧ regs.size = hf.params.size ∧
      c.srcCode = decl.body ∧ c.irLoc = ⟨some lbl, 0, zeros.length⟩ ∧
      (c.callDepth? = none ∨ c.callDepth? = n.callDepth?.map (· + 1)) ∧
      c.jpMap = [] ∧ c.kont.site = none ∧ Flow n s ∧ resumeSafe ctx n s dst rd ∧
      (∀ p ∈ decl.params, ∃ e ∈ c.varMap, e.1 = p) ∧
      (∀ p ∈ n.varMap, p.1 ≠ dst → p ∈ s.varMap) ∧ n.jpMap = s.jpMap) &&
      c.varMap.all (fun p => match p.2 with
        | .reg r => decide (sm.lookup? p.1 = some ((im.lookup? r).getD (.constScalar 0)) ∧
            (im.lookup? r).getD (.constScalar 0) ≠ .erased)
        | .erased => decide (sm.lookup? p.1 = some .erased)
        | _ => false)
  | _, _ => false

/-- Scalar calls protect a fallible parent's output register from their return destination. -/
def checkScalarHelperCallABI (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkScalarHelperPrefix ctx n &&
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
    (hn : n ∈ ctx.cert.nodes.toList)
    (hABI : checkScalarHelperCallABI ctx n = true) : CoreSimulationABI ctx n := by
  obtain ⟨h, hextra⟩ := Bool.and_eq_true_iff.mp hABI
  simp only [checkScalarHelperPrefix, Bool.and_eq_true] at h
  obtain ⟨hrule, h⟩ := h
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
    rename_i zeros hzeros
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
    intro ks x ms ic cs hrel hscratch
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
    let call : CallSyntax := ⟨rd, lbl, regs, none, zeroReservations ctx lbl⟩
    have hsyntax : callSyntax? ctx n = some call := by
      simp [callSyntax?, hfunc, ← hb, hblock, hcall, call]
    have hsite : siteMode? ctx n = some none := by
      have hrule' : n.rule = .helperCall := by simpa using hrule
      simp [siteMode?, hsyntax, hsucc, hrule']
    have hprivate := scratch_at_node (n := n) (by simpa only [hms, he] using hscratch.1)
      hn hd (Frames.length hk) hsp hsyntax hsite (by simp [bufferSafe, hfunc, call])
    have hzpriv := scratch_zero_words hhelper hcb hzeros (show call.zeros = zeroReservations ctx call.label from rfl)
      hprivate
    let ci := calleeInit ic callee cb regs
    let ce := zeroCursor ci zeros
    have hzrun : IRSegs ctx.target ci ce := zeroPrefix_run _ _ _ (by
      simpa [ci, calleeInit] using hzeros)
    have hzmem : MemAgreeOutside x.privateRegion mc.mem ce.st.mem :=
      zeroPrefix_preserves_outside_private (st := ci.st)
        (by simpa [ci, calleeInit, initFuncIRState] using hm) zeros (by
          simpa [ci, calleeInit, initFuncIRState] using hzpriv)
    have hk' : LowerHelperABI.abiK ctx c x ce (.call dst body env :: k)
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
          ce, ic :: cs, hc,
          .step (.push hcall' hhelper (by simpa using hsize) hcb) (StackSegs.of_segs hzrun _), ?_⟩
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
        · simpa [hloc, IRLoc.func?, ce, zeroCursor, ci, calleeInit] using hhelper
        · simp [hloc, ce, zeroCursor, ci, calleeInit]
        · simp [hloc, ce, zeroCursor, ci, calleeInit]
        · exact hzmem
        · simpa [ce, zeroCursor, ci, List.length_cons] using calleeInit_depth ic callee cb regs x ks.length hsp
        · simpa [ce, zeroCursor, zeroState, ci, calleeInit, initFuncIRState] using hro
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
              simpa [ce, zeroCursor, zeroState, ci, calleeInit, initFuncIRState, VarRep.Matches,
                List.map_map, Function.comp_def, word] using hi
          | erased =>
            simp only [hr, decide_eq_true_eq] at hvp
            exact ⟨.erased, by simp [symbolicEnv, hvp, value], True.intro⟩
          | constScalar => simp [hr] at hvp
          | constNat => simp [hr] at hvp
          | boolReg => simp [hr] at hvp
          | joinedStep => simp [hr] at hvp
          | ctorTag => simp [hr] at hvp
        · rw [hj]
          exact JpEnvRel.nil _ _ _


/-- A scalar hardware call suspends the caller's complete local continuation.
    Callees with private initialization remain on the legacy scratch-aware path. -/
def checkSuspendedCall (ctx : LowerCtx) (n : LowerNode) : Bool :=
  pendingNotAt ctx n.kont.site n.irLoc && (  checkScalarHelperCallABI ctx n &&
    match n.succs, n.irLoc.func? ctx.target with
    | [jc, jr], some f =>
      match ctx.cert.nodes[jc]?, ctx.cert.nodes[jr]?, findBlock? f.blocks.toList n.irLoc.blockId with
      | some c, some s, some blk =>
        match blk.stmts.toList.drop n.irLoc.stmtIdx with
        | .call _ lbl _ :: _ => decide (
            suspendedLabel ctx c.irLoc.helperLabel? = true ∧
            c.kont = .direct none ∧ s.kont = n.kont ∧ zeroReservations ctx lbl = [] ∧
            scalarizedOkLabel ctx c.irLoc.helperLabel? = false)
        | _ => false
      | _, _, _ => false
    | _, _ => false)

theorem checkSuspendedCall_sound (ctx : LowerCtx) (n : LowerNode)
    (hABI : checkSuspendedCall ctx n = true) : NodeSimulationABI ctx n := by
  obtain ⟨hguard, hABI⟩ := Bool.and_eq_true_iff.mp hABI
  obtain ⟨hABI, hgate⟩ := Bool.and_eq_true_iff.mp hABI
  obtain ⟨h, hextra⟩ := Bool.and_eq_true_iff.mp hABI
  simp only [checkScalarHelperPrefix, Bool.and_eq_true] at h
  obtain ⟨hrule, h⟩ := h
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
    rename_i zeros hzeros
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
    have hg : suspendedLabel ctx c.irLoc.helperLabel? = true ∧
        c.kont = .direct none ∧ s.kont = n.kont ∧
        zeroReservations ctx lbl = [] ∧ scalarizedOkLabel ctx c.irLoc.helperLabel? = false := by
      simpa [hsucc, hc, hs, hf, hblk, hcall, decide_eq_true_eq] using hgate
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
    have hz : zeros = [] := by
      have hz' := hg.2.2.2.1
      simpa [zeroReservations, hhelper, hcb, hzeros] using hz'
    let ci := calleeInit ic callee cb regs
    let ce := zeroCursor ci zeros
    have hzrun : IRSegs ctx.target ci ce := zeroPrefix_run _ _ _ (by
      simpa [ci, calleeInit] using hzeros)
    have hzmem : MemAgreeOutside x.privateRegion mc.mem ce.st.mem :=
      by simpa [ce, hz, zeroCursor, zeroState, ci, calleeInit, initFuncIRState, packMemory] using hm
    have hk' : abiK ctx c x ce (.call dst body env :: k)
        (⟨jr, rd⟩ :: ks) (ic :: cs) := by
      change ABIFramesScoped ctx x (modeOf ctx c.irLoc.helperLabel?) _ c.irLoc.helperLabel? c.kont _ _ _
      rw [hextra'.1, hg.2.1]
      refine .scalarCall rfl hg.1 hg.2.2.2.2 hwait.1 hs ?_ ?_ ?_
      · rw [hg.2.2.1]
        exact pendingNotAt_sound hguard ⟨hfunc, hb, blk, hblock, hstmts⟩
      · simpa [hresume.2.1] using hwait.2.2
      · simpa [abiK, abiScopedK, hresume.2.1, hg.2.2.1] using hk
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
          ce, ic :: cs, hc,
          .step (.push hcall' hhelper (by simpa using hsize) hcb) (StackSegs.of_segs hzrun _), ?_⟩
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
        · simpa [hloc, IRLoc.func?, ce, zeroCursor, ci, calleeInit] using hhelper
        · simp [hloc, ce, zeroCursor, ci, calleeInit]
        · simp [hloc, ce, zeroCursor, ci, calleeInit]
        · exact hzmem
        · simpa [ce, zeroCursor, ci, List.length_cons] using calleeInit_depth ic callee cb regs x ks.length hsp
        · simpa [ce, zeroCursor, zeroState, ci, calleeInit, initFuncIRState] using hro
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
              simpa [ce, zeroCursor, zeroState, ci, calleeInit, initFuncIRState, VarRep.Matches,
                List.map_map, Function.comp_def, word] using hi
          | erased =>
            simp only [hr, decide_eq_true_eq] at hvp
            exact ⟨.erased, by simp [symbolicEnv, hvp, value], True.intro⟩
          | constScalar => simp [hr] at hvp
          | constNat => simp [hr] at hvp
          | boolReg => simp [hr] at hvp
          | joinedStep => simp [hr] at hvp
          | ctorTag => simp [hr] at hvp
        · rw [hj]
          exact JpEnvRel.nil _ _ _


def checkScalarizedOkPrefix (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .helperCall && match n.srcCode, n.succs with
  | .letBind dst (.app fn args) _, [jc, jr] => Id.run do
    let some decl := findDecl ctx.source fn | return false
    let some f := n.irLoc.func? ctx.target | return false
    let some b := findBlock? f.blocks.toList n.irLoc.blockId | return false
    let .call rd lbl regs :: _ := b.stmts.toList.drop n.irLoc.stmtIdx | return false
    let some hf := findHelper? ctx.target.helpers.toList lbl | return false
    let some cb := findBlock? hf.blocks.toList 0 | return false
    let some zeros := zeroPrefix? hf cb.stmts.toList | return false
    let some c := ctx.cert.nodes[jc]? | return false
    let some s := ctx.cert.nodes[jr]? | return false
    let some rs := argumentReps n.varMap args regs.toList | return false
    let some sm := bindReps [] decl.params rs | return false
    let some im := bindReps [] hf.params.toList (regs.toList.map VarRep.reg) | return false
    return ctx.cert.helpers.toList.any (fun hb =>
      decide (hb.declName = fn ∧ hb.helperLabel = lbl ∧ hb.entryNode = jc)) &&
      decide (hf.isEntry = false ∧ decl.params.length = args.length ∧ regs.size = hf.params.size ∧
      c.srcCode = decl.body ∧ c.irLoc = ⟨some lbl, 0, zeros.length⟩ ∧
      (c.callDepth? = none ∨ c.callDepth? = n.callDepth?.map (· + 1)) ∧
      c.jpMap = [] ∧ c.kont.site = none ∧ Flow n s ∧
      scalarizedOkResumeSafe ctx n s dst rd (scalarizedOkBoolLabel ctx c.irLoc.helperLabel?) ∧
      (∀ p ∈ decl.params, ∃ e ∈ c.varMap, e.1 = p) ∧
      (∀ p ∈ n.varMap, p.1 ≠ dst → p ∈ s.varMap) ∧ n.jpMap = s.jpMap) &&
      c.varMap.all (fun p => match p.2 with
        | .reg r => decide (sm.lookup? p.1 = some ((im.lookup? r).getD (.constScalar 0)) ∧
            (im.lookup? r).getD (.constScalar 0) ≠ .erased)
        | .erased => decide (sm.lookup? p.1 = some .erased)
        | _ => false)
  | _, _ => false

def checkScalarizedOkCallABI (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkScalarizedOkPrefix ctx n &&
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

def checkScalarizedOkResume (ctx : LowerCtx) (n : LowerNode) : Bool :=
  pendingNotAt ctx n.kont.site n.irLoc && (  checkScalarizedOkCallABI ctx n &&
    match n.succs, n.irLoc.func? ctx.target with
    | [jc, jr], some f =>
      match ctx.cert.nodes[jc]?, ctx.cert.nodes[jr]?, findBlock? f.blocks.toList n.irLoc.blockId with
      | some c, some s, some blk =>
        match blk.stmts.toList.drop n.irLoc.stmtIdx with
        | .call _ lbl _ :: _ => decide (
            scalarizedOkLabel ctx c.irLoc.helperLabel? = true ∧
            c.kont = .direct none ∧ s.kont = n.kont ∧ zeroReservations ctx lbl = [])
        | _ => false
      | _, _, _ => false
    | _, _ => false)

theorem checkScalarizedOkResume_sound (ctx : LowerCtx) (n : LowerNode)
    (hABI : checkScalarizedOkResume ctx n = true) : NodeSimulationABI ctx n := by
  obtain ⟨hguard, hABI⟩ := Bool.and_eq_true_iff.mp hABI
  obtain ⟨hABI, hgate⟩ := Bool.and_eq_true_iff.mp hABI
  obtain ⟨h, hextra⟩ := Bool.and_eq_true_iff.mp hABI
  simp only [checkScalarizedOkPrefix, Bool.and_eq_true] at h
  obtain ⟨hrule, h⟩ := h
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
    rename_i zeros hzeros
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
    have hg : scalarizedOkLabel ctx c.irLoc.helperLabel? = true ∧
        c.kont = .direct none ∧ s.kont = n.kont ∧
        zeroReservations ctx lbl = [] := by
      simpa [hsucc, hc, hs, hf, hblk, hcall, decide_eq_true_eq] using hgate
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
    have hwait : ScalarizedOkWait ctx x dst body env ⟨jr, rd⟩ ic ks.length
        (scalarizedOkBoolLabel ctx c.irLoc.helperLabel?) := by
      refine ⟨lbl, regs, rest, s, hcall', hs, ?_, ?_, ?_, ⟨blk, hblock, hrest⟩,
        hsp, hro, ?_, ?_, hresumeDepth, ?_, ?_⟩
      · simpa [scalarizedOkResumeSafe, hcode] using hresume.1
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
    have hz : zeros = [] := by
      have hz' := hg.2.2.2
      simpa [zeroReservations, hhelper, hcb, hzeros] using hz'
    let ci := calleeInit ic callee cb regs
    let ce := zeroCursor ci zeros
    have hzrun : IRSegs ctx.target ci ce := zeroPrefix_run _ _ _ (by
      simpa [ci, calleeInit] using hzeros)
    have hzmem : MemAgreeOutside x.privateRegion mc.mem ce.st.mem :=
      by simpa [ce, hz, zeroCursor, zeroState, ci, calleeInit, initFuncIRState, packMemory] using hm
    have hk' : abiK ctx c x ce (.call dst body env :: k)
        (⟨jr, rd⟩ :: ks) (ic :: cs) := by
      change ABIFramesScoped ctx x (modeOf ctx c.irLoc.helperLabel?) _ c.irLoc.helperLabel? c.kont _ _ _
      rw [hextra'.1, hg.2.1]
      refine .okCall rfl hg.1 hwait hs ?_ ?_ ?_
      · rw [hg.2.2.1]
        exact pendingNotAt_sound hguard ⟨hfunc, hb, blk, hblock, hstmts⟩
      · simpa [hresume.2.1] using hextra'.2
      · simpa [abiK, abiScopedK, hresume.2.1, hg.2.2.1] using hk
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
          ce, ic :: cs, hc,
          .step (.push hcall' hhelper (by simpa using hsize) hcb) (StackSegs.of_segs hzrun _), ?_⟩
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
        · simpa [hloc, IRLoc.func?, ce, zeroCursor, ci, calleeInit] using hhelper
        · simp [hloc, ce, zeroCursor, ci, calleeInit]
        · simp [hloc, ce, zeroCursor, ci, calleeInit]
        · exact hzmem
        · simpa [ce, zeroCursor, ci, List.length_cons] using calleeInit_depth ic callee cb regs x ks.length hsp
        · simpa [ce, zeroCursor, zeroState, ci, calleeInit, initFuncIRState] using hro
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
              simpa [ce, zeroCursor, zeroState, ci, calleeInit, initFuncIRState, VarRep.Matches,
                List.map_map, Function.comp_def, word] using hi
          | erased =>
            simp only [hr, decide_eq_true_eq] at hvp
            exact ⟨.erased, by simp [symbolicEnv, hvp, value], True.intro⟩
          | constScalar => simp [hr] at hvp
          | constNat => simp [hr] at hvp
          | boolReg => simp [hr] at hvp
          | joinedStep => simp [hr] at hvp
          | ctorTag => simp [hr] at hvp
        · rw [hj]
          exact JpEnvRel.nil _ _ _



namespace MemoryLift

open LeanSVM.Compiler.LowerMemory

def check (ctx : LowerCtx) (n : LowerNode) : Bool :=
  pendingNotAt ctx n.kont.site n.irLoc &&
    (checkMemory ctx n && match access? ctx n, modeOf ctx n.irLoc.helperLabel? with
  | some a, some sg => !a.load || decide (sg.out ≠ a.reg)
  | some _, none => true
  | none, _ => false)

private theorem frames {ctx n x ic k ks cs a rest} {s : LowerNode}
    (h : check ctx n = true) (ha : access? ctx n = some a)
    (hloc : s.irLoc = { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 1 })
    (hflow : Flow n s) (hk : abiK ctx n x ic k ks cs)
    (hfuture : GuardedFuture ctx n.kont.site ic { ic with stmts := rest, st := a.apply ic.st }) :
    ABIFramesScoped ctx x (modeOf ctx s.irLoc.helperLabel?)
      { ic with stmts := rest, st := a.apply ic.st } s.irLoc.helperLabel? s.kont k ks cs := by
  have hlabel : s.irLoc.helperLabel? = n.irLoc.helperLabel? := by simp [hloc]
  rw [hlabel, hflow.1]
  apply ABIFramesScoped.transport hk hfuture
  intro sg hm
  have hg := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2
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
      IRStep ctx.target ic { ic with stmts := rest, st := a.apply ic.st } := by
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
    all_goals refine ⟨rest, ?_, .plain (hs.trans hd) rfl ?_⟩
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
  obtain ⟨hguard, hABI'⟩ := Bool.and_eq_true_iff.mp hABI
  have h := (Bool.and_eq_true_iff.mp hABI').1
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
      have hobs := sourceLoads (Bool.and_eq_true_iff.mp hABI').1 hrel hp.2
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
          refine ⟨j, by simp [hsucc], s, ks, _, cs, hn, StackSegs.of_segs (.single hseg) cs, ?_⟩
          refine ⟨body, env.bind dst (a.result ic.st mc), k, a.machine ic.st mc, rfl,
            hbody.symm, frames hABI ha hloc hdepth hk
              (.single_checked hguard ⟨hf, hb, blk, hblk, hstmts⟩ hseg), hdepth.depth hd,
            ?_, ?_, ⟨blk, hblk, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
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

namespace OrdinaryLift

abbrev StateRel := StateRelWith abiK
abbrev NodeSimulation (ctx : LowerCtx) (n : LowerNode) :=
  NodeSimulationWith abiK (fun _ _ => True) ctx n
abbrev RuleSound (check : LowerCtx → LowerNode → Bool) :=
  ∀ ctx n, check ctx n = true → NodeSimulation ctx n

/-- Parallel branch parameters may not overwrite the hidden output pointer. -/
def checkJumpSafe (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match modeOf ctx n.irLoc.helperLabel?, n.irLoc.func? ctx.target with
  | some sg, some f => f.blocks.toList.all (fun b => decide (sg.out ∉ b.params.toList))
  | _, _ => true

def JumpSafe (ctx : LowerCtx) (n : LowerNode) : Prop :=
  checkJumpSafe ctx n = true

instance (ctx : LowerCtx) (n : LowerNode) : Decidable (JumpSafe ctx n) :=
  inferInstanceAs (Decidable (checkJumpSafe ctx n = true))

class JumpGuard (ctx : LowerCtx) (n : LowerNode) : Prop where
  out : JumpSafe ctx n
  departure : pendingNotAt ctx n.kont.site n.irLoc = true

namespace Control
open LeanSVM.Compiler.LowerControl
theorem jump_rel {ctx : LowerCtx} {n s : LowerNode} [JumpGuard ctx n] {ks : List CallFrameRel} {x : Input}
    {env env' : MonoEnv} {k : MonoKont} {mc : MonoMach} {ic : IRCursor} {cs : List IRCursor}
    {tb : Block} {tgt : BlockId} {args : Array VReg} {code' : MonoCode}
    (hrel : StateRel ctx n ks x (.running n.srcCode env k mc) ic cs)
    (hfind : findBlock? ic.func.blocks.toList tgt = some tb)
    (hloc : s.irLoc = ⟨n.irLoc.helperLabel?, tgt, 0⟩)
    (hdep : Flow n s)
    (hcode : code' = s.srcCode)
    (hv : ∀ p ∈ s.varMap, ∃ val, env'.vars p.1 = some val ∧
      p.2.Matches (jumpCursor ic tb tgt args).st val)
    (hj : JpEnvRel ctx s.jpMap env'.jps (jumpCursor ic tb tgt args).st)
    (hfuture : GuardedFuture ctx n.kont.site ic (jumpCursor ic tb tgt args)) :
    StateRel ctx s ks x (.running code' env' k mc) (jumpCursor ic tb tgt args) cs := by
  obtain ⟨code, env0, k0, mc0, hms, _, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩, hm, hh, hsp, hro,
    _, _⟩ := hrel
  cases hms
  unfold jumpCursor
  refine ⟨code', env', k, mc, rfl, hcode, (by
    change ABIFramesScoped ctx x (modeOf ctx s.irLoc.helperLabel?) _ s.irLoc.helperLabel? s.kont k ks cs
    rw [hloc, hdep.1]
    apply ABIFramesScoped.transport hk hfuture
    intro sg hsg
    apply Eq.symm
    apply bindParallelVals_vregs_not_mem
    intro q v hq heq
    have hs := JumpGuard.out (ctx := ctx) (n := n)
    simp only [JumpSafe, checkJumpSafe, hsg, hf] at hs
    have hn := of_decide_eq_true
      (List.all_eq_true.mp hs tb (List.mem_of_find?_eq_some hfind))
    exact hn (heq ▸ (List.of_mem_zip hq).1)),
    hdep.depth hd, ?_, ?_, ⟨tb, hfind, ?_⟩, ?_, hh, ?_, ?_, hv, hj⟩
  · rw [hloc]
    exact hf
  · rw [hloc]
  · rw [hloc]
    rfl
  · simpa [LowerProofs.bindBlockParams, LowerProofs.bindParallelVals_mem] using hm
  · simpa [LowerProofs.bindBlockParams, LowerProofs.bindParallelVals_stackPtr] using hsp
  · simpa [LowerProofs.bindBlockParams] using hro


theorem same_rel {ctx : LowerCtx} {n s : LowerNode} {ks : List CallFrameRel} {x : Input}
    {env env' : MonoEnv} {k : MonoKont} {mc : MonoMach} {ic : IRCursor} {cs : List IRCursor}
    {code' : MonoCode}
    (hrel : StateRel ctx n ks x (.running n.srcCode env k mc) ic cs)
    (hloc : s.irLoc = n.irLoc) (hdep : Flow n s)
    (hcode : code' = s.srcCode)
    (hv : ∀ p ∈ s.varMap, ∃ val, env'.vars p.1 = some val ∧ p.2.Matches ic.st val)
    (hj : JpEnvRel ctx s.jpMap env'.jps ic.st) :
    StateRel ctx s ks x (.running code' env' k mc) ic cs := by
  obtain ⟨code, env0, k0, mc0, hms, _, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩, hm, hh, hsp, hro,
    _, _⟩ := hrel
  cases hms
  refine ⟨code', env', k, mc, rfl, hcode, (by simpa only [abiK, abiScopedK, hloc, hdep.1] using hk), hdep.depth hd,
    (hloc ▸ hf), (hloc ▸ hb),
    ⟨blk, hblk, hloc ▸ hstmts⟩, hm, hh, hsp, hro, hv, hj⟩


theorem arm_sound {ctx : LowerCtx} {n : LowerNode} [JumpGuard ctx n] {body : MonoCode} {tgt : BlockId}
    {args : Array VReg} {ks : List CallFrameRel} {x : Input} {env : MonoEnv} {k : MonoKont}
    {mc : MonoMach} {ic : IRCursor} {cs : List IRCursor} {t : Term}
    (hA : armTo ctx n body tgt args = true)
    (hrel : StateRel ctx n ks x (.running n.srcCode env k mc) ic cs)
    (hT : termAt ctx n = some t) (hE : evalIRTerm t ic.st = .jump tgt args) :
    ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
      StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
      StateRel ctx n' ks' x (.running body env k mc) ic' cs' := by
  unfold armTo at hA
  simp only [List.any_eq_true] at hA
  obtain ⟨i, hi, hA⟩ := hA
  cases hn : ctx.cert.nodes[i]? with
  | none => simp [hn] at hA
  | some s =>
    simp only [hn, Bool.and_eq_true, decide_eq_true_eq] at hA
    obtain ⟨hbody, hArm⟩ := hA
    unfold armCheck at hArm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hArm
    obtain ⟨⟨hEdge, hjpsub⟩, hvm⟩ := hArm
    have hrel0 := hrel
    obtain ⟨_, env0, k0, mc0, hms, _, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩, hm, hh, hsp, hro,
      hv, hj⟩ := hrel0
    cases hms
    obtain ⟨tb, hbt, hfind, _, hnd, hprot, hloc, hdep, hstep⟩ :=
      edge_run hT hE hEdge hf hb hblk hstmts
    simp only [hbt, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.any_eq_true] at hvm
    refine ⟨i, hi, s, ks, _, cs, hn, StackSegs.of_segs (IRSegs.single hstep) cs, ?_⟩
    refine jump_rel hrel hfind hloc hdep hbody.symm ?_ ?_
      (.single_checked JumpGuard.departure ⟨hf, hb, blk, hblk, hstmts⟩ hstep)
    · intro p hp
      rcases hvm p hp with ⟨hpn, hav⟩ | ⟨q, hq, hq1, hq2⟩
      · obtain ⟨val, hval, hmt⟩ := hv p hpn
        exact ⟨val, hval, matches_bbp tb.params args ic.st (fun pr hpr => by simpa using hav pr hpr) hmt⟩
      · obtain ⟨val, hval, hmt⟩ := hv _ hq2
        cases val with
        | scalar w =>
          have hw : ic.st.vregs q.2 = w := hmt
          refine ⟨.scalar w, hval, ?_⟩
          rw [hq1]
          have hz := bpv_zip ic.st.vregs tb.params.toList args.toList ic.st hnd q.1 q.2 hq
          exact hz.trans hw
        | nat _ => exact absurd hmt (by simp [VarRep.Matches])
        | ctor _ _ => exact absurd hmt (by simp [VarRep.Matches])
        | erased => exact absurd hmt (by simp [VarRep.Matches])
    · exact jp_bbp tb.params args hprot (jp_subset hjpsub hj)


theorem sim_intro {ctx : LowerCtx} {n : LowerNode} (hnr : ∀ v, n.srcCode ≠ .ret v)
    (h : ∀ (ks : List CallFrameRel) (x : Input) (env : MonoEnv) (k : MonoKont) (mc : MonoMach)
      (ic : IRCursor) (cs : List IRCursor),
      StateRel ctx n ks x (.running n.srcCode env k mc) ic cs →
      ∀ code' env' k' mc', MonoStep ctx.source ctx.rodata (.running n.srcCode env k mc)
        (.running code' env' k' mc') →
      ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
        StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
        StateRel ctx n' ks' x (.running code' env' k' mc') ic' cs') :
    NodeSimulation ctx n := by
  intro ks x ms ic cs hrel _
  have hrel0 := hrel
  obtain ⟨code, env, k, mc, hms, hcode, _⟩ := hrel0
  subst hms
  subst hcode
  exact ⟨fun y hy => (noRet_noHalt hnr hy).elim, fun code' env' k' mc' hs =>
    h ks x env k mc ic cs hrel code' env' k' mc' hs⟩


theorem checkBranch_sound {ctx : LowerCtx} {n : LowerNode} [JumpGuard ctx n] {d : MonoVar}
    {alts : List (Nat × List MonoVar × MonoCode)} {dflt : Option MonoCode}
    (hc : n.srcCode = .cases d alts dflt) (h : checkBranch ctx n d alts dflt = true) :
    NodeSimulation ctx n := by
  refine sim_intro (fun v hv => nomatch hc.symm.trans hv) ?_
  intro ks x env k mc ic cs hrel code' env' k' mc' hstep
  rw [hc] at hstep
  cases hstep with
  | casesTake hJ =>
    unfold checkBranch at h
    cases hl : n.varMap.lookup? d with
    | none => simp [hl] at h
    | some rep =>
      cases rep with
      | reg r =>
        cases hT : termAt ctx n with
        | none => simp [hl, hT] at h
        | some t =>
          simp only [hl, hT] at h
          cases hs : branchShape alts dflt t with
          | none => simp [hs] at h
          | some sh =>
            obtain ⟨r', bT, bF, T, E⟩ := sh
            simp only [hs, Bool.and_eq_true, beq_iff_eq] at h
            obtain ⟨⟨hr, hTo⟩, hFo⟩ := h
            subst hr
            obtain ⟨_, env0, k0, mc0, hms, _, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩, hm, hh, hsp, hro,
              hv, hj⟩ := (id hrel)
            cases hms
            obtain ⟨val, hval, hmt⟩ := hv _ (lookup_mem hl)
            unfold casesTarget at hJ
            rw [hval] at hJ
            cases val with
            | scalar w =>
              have hw : ic.st.vregs r = w := hmt
              obtain ⟨rfl, hor⟩ := branchShape_sound hs env w _ _ hJ ic.st hw
              rcases hor with ⟨hE, rfl⟩ | ⟨hE, rfl⟩
              · exact arm_sound hTo hrel hT hE
              · exact arm_sound hFo hrel hT hE
            | nat _ => exact absurd hmt (by simp [VarRep.Matches])
            | ctor _ _ => exact absurd hmt (by simp [VarRep.Matches])
            | erased => exact absurd hmt (by simp [VarRep.Matches])
      | boolReg r =>
        cases hT : termAt ctx n with
        | none => simp [hl, hT] at h
        | some t =>
          simp only [hl, hT] at h
          cases hs : branchShape alts dflt t with
          | none => simp [hs] at h
          | some sh =>
            obtain ⟨r', bT, bF, T, E⟩ := sh
            simp only [hs, Bool.and_eq_true, beq_iff_eq] at h
            obtain ⟨⟨hr, hTo⟩, hFo⟩ := h
            subst hr
            obtain ⟨_, env0, k0, mc0, hms, _, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩, hm, hh, hsp, hro,
              hv, hj⟩ := (id hrel)
            cases hms
            obtain ⟨val, hval, hmt⟩ := hv _ (lookup_mem hl)
            unfold casesTarget at hJ
            rw [hval] at hJ
            obtain ⟨w, hw, hsel⟩ := selectAlt_boolReg hmt env alts dflt
            dsimp only at hJ
            rw [hsel] at hJ
            obtain ⟨rfl, hor⟩ := branchShape_sound hs env w _ _ hJ ic.st hw
            rcases hor with ⟨hE, rfl⟩ | ⟨hE, rfl⟩
            · exact arm_sound hTo hrel hT hE
            · exact arm_sound hFo hrel hT hE
      | constScalar _ => simp [hl] at h
      | constNat _ => simp [hl] at h
      | erased => simp [hl] at h
      | joinedStep _ _ => simp [hl] at h
      | ctorTag _ _ => simp [hl] at h


/-- Only comparison-block departures decoded by this switch are checked. -/
def switchGuards (ctx : LowerCtx) (site : Option (Nat × MonoVar)) (label : Option String) (f : Func) :
    List (Nat × List MonoVar × MonoCode) → Option MonoCode → Term → BlockId → Bool
  | [], _, _, _ => true
  | a :: rest, dflt, t, bid =>
    (match findBlock? f.blocks.toList bid with
    | some blk => pendingNotAt ctx site ⟨label, bid, blk.stmts.size⟩
    | none => false) &&
    match branchShape (a :: rest) dflt t with
    | some _ => true
    | none => match t with
      | .brCmpImm .eq _ _ _ _ next _ => match findBlock? f.blocks.toList next with
        | some nb => switchGuards ctx site label f rest dflt nb.term next
        | none => false
      | _ => false

private theorem switch_guarded {f : Func} {r : VReg} {alts : List (Nat × List MonoVar × MonoCode)}
    {dflt : Option MonoCode} {t : Term} {arms : List (MonoCode × BlockId)}
    (h : switchChain? f r alts dflt t = some arms) {ctx : LowerCtx}
    {site : Option (Nat × MonoVar)} {label : Option String} {ic : IRCursor} {blk : Block}
    (hf : ic.func = f) (hb : findBlock? f.blocks.toList ic.bid = some blk)
    (ht : blk.term = t) (hnil : ic.stmts = [])
    (ha : ∀ a ∈ arms, ∃ tb, findBlock? f.blocks.toList a.2 = some tb ∧ tb.params = #[])
    (env : MonoEnv) (v : UInt64) (env' : MonoEnv) (body : MonoCode)
    (hs : selectAlt env alts dflt (.scalar v) = some (env', body)) (hv : ic.st.vregs r = v)
    (hlabel : (IRLoc.mk label 0 0).func? ctx.target = some f)
    (hguard : switchGuards ctx site label f alts dflt t ic.bid = true) :
    env' = env ∧ ∃ tgt tb, (body, tgt) ∈ arms ∧
      findBlock? f.blocks.toList tgt = some tb ∧ tb.params = #[] ∧
      IRSegs ctx.target ic { ic with bid := tgt, stmts := tb.stmts.toList } ∧
        GuardedFuture ctx site ic { ic with bid := tgt, stmts := tb.stmts.toList } := by
  induction alts generalizing t arms ic blk with
  | nil => simp [switchChain?] at h
  | cons a rest ih =>
    obtain ⟨k, ps, b⟩ := a
    obtain ⟨hstart, hguard⟩ := Bool.and_eq_true_iff.mp hguard
    have hstart : pendingNotAt ctx site ⟨label, ic.bid, blk.stmts.size⟩ = true := by
      simpa only [hb] using hstart
    have hnot := pendingNotAt_sound hstart
      (show (IRLoc.mk label ic.bid blk.stmts.size).AtCursor ctx.target ic from
        ⟨by simpa only [IRLoc.func?, hf] using hlabel, rfl, blk, hf ▸ hb, by simp [hnil]⟩)
    simp only [switchChain?] at h
    cases hshape : branchShape ((k, ps, b) :: rest) dflt t with
    | some sh =>
      obtain ⟨r', yes, no, T, E⟩ := sh
      simp only [hshape] at h
      simp only [hshape] at hguard
      split at h
      next hok =>
        obtain ⟨rfl, hT, hE⟩ := hok
        cases h
        obtain ⟨henv, hor⟩ := branchShape_sound hshape env v env' body hs ic.st hv
        refine ⟨henv, ?_⟩
        rcases hor with ⟨heval, rfl⟩ | ⟨heval, rfl⟩
        · obtain ⟨tb, htb, hp⟩ := ha (body, T.1) (by simp)
          refine ⟨T.1, tb, by simp, htb, hp, ?_⟩
          have hj : IRStep ctx.target ic (jumpCursor ic tb T.1 #[]) :=
            .jump hnil (hf ▸ hb) (by simpa [ht, hT] using heval) (hf ▸ htb) (by simp [hp])
          simpa [jumpCursor, hp, LowerProofs.bindBlockParams, bindParallelVals] using
            And.intro (IRSegs.single hj) (GuardedFuture.single hnot hj)
        · obtain ⟨tb, htb, hp⟩ := ha (body, E.1) (by simp)
          refine ⟨E.1, tb, by simp, htb, hp, ?_⟩
          have hj : IRStep ctx.target ic (jumpCursor ic tb E.1 #[]) :=
            .jump hnil (hf ▸ hb) (by simpa [ht, hE] using heval) (hf ▸ htb) (by simp [hp])
          simpa [jumpCursor, hp, LowerProofs.bindBlockParams, bindParallelVals] using
            And.intro (IRSegs.single hj) (GuardedFuture.single hnot hj)
      next => simp at h
    | none =>
      simp only [hshape] at h
      simp only [hshape] at hguard
      split at h
      next r' imm hit ys nextBid ns hguardBranch =>
        split at h
        next hok =>
          obtain ⟨rfl, himm, rfl, rfl⟩ := hok
          cases hnb : findBlock? f.blocks.toList nextBid with
          | none => simp [hnb] at h
          | some nb =>
            simp only [hnb] at h
            split at h
            next hempty =>
              obtain ⟨hp, hstmts⟩ := hempty
              obtain ⟨tail, htail, rfl⟩ := Option.map_eq_some_iff.mp h
              by_cases heq : v = signExt32 imm
              · have htag : k = v.toNat := by simpa [heq] using himm.symm
                simp [selectAlt, htag, bindAll] at hs
                obtain ⟨rfl, rfl⟩ := hs
                obtain ⟨tb, htb, hparams⟩ := ha (b, hit) (by simp)
                refine ⟨rfl, hit, tb, by simp, htb, hparams, ?_⟩
                have hj : IRStep ctx.target ic (jumpCursor ic tb hit #[]) :=
                  .jump hnil (hf ▸ hb) (by simp [ht, evalIRTerm, hv, heq, CmpOp.evalU64])
                    (hf ▸ htb) (by simp [hparams])
                simpa [jumpCursor, hparams, LowerProofs.bindBlockParams, bindParallelVals] using
                  And.intro (IRSegs.single hj) (GuardedFuture.single hnot hj)
              · have htag : k ≠ v.toNat := by
                  intro he
                  exact heq (UInt64.toNat_inj.mp (he.symm.trans himm.symm))
                have hsel : selectAlt env rest dflt (.scalar v) = some (env', body) := by
                  simpa [selectAlt, htag] using hs
                let ci : IRCursor := { ic with bid := nextBid, stmts := [] }
                have hj : IRStep ctx.target ic ci := by
                  have hj0 : IRStep ctx.target ic (jumpCursor ic nb nextBid #[]) :=
                    .jump hnil (hf ▸ hb) (by simp [ht, evalIRTerm, hv, heq, CmpOp.evalU64])
                      (hf ▸ hnb) (by simp [hp])
                  simpa [jumpCursor, ci, hp, hstmts, LowerProofs.bindBlockParams, bindParallelVals] using hj0
                obtain ⟨henv, tgt, tb, hm, htb, hparams, hrun⟩ :=
                  ih htail (ic := ci) hf hnb rfl rfl
                    (fun a ha' => ha a (List.mem_cons_of_mem _ ha')) hsel hv
                    (by simpa only [hnb] using hguardBranch)
                refine ⟨henv, tgt, tb, List.mem_cons_of_mem _ hm, htb, hparams, ?_⟩
                exact ⟨(IRSegs.single hj).trans hrun.1, (GuardedFuture.single hnot hj).trans hrun.2⟩
            next => simp at h
        next => simp at h
      next => simp at h

theorem switchArm_sound {ctx : LowerCtx} {n : LowerNode} [JumpGuard ctx n] {body : MonoCode} {tgt : BlockId}
    {ks : List CallFrameRel} {x : Input} {env : MonoEnv} {k : MonoKont} {mc : MonoMach}
    {ic : IRCursor} {cs : List IRCursor} {tb : Block}
    (hA : armTo ctx n body tgt #[] = true)
    (hrel : StateRel ctx n ks x (.running n.srcCode env k mc) ic cs)
    (hfind : findBlock? ic.func.blocks.toList tgt = some tb) (hp : tb.params = #[])
    (hrun : IRSegs ctx.target ic (jumpCursor ic tb tgt #[]))
    (hguarded : GuardedFuture ctx n.kont.site ic (jumpCursor ic tb tgt #[])) :
    ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
      StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
      StateRel ctx n' ks' x (.running body env k mc) ic' cs' := by
  unfold armTo at hA
  obtain ⟨i, hi, hA⟩ := List.any_eq_true.mp hA
  cases hn : ctx.cert.nodes[i]? with
  | none => simp [hn] at hA
  | some s =>
    simp only [hn, Bool.and_eq_true, decide_eq_true_eq] at hA
    obtain ⟨hbody, hArm⟩ := hA
    obtain ⟨_, env0, k0, mc0, hms, _, hk, hd, hf, hb, hblk, hm, hh, hsp, hro, hv, hj⟩ := id hrel
    cases hms
    have hbt : blockAt ctx n tgt = some tb := by
      simpa [blockAt, hf] using hfind
    simp only [armCheck, edgeCheck, hbt, hp, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] at hArm
    obtain ⟨⟨⟨⟨hloc, hdep⟩, _⟩, hjpsub⟩, hvm⟩ := hArm
    refine ⟨i, hi, s, ks, _, cs, hn, StackSegs.of_segs hrun cs, ?_⟩
    refine jump_rel hrel hfind hloc hdep hbody.symm ?_ ?_ hguarded
    · intro p hmem
      have hpn : p ∈ n.varMap := by simpa using hvm p hmem
      obtain ⟨val, hval, hmt⟩ := hv p hpn
      exact ⟨val, hval, by simpa [jumpCursor, hp, LowerProofs.bindBlockParams, bindParallelVals] using hmt⟩
    · simpa [jumpCursor, hp, LowerProofs.bindBlockParams, bindParallelVals] using jp_subset hjpsub hj

def checkSwitchChain (ctx : LowerCtx) (n : LowerNode) (d : MonoVar)
    (alts : List (Nat × List MonoVar × MonoCode)) (dflt : Option MonoCode) : Bool :=
  LowerControl.checkSwitchChain ctx n d alts dflt &&
    match n.irLoc.func? ctx.target, termAt ctx n with
    | some f, some t => switchGuards ctx n.kont.site n.irLoc.helperLabel? f alts dflt t n.irLoc.blockId
    | _, _ => false

theorem checkSwitchChain_sound {ctx : LowerCtx} {n : LowerNode} [JumpGuard ctx n] {d : MonoVar}
    {alts : List (Nat × List MonoVar × MonoCode)} {dflt : Option MonoCode}
    (hc : n.srcCode = .cases d alts dflt) (h : checkSwitchChain ctx n d alts dflt = true) :
    NodeSimulation ctx n := by
  obtain ⟨h, hguard⟩ := Bool.and_eq_true_iff.mp h
  refine sim_intro (fun v hv => nomatch hc.symm.trans hv) ?_
  intro ks x env k mc ic cs hrel code' env' k' mc' hstep
  rw [hc] at hstep
  cases hstep with
  | casesTake hJ =>
    unfold LowerControl.checkSwitchChain at h
    split at h
    next r f t hl hf hT =>
      cases hs : switchChain? f r alts dflt t with
      | none => simp [hs] at h
      | some arms =>
        simp only [hs, List.all_eq_true] at h
        obtain ⟨_, env0, k0, mc0, hms, _, hk, hd, hfunc, hb, ⟨blk, hblk, hstmts⟩,
          hm, hh, hsp, hro, hv, hj⟩ := id hrel
        cases hms
        have hff : ic.func = f := Option.some.inj (hfunc.symm.trans hf)
        have hterm := hT
        unfold termAt at hterm
        simp only [hfunc] at hterm
        rw [← hb, hblk] at hterm
        dsimp only at hterm
        split at hterm
        next hle =>
          have ht : blk.term = t := Option.some.inj hterm
          have hnil : ic.stmts = [] := by
            rw [hstmts]
            exact List.drop_eq_nil_of_le (by simpa using hle)
          have ha : ∀ a ∈ arms, ∃ tb, findBlock? f.blocks.toList a.2 = some tb ∧ tb.params = #[] := by
            intro a ha
            have hcheck := (Bool.and_eq_true_iff.mp (h a ha)).2
            cases hbt : blockAt ctx n a.2 with
            | none => simp [hbt] at hcheck
            | some tb =>
              refine ⟨tb, ?_, ?_⟩
              · simpa [blockAt, hf] using hbt
              · simpa [hbt] using hcheck
          obtain ⟨val, hval, hmt⟩ := hv _ (lookup_mem hl)
          unfold casesTarget at hJ
          rw [hval] at hJ
          cases val with
          | scalar w =>
            obtain ⟨rfl, tgt, tb, hmem, hfind, hp, hrun, hguarded⟩ :=
              switch_guarded hs hff (hff ▸ hblk) ht hnil ha env w env' code' hJ hmt hf
                (by simpa only [hf, hT, ← hb] using hguard)
            have hA := (Bool.and_eq_true_iff.mp (h (code', tgt) hmem)).1
            apply switchArm_sound hA hrel (hff ▸ hfind) hp
            · simpa [jumpCursor, hp, LowerProofs.bindBlockParams, bindParallelVals] using hrun
            · simpa [jumpCursor, hp, LowerProofs.bindBlockParams, bindParallelVals] using hguarded
          | nat _ => exact absurd hmt (by simp [VarRep.Matches])
          | ctor _ _ => exact absurd hmt (by simp [VarRep.Matches])
          | erased => exact absurd hmt (by simp [VarRep.Matches])
        next => simp_all
    next => simp at h


theorem checkFold_sound {ctx : LowerCtx} {n : LowerNode} {d : MonoVar}
    {alts : List (Nat × List MonoVar × MonoCode)} {dflt : Option MonoCode}
    (hc : n.srcCode = .cases d alts dflt) (h : checkFold ctx n d alts dflt = true) :
    NodeSimulation ctx n := by
  refine sim_intro (fun v hv => nomatch hc.symm.trans hv) ?_
  intro ks x env k mc ic cs hrel code' env' k' mc' hstep
  rw [hc] at hstep
  cases hstep with
  | casesTake hJ =>
    unfold checkFold at h
    cases hl : n.varMap.lookup? d with
    | none => simp [hl] at h
    | some rep =>
      cases rep with
      | ctorTag tag fields =>
        cases hsu : n.succs with
        | nil => simp [hl, hsu] at h
        | cons i rest =>
          cases rest with
          | cons _ _ => simp [hl, hsu] at h
          | nil =>
            cases hn : ctx.cert.nodes[i]? with
            | none => simp [hl, hsu, hn] at h
            | some s =>
              simp only [hl, hsu, hn, Bool.and_eq_true, decide_eq_true_eq] at h
              obtain ⟨⟨⟨hloc, hdep⟩, hjpsub⟩, hsel⟩ := h
              obtain ⟨_, env0, k0, mc0, hms, _, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩, hm, hh, hsp, hro,
                hv, hj⟩ := (id hrel)
              cases hms
              obtain ⟨val, hval, hmt⟩ := hv _ (lookup_mem hl)
              unfold casesTarget at hJ
              rw [hval] at hJ
              cases val with
              | ctor t vs =>
                obtain ⟨rfl, hml⟩ := hmt
                simp only [selectAlt] at hJ
                refine ⟨i, by simp, s, ks, ic, cs, hn, .refl _, ?_⟩
                cases hf1 : alts.find? (fun a => a.1 == tag) with
                | none =>
                  rw [hf1] at hJ hsel
                  cases hd1 : dflt with
                  | none =>
                    rw [hd1] at hsel
                    simp at hsel
                  | some b0 =>
                    rw [hd1] at hJ hsel
                    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hJ
                    obtain ⟨rfl, rfl⟩ := hJ
                    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hsel
                    exact same_rel hrel hloc hdep hsel.1.symm
                      (fun p hp => hv p (hsel.2 p hp)) (jp_subset hjpsub hj)
                | some alt =>
                  obtain ⟨a0, ps, b⟩ := alt
                  rw [hf1] at hJ hsel
                  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hJ
                  obtain ⟨e1, hbind, rfl, rfl⟩ := hJ
                  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hsel
                  obtain ⟨⟨⟨hsb, hnd⟩, _⟩, hall⟩ := hsel
                  refine same_rel hrel hloc hdep hsb.symm ?_ ?_
                  · intro p hp
                    have hp' := hall p hp
                    by_cases hpp : p.1 ∈ ps
                    · simp only [hpp, ↓reduceIte, decide_eq_true_eq] at hp'
                      exact bindAll_zip_matches ps fields vs env _ hbind hnd hml p.1 p.2 hp'
                    · simp only [hpp, ↓reduceIte, decide_eq_true_eq] at hp'
                      obtain ⟨v0, hv0, hm0⟩ := hv p hp'
                      exact ⟨v0, (bindAll_not_mem ps vs env _ hbind hpp).trans hv0, hm0⟩
                  · rw [bindAll_jps env ps vs _ hbind]
                    exact jp_subset hjpsub hj
              | scalar _ => exact absurd hmt (by simp [VarRep.Matches])
              | nat _ => exact absurd hmt (by simp [VarRep.Matches])
              | erased => exact absurd hmt (by simp [VarRep.Matches])
      | reg _ => simp [hl] at h
      | boolReg _ => simp [hl] at h
      | constScalar _ => simp [hl] at h
      | constNat _ => simp [hl] at h
      | erased => simp [hl] at h
      | joinedStep _ _ => simp [hl] at h


theorem checkJp_sound {ctx : LowerCtx} {n : LowerNode} {j : MonoVar} {ps : List MonoVar}
    {jb body : MonoCode} (hc : n.srcCode = .jp j ps jb body)
    (h : checkJp ctx n j ps jb body = true) : NodeSimulation ctx n := by
  refine sim_intro (fun v hv => nomatch hc.symm.trans hv) ?_
  intro ks x env k mc ic cs hrel code' env' k' mc' hstep
  rw [hc] at hstep
  cases hstep with
  | jpDef =>
    unfold checkJp at h
    cases hsu : n.succs with
    | nil => simp [hsu] at h
    | cons i rest =>
      cases rest with
      | cons _ _ => simp [hsu] at h
      | nil =>
        cases hn : ctx.cert.nodes[i]? with
        | none => simp [hsu, hn] at h
        | some s =>
          simp only [hsu, hn, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
          obtain ⟨⟨⟨⟨⟨hbody, hloc⟩, hdep⟩, hvars⟩, _⟩, hjps⟩ := h
          obtain ⟨_, env0, k0, mc0, hms, _, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩, hm, hh, hsp, hro,
            hv, hj⟩ := (id hrel)
          cases hms
          refine ⟨i, by simp, s, ks, ic, cs, hn, .refl _, ?_⟩
          refine same_rel hrel hloc hdep hbody.symm
            (fun p hp => hv p (hvars p hp)) ?_
          cases hj with
          | mk h1 h2 =>
            refine .mk ?_ ?_
            · intro q hq
              by_cases hqj : q.1 = j
              · have he := hjps q hq
                simp only [hqj, ↓reduceIte] at he
                unfold jpEntryOK at he
                cases hq2 : ctx.cert.nodes[q.2]? with
                | none => simp [hq2] at he
                | some e =>
                  simp only [hq2, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                    Bool.or_eq_true] at he
                  obtain ⟨⟨⟨⟨⟨⟨hes, _⟩, _⟩, hfst⟩, hall⟩, _⟩, _⟩ := he
                  refine ⟨⟨ps, jb, env.vars, env.jps⟩, e, ?_, rfl, hes, hfst, ?_⟩
                  · rw [hqj]
                    exact findJpIn_head j _ _
                  · intro p hp hpn
                    rcases hall p hp with hpp | hpp
                    · exact absurd hpp (by simpa using hpn)
                    · exact hv p hpp
              · have hqn : q ∈ n.jpMap := by
                  have he := hjps q hq
                  simpa [hqj] using he
                obtain ⟨jp, n', hfi, hn', hb', hpar, hcap⟩ := h1 q hqn
                exact ⟨jp, n', (findJpIn_tail j q.1 _ _ hqj).trans hfi, hn', hb', hpar, hcap⟩
            · intro q hq jp n' hfi hn'
              by_cases hqj : q.1 = j
              · have he := hjps q hq
                simp only [hqj, ↓reduceIte] at he
                unfold jpEntryOK at he
                cases hq2 : ctx.cert.nodes[q.2]? with
                | none => simp [hq2] at he
                | some e =>
                  simp only [hq2, Bool.and_eq_true, decide_eq_true_eq] at he
                  obtain ⟨⟨⟨⟨⟨⟨_, hsub⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := he
                  have hfi' : findJpIn ((j, (⟨ps, jb, env.vars, env.jps⟩ : MonoJp)) :: env.jps)
                      q.1 = some jp := hfi
                  rw [hqj, findJpIn_head] at hfi'
                  have hjp : (⟨ps, jb, env.vars, env.jps⟩ : MonoJp) = jp := Option.some.inj hfi'
                  have hne : e = n' := Option.some.inj (hq2.symm.trans hn')
                  subst hjp
                  subst hne
                  exact jp_subset hsub (.mk h1 h2)
              · have hqn : q ∈ n.jpMap := by
                  have he := hjps q hq
                  simpa [hqj] using he
                exact h2 q hqn jp n' ((findJpIn_tail j q.1 _ _ hqj).symm.trans hfi) hn'


theorem checkJmp_sound {ctx : LowerCtx} {n : LowerNode} [JumpGuard ctx n] {j : MonoVar} {args : List MonoAtom}
    (hc : n.srcCode = .jmp j args) (h : checkJmp ctx n j args = true) :
    NodeSimulation ctx n := by
  refine sim_intro (fun v hv => nomatch hc.symm.trans hv) ?_
  intro ks x env k mc ic cs hrel code' env' k' mc' hstep
  rw [hc] at hstep
  cases hstep with
  | jmp hJ =>
    have hJ0 := hJ
    unfold checkJmp at h
    cases hT : termAt ctx n with
    | none => simp [hT] at h
    | some t =>
      cases t with
      | jmp tgt irArgs =>
        cases hq : n.jpMap.find? (fun q => q.1 == j) with
        | none => simp [hT, hq] at h
        | some q =>
          cases hs : ctx.cert.nodes[q.2]? with
          | none => simp [hT, hq, hs] at h
          | some s =>
            cases hbt : blockAt ctx n tgt with
            | none => simp [hT, hq, hs, hbt] at h
            | some tb =>
              cases hfields : joinFields ((s.varMap.take args.length).map Prod.snd)
                  tb.params.toList irArgs.toList with
              | none => simp only [hT, hq, hs, hbt, hfields, Bool.and_false, Bool.false_eq_true] at h
              | some fields =>
                simp only [hT, hq, hs, hbt, hfields, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                  List.contains_iff_mem] at h
                obtain ⟨hsucc, ⟨⟨⟨hEdge, hflds⟩, hsnd⟩, hnd⟩, hdrop⟩ := h
                have hqm : q ∈ n.jpMap := List.mem_of_find?_eq_some hq
                have hqj : q.1 = j := by simpa using List.find?_some hq
                obtain ⟨_, env0, k0, mc0, hms, _, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩, hm, hh, hsp,
                  hro, hv, hj⟩ := (id hrel)
                cases hms
                have hj0 := hj
                obtain ⟨tb', hbt', hfind, _, hndp, hprot, hloc, hdep, hstep⟩ :=
                  edge_run hT rfl hEdge hf hb hblk hstmts
                have htb : tb' = tb := Option.some.inj (hbt'.symm.trans hbt)
                subst htb
                refine ⟨q.2, hsucc, s, ks, _, cs, hs, StackSegs.of_segs (IRSegs.single hstep) cs, ?_⟩
                unfold jmpTarget at hJ
                cases hfj : env.findJp j with
                | none => simp [hfj] at hJ
                | some jp =>
                  cases hev : evalAtoms env args with
                  | none => simp [hfj, hev] at hJ
                  | some xs =>
                    simp only [hfj, hev, Option.map_eq_some_iff, Prod.mk.injEq] at hJ
                    obtain ⟨e1, hbind, rfl, rfl⟩ := hJ
                    cases hj0 with
                    | mk h1 h2 =>
                      obtain ⟨jp0, s0, hfi, hn0, hb0, hpar, hcap⟩ := h1 q hqm
                      have hfi' : findJpIn env.jps j = some jp0 := hqj ▸ hfi
                      have hjp : jp0 = jp := Option.some.inj (hfi'.symm.trans hfj)
                      have hs0 : s0 = s := Option.some.inj (hn0.symm.trans hs)
                      subst hjp
                      subst hs0
                      obtain ⟨vs, hevs, hml⟩ := fields_sound' hv hflds
                      have hvs : vs = xs := Option.some.inj (hevs.symm.trans hev)
                      subst hvs
                      have hlen : jp0.params.length = args.length :=
                        (bindAll_length _ _ _ _ hbind).trans
                          ((matchesList_length _ _ hml).symm.trans
                            (checkFields_length _ _ _ hflds).symm)
                      rw [hlen] at hpar
                      have hndps : listNoDup jp0.params = true := hpar ▸ hnd
                      have htake : s0.varMap.take args.length =
                          jp0.params.zip ((s0.varMap.take args.length).map Prod.snd) := by
                        rw [← hpar]
                        exact (zip_fst_snd _).symm
                      have hpost := joinFields_matches _ _ _ _ _ hfields
                        (bpv_zip ic.st.vregs tb'.params.toList irArgs.toList ic.st hndp) hml
                      refine jump_rel hrel hfind hloc hdep hb0.symm ?_ ?_
                        (.single_checked JumpGuard.departure ⟨hf, hb, blk, hblk, hstmts⟩ hstep)
                      · intro p hp
                        have hsplit : p ∈ s0.varMap.take args.length ∨ p ∈ s0.varMap.drop args.length := by
                          rw [← List.mem_append, List.take_append_drop]
                          exact hp
                        rcases hsplit with ht | hdr
                        · rw [htake] at ht
                          exact bindAll_zip_matches jp0.params _ vs _ e1 hbind hndps hpost p.1 p.2 ht
                        · have hdp := hdrop p hdr
                          have hpn : p.1 ∉ jp0.params := hpar ▸ hdp.1
                          obtain ⟨val, hjv, hmt⟩ := hcap p (List.mem_of_mem_drop hdr) hpn
                          exact ⟨val, (bindAll_not_mem jp0.params vs _ e1 hbind hpn).trans hjv,
                            matches_bbp tb'.params irArgs ic.st hdp.2 hmt⟩
                      · have hjr := JpEnvRel.jmp hj hqm (by simpa only [hqj] using hJ0) hs
                        exact jp_bbp tb'.params irArgs hprot hjr
      | _ => simp [hT] at h

theorem joinedArm_sound {ctx : LowerCtx} {n : LowerNode} [JumpGuard ctx n] {payload : VReg}
    {ps : List MonoVar} {body : MonoCode} {tgt : BlockId}
    {ks : List CallFrameRel} {x : Input} {env env' : MonoEnv} {k : MonoKont}
    {mc : MonoMach} {ic : IRCursor} {cs : List IRCursor} {t : Term}
    (hA : joinedArm ctx n payload ps body tgt = true)
    (hrel : StateRel ctx n ks x (.running n.srcCode env k mc) ic cs)
    (hbind : bindAll env ps [.scalar (ic.st.vregs payload), .erased] = some env')
    (hT : termAt ctx n = some t) (hE : evalIRTerm t ic.st = .jump tgt #[]) :
    ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
      StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
      StateRel ctx n' ks' x (.running body env' k mc) ic' cs' := by
  simp only [joinedArm, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hA
  obtain ⟨⟨hnd, _⟩, i, hi, ha⟩ := hA
  split at ha
  next s tb hn htb =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ha
    obtain ⟨⟨⟨⟨hbody, hparams⟩, hedge⟩, hjpsub⟩, hvars⟩ := ha
    have hrel0 := hrel
    obtain ⟨_, _, _, _, hms, _, _, _, hf, hb, ⟨blk, hblk, hstmts⟩, _, _, _, _, hv, hj⟩ := hrel0
    cases hms
    obtain ⟨tb', htb', hfind, _, _, hprot, hloc, hflow, hstep⟩ :=
      edge_run hT hE hedge hf hb hblk hstmts
    cases Option.some.inj (htb.symm.trans htb')
    have hst : (jumpCursor ic tb tgt #[]).st = ic.st := by
      simp [jumpCursor, hparams, bindBlockParams_empty]
    refine ⟨i, hi, s, ks, _, cs, hn, StackSegs.of_segs (IRSegs.single hstep) cs, ?_⟩
    refine jump_rel hrel hfind hloc hflow hbody.symm ?_ ?_
      (.single_checked JumpGuard.departure ⟨hf, hb, blk, hblk, hstmts⟩ hstep)
    · intro p hp
      rw [hst]
      by_cases hmem : p.1 ∈ ps
      · have hzip := hvars p hp
        simp only [hmem, ↓reduceIte, decide_eq_true_eq] at hzip
        exact bindAll_zip_matches ps [.reg payload, .erased] _ env env' hbind hnd
          (by simp [VarRep.MatchesList, VarRep.Matches]) p.1 p.2 hzip
      · have hmem' := hvars p hp
        simp only [hmem, ↓reduceIte, decide_eq_true_eq] at hmem'
        obtain ⟨v, he, hm⟩ := hv p hmem'
        exact ⟨v, (bindAll_not_mem ps _ env env' hbind hmem).trans he, hm⟩
    · rw [hst, bindAll_jps env ps _ env' hbind]
      exact jp_subset hjpsub hj
  next => contradiction

theorem checkJoinedStepCases_sound {ctx : LowerCtx} {n : LowerNode} [JumpGuard ctx n]
    (h : checkJoinedStepCases ctx n = true) : NodeSimulation ctx n := by
  unfold checkJoinedStepCases at h
  split at h
  next d ps okBody qs errBody hc =>
    split at h
    next tag payload r imm ok ys err ns hl ht =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl, rfl, rfl, rfl⟩, hok⟩, herr⟩ := h
      refine sim_intro (fun v hv => nomatch hc.symm.trans hv) ?_
      intro ks x env k mc ic cs hr code' env' k' mc' hs
      have hr0 := hr
      obtain ⟨_, _, _, _, hms, _, _, _, _, _, _, _, _, _, _, hv, _⟩ := hr0
      cases hms
      obtain ⟨v, he, hm⟩ := hv _ (lookup_mem hl)
      change v = .ctor (if ic.st.vregs tag = 0 then 0 else 1)
        [.scalar (ic.st.vregs payload), .erased] at hm
      subst v
      rw [hc] at hs
      cases hs with
      | casesTake htake =>
        have hzext : signExt32 0 = 0 := rfl
        by_cases hz : ic.st.vregs tag = 0
        · simp [casesTarget, he, hz, selectAlt] at htake
          obtain ⟨e, hb, rfl, rfl⟩ := htake
          exact joinedArm_sound hok hr hb ht (by simp [evalIRTerm, CmpOp.evalU64, hzext, hz])
        · simp [casesTarget, he, hz, selectAlt] at htake
          obtain ⟨e, hb, rfl, rfl⟩ := htake
          exact joinedArm_sound herr hr hb ht (by simp [evalIRTerm, CmpOp.evalU64, hzext, hz])
    next => contradiction
  next => contradiction

theorem checkFoldedJoinedStepCases_sound {ctx : LowerCtx} {n : LowerNode} [JumpGuard ctx n]
    (h : checkFoldedJoinedStepCases ctx n = true) : NodeSimulation ctx n := by
  unfold checkFoldedJoinedStepCases at h
  split at h
  next d alts dflt hc =>
    split at h
    next tag payload b tgt args hl hb ht =>
      obtain ⟨hshape, hArm⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨rfl, _⟩ := of_decide_eq_true hshape
      split at hArm
      next armTag ps body hfind =>
        refine sim_intro (fun v hv => nomatch hc.symm.trans hv) ?_
        intro ks x env k mc ic cs hr code' env' k' mc' hs
        have hr0 := hr
        obtain ⟨_, _, _, _, hms, _, _, _, _, _, _, _, _, _, _, hv, _⟩ := hr0
        cases hms
        obtain ⟨v, he, hm⟩ := hv _ (lookup_mem hl)
        have hm := ctor_payload_match hm
        subst v
        rw [hc] at hs
        cases hs with
        | casesTake htake =>
          simp [casesTarget, he, selectAlt, hfind] at htake
          obtain ⟨e, hbind, rfl, rfl⟩ := htake
          exact joinedArm_sound hArm hr hbind ht rfl
      next => contradiction
    next => contradiction
  next => contradiction

theorem joinedArmWith_sound {boolMode : Bool} {ctx : LowerCtx} {n : LowerNode} [JumpGuard ctx n] {payload : VReg}
    {ps : List MonoVar} {body : MonoCode} {tgt : BlockId}
    {ks : List CallFrameRel} {x : Input} {env env' : MonoEnv} {k : MonoKont}
    {mc : MonoMach} {ic : IRCursor} {cs : List IRCursor} {t : Term} {v : MonoVal}
    (hA : joinedArmWith boolMode ctx n payload ps body tgt = true)
    (hrel : StateRel ctx n ks x (.running n.srcCode env k mc) ic cs)
    (hval : (okResultRep boolMode payload).Matches ic.st v)
    (hbind : bindAll env ps [v, .erased] = some env')
    (hT : termAt ctx n = some t) (hE : evalIRTerm t ic.st = .jump tgt #[]) :
    ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
      StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
      StateRel ctx n' ks' x (.running body env' k mc) ic' cs' := by
  simp only [joinedArmWith, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hA
  obtain ⟨⟨hnd, _⟩, i, hi, ha⟩ := hA
  split at ha
  next s tb hn htb =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ha
    obtain ⟨⟨⟨⟨hbody, hparams⟩, hedge⟩, hjpsub⟩, hvars⟩ := ha
    have hrel0 := hrel
    obtain ⟨_, _, _, _, hms, _, _, _, hf, hb, ⟨blk, hblk, hstmts⟩, _, _, _, _, hv, hj⟩ := hrel0
    cases hms
    obtain ⟨tb', htb', hfind, _, _, hprot, hloc, hflow, hstep⟩ :=
      edge_run hT hE hedge hf hb hblk hstmts
    cases Option.some.inj (htb.symm.trans htb')
    have hst : (jumpCursor ic tb tgt #[]).st = ic.st := by
      simp [jumpCursor, hparams, bindBlockParams_empty]
    refine ⟨i, hi, s, ks, _, cs, hn, StackSegs.of_segs (IRSegs.single hstep) cs, ?_⟩
    refine jump_rel hrel hfind hloc hflow hbody.symm ?_ ?_
      (.single_checked JumpGuard.departure ⟨hf, hb, blk, hblk, hstmts⟩ hstep)
    · intro p hp
      rw [hst]
      by_cases hmem : p.1 ∈ ps
      · have hzip := hvars p hp
        simp only [hmem, ↓reduceIte, decide_eq_true_eq] at hzip
        exact bindAll_zip_matches ps [okResultRep boolMode payload, .erased] _ env env' hbind hnd
          (by simp [VarRep.MatchesList, VarRep.Matches, hval]) p.1 p.2 hzip
      · have hmem' := hvars p hp
        simp only [hmem, ↓reduceIte, decide_eq_true_eq] at hmem'
        obtain ⟨v, he, hm⟩ := hv p hmem'
        exact ⟨v, (bindAll_not_mem ps _ env env' hbind hmem).trans he, hm⟩
    · rw [hst, bindAll_jps env ps _ env' hbind]
      exact jp_subset hjpsub hj
  next => contradiction

theorem checkFoldedBoolJoinedStepCases_sound {ctx : LowerCtx} {n : LowerNode} [JumpGuard ctx n]
    (h : checkFoldedBoolJoinedStepCases ctx n = true) : NodeSimulation ctx n := by
  unfold checkFoldedBoolJoinedStepCases at h
  split at h
  next d alts dflt hc =>
    split at h
    next tag payload b tgt args hl hb ht =>
      obtain ⟨hshape, hArm⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨rfl, _⟩ := of_decide_eq_true hshape
      split at hArm
      next armTag ps body hfind =>
        refine sim_intro (fun v hv => nomatch hc.symm.trans hv) ?_
        intro ks x env k mc ic cs hr code' env' k' mc' hs
        have hr0 := hr
        obtain ⟨_, _, _, _, hms, _, _, _, _, _, _, _, _, _, _, hv, _⟩ := hr0
        cases hms
        obtain ⟨v, he, hm⟩ := hv _ (lookup_mem hl)
        obtain ⟨a, rfl, hval⟩ := ctor_pair_match hm
        rw [hc] at hs
        cases hs with
        | casesTake htake =>
          simp [casesTarget, he, selectAlt, hfind] at htake
          obtain ⟨e, hbind, rfl, rfl⟩ := htake
          exact joinedArmWith_sound hArm hr hval hbind ht rfl
      next => contradiction
    next => contradiction
  next => contradiction

def checkControl (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .control &&
  match n.srcCode with
  | .cases d alts dflt =>
    checkFoldedBoolJoinedStepCases ctx n || (checkFoldedJoinedStepCases ctx n || checkJoinedStepCases ctx n) ||
      (checkFold ctx n d alts dflt || checkBranch ctx n d alts dflt || checkSwitchChain ctx n d alts dflt)
  | .jp j ps jb body => checkJp ctx n j ps jb body
  | .jmp j args => checkJmp ctx n j args
  | _ => false

theorem checkControl_sound (ctx : LowerCtx) (n : LowerNode) [JumpGuard ctx n]
    (h : checkControl ctx n = true) : NodeSimulation ctx n := by
  unfold checkControl at h
  obtain ⟨_, h⟩ := Bool.and_eq_true_iff.mp h
  cases hc : n.srcCode with
  | cases d alts dflt =>
    simp only [hc, Bool.or_eq_true] at h
    rcases h with (h | (h | h)) | (h | h) | h
    · exact checkFoldedBoolJoinedStepCases_sound h
    · exact checkFoldedJoinedStepCases_sound h
    · exact checkJoinedStepCases_sound h
    · exact checkFold_sound hc h
    · exact checkBranch_sound hc h
    · exact checkSwitchChain_sound hc h
  | jp j ps jb body =>
    simp only [hc] at h
    exact checkJp_sound hc h
  | jmp j args =>
    simp only [hc] at h
    exact checkJmp_sound hc h
  | letBind _ _ _ => simp [hc] at h
  | ret _ => simp [hc] at h
  | unreach => simp [hc] at h

end Control

namespace Fold
open LeanSVM.Compiler.LowerFold
private theorem matchesList_nil {st : IRState} {vs : List MonoVal}
    (h : VarRep.MatchesList st [] vs) : vs = [] := by
  cases vs with
  | nil => rfl
  | cons _ _ => simp [VarRep.MatchesList] at h

private theorem resolve_target {rep : VarRep} {st : IRState} {val : MonoVal}
    {alts : List (Nat × List MonoVar × MonoCode)} {dflt : Option MonoCode}
    {body : MonoCode} {env : MonoEnv} {scrut : MonoVar}
    (hm : rep.Matches st val) (hv : env.vars scrut = some val)
    (hr : resolveBody rep alts dflt = some body) :
    casesTarget env scrut alts dflt = some (env, body) := by
  cases rep with
  | joinedStep _ _ => simp [resolveBody, repTag?] at hr
  | reg _ => simp [resolveBody, repTag?] at hr
  | boolReg _ => simp [resolveBody, repTag?] at hr
  | erased => simp [resolveBody, repTag?] at hr
  | constScalar v =>
    cases val with
    | scalar a =>
      simp only [VarRep.Matches] at hm
      subst hm
      unfold resolveBody at hr
      simp only [repTag?] at hr
      cases hfind : alts.find? (fun x => x.1 == v.toNat) with
      | none =>
        simp only [hfind] at hr
        unfold casesTarget
        rw [hv]
        simp [selectAlt, hfind, hr]
      | some triple =>
        obtain ⟨_, ps, b⟩ := triple
        simp only [hfind, payloadFree, Bool.and_true] at hr
        cases hps : decide (ps = [])
        · simp [hps] at hr
        · simp only [hps, ite_true, Option.some.injEq] at hr
          subst hr
          have hnil : ps = [] := of_decide_eq_true hps
          subst ps
          unfold casesTarget
          rw [hv]
          simp [selectAlt, hfind, bindAll]
    | nat _ => exact absurd hm (by simp [VarRep.Matches])
    | ctor _ _ => exact absurd hm (by simp [VarRep.Matches])
    | erased => exact absurd hm (by simp [VarRep.Matches])
  | constNat n =>
    cases val with
    | nat a =>
      simp only [VarRep.Matches] at hm
      subst hm
      unfold resolveBody at hr
      simp only [repTag?] at hr
      cases hfind : alts.find? (fun x => x.1 == n) with
      | none =>
        simp only [hfind] at hr
        unfold casesTarget
        rw [hv]
        simp [selectAlt, hfind, hr]
      | some triple =>
        obtain ⟨_, ps, b⟩ := triple
        simp only [hfind, payloadFree, Bool.and_true] at hr
        cases hps : decide (ps = [])
        · simp [hps] at hr
        · simp only [hps, ite_true, Option.some.injEq] at hr
          subst hr
          have hnil : ps = [] := of_decide_eq_true hps
          subst ps
          unfold casesTarget
          rw [hv]
          simp [selectAlt, hfind, bindAll]
    | scalar _ => exact absurd hm (by simp [VarRep.Matches])
    | ctor _ _ => exact absurd hm (by simp [VarRep.Matches])
    | erased => exact absurd hm (by simp [VarRep.Matches])
  | ctorTag t fs =>
    cases val with
    | ctor t' vs =>
      simp only [VarRep.Matches] at hm
      obtain ⟨rfl, hfs⟩ := hm
      unfold resolveBody at hr
      simp only [repTag?] at hr
      cases hfind : alts.find? (fun x => x.1 == t) with
      | none =>
        simp only [hfind] at hr
        unfold casesTarget
        rw [hv]
        simp [selectAlt, hfind, hr]
      | some triple =>
        obtain ⟨_, ps, b⟩ := triple
        simp only [hfind, payloadFree] at hr
        cases hcond : decide (ps = []) && decide (fs = [])
        · simp [hcond] at hr
        · simp only [hcond, ite_true, Option.some.injEq] at hr
          subst hr
          obtain ⟨hps, hfree⟩ := Bool.and_eq_true_iff.mp hcond
          have hps' : ps = [] := of_decide_eq_true hps
          have hfs' : fs = [] := of_decide_eq_true hfree
          subst ps
          subst fs
          have hvs : vs = [] := matchesList_nil hfs
          subst vs
          unfold casesTarget
          rw [hv]
          simp [selectAlt, hfind, bindAll]
    | scalar _ => exact absurd hm (by simp [VarRep.Matches])
    | nat _ => exact absurd hm (by simp [VarRep.Matches])
    | erased => exact absurd hm (by simp [VarRep.Matches])

private theorem drop_stmts {b : Block} {idx : Nat} (h : idx = b.stmts.size) :
    b.stmts.toList.drop idx = [] := by
  rw [h, ← Array.length_toList]
  exact List.drop_length

private theorem jmp_run {ctx : LowerCtx} {n s : LowerNode} {ic : IRCursor}
    {f : Func} {b : Block}
    (hf : n.irLoc.func? ctx.target = some ic.func)
    (hblk : findBlock? ic.func.blocks.toList ic.bid = some b)
    (hst : ic.stmts = b.stmts.toList.drop n.irLoc.stmtIdx)
    (hloc : locBlock? ctx n = some (f, b))
    (hjmp : checkJmp f b n s = true) :
    ∃ tgt tb, b.term = .jmp tgt #[] ∧ tb.params = #[] ∧
      findBlock? ic.func.blocks.toList tgt = some tb ∧
      s.irLoc = { n.irLoc with blockId := tgt, stmtIdx := 0 } ∧
      IRStep ctx.target ic
        { ic with bid := tgt, stmts := tb.stmts.toList, st := ic.st } := by
  unfold locBlock? at hloc
  cases hf' : n.irLoc.func? ctx.target with
  | none => simp [hf'] at hloc
  | some f0 =>
    cases hb' : findBlock? f0.blocks.toList n.irLoc.blockId with
    | none => simp [hf', hb'] at hloc
    | some b0 =>
      simp only [hf', hb', Option.some.injEq] at hloc
      have hf0 : f0 = f := (Prod.mk.inj hloc).1
      have hfeq : f = ic.func := by
        have hfunc : n.irLoc.func? ctx.target = some f := by
          simpa [hf0] using hf'
        exact Option.some.inj (hfunc.symm.trans hf)
      unfold checkJmp at hjmp
      obtain ⟨hidx, hrest⟩ := Bool.and_eq_true_iff.mp hjmp
      have hidx' : n.irLoc.stmtIdx = b.stmts.size := of_decide_eq_true hidx
      have hempty : ic.stmts = [] := by
        rw [hst]
        exact drop_stmts hidx'
      cases hterm : b.term with
      | jmp tgt args =>
        simp only [hterm] at hrest
        cases htb0 : findBlock? f.blocks.toList tgt with
        | none => simp [htb0] at hrest
        | some tb =>
          simp only [htb0, Bool.and_eq_true, decide_eq_true_eq] at hrest
          obtain ⟨⟨hargs, hparams⟩, hsil⟩ := hrest
          subst hargs
          have htb : findBlock? ic.func.blocks.toList tgt = some tb := by
            rw [← hfeq]
            exact htb0
          refine ⟨tgt, tb, rfl, hparams, htb, hsil, ?_⟩
          have hsz : ((#[] : Array VReg).size == tb.params.size) = true := by
            rw [hparams]
            rfl
          have heval : evalIRTerm b.term ic.st = .jump tgt #[] := by
            rw [hterm]
            rfl
          have hstep :=
            IRStep.jump (p := ctx.target) (c := ic) (blk := b) (tb := tb) (tgt := tgt)
              (args := #[]) hempty hblk heval htb hsz
          have hbind : bindBlockParams tb.params #[] ic.st = ic.st := by
            rw [hparams]
            exact bindBlockParams_empty ic.st
          simpa [hbind] using hstep
      | br _ _ _ _ _ => simp [hterm] at hrest
      | brCmp _ _ _ _ _ _ _ => simp [hterm] at hrest
      | brCmpImm _ _ _ _ _ _ _ => simp [hterm] at hrest
      | ret _ => simp [hterm] at hrest
      | unreach => simp [hterm] at hrest

/-- An accepted zero-fold node steps the source `cases` and the IR `jmp` together. -/
def checkZeroFold (ctx : LowerCtx) (n : LowerNode) : Bool :=
  pendingNotAt ctx n.kont.site n.irLoc && LowerFold.checkZeroFold ctx n

theorem checkZeroFold_sound : RuleSound checkZeroFold := by
  intro ctx n h
  obtain ⟨hguard, h⟩ := Bool.and_eq_true_iff.mp h
  unfold LowerFold.checkZeroFold at h
  cases hrule : n.rule == .zeroFold
  · simp [hrule] at h
  · simp only [hrule, Bool.true_and] at h
    cases hcode : n.srcCode with
    | cases scrut alts dflt =>
      cases hsucc : n.succs with
      | nil => simp [hcode, hsucc] at h
      | cons j rest =>
        cases rest with
        | cons _ _ => simp [hcode, hsucc] at h
        | nil =>
          simp only [hcode, hsucc] at h
          cases hn : ctx.cert.nodes[j]? with
          | none => simp [hn] at h
          | some s =>
            simp only [hn] at h
            cases hlook : n.varMap.lookup? scrut with
            | none =>
              cases hblock : locBlock? ctx n
              · simp [hlook, hblock] at h
              · simp [hlook, hblock] at h
            | some rep =>
              cases hblock : locBlock? ctx n with
              | none => simp [hlook, hblock] at h
              | some pair =>
                obtain ⟨f, b⟩ := pair
                simp only [hlook, hblock] at h
                cases hz : repIsZero? rep with
                | none =>
                  cases hbody : resolveBody rep alts dflt
                  · simp [hz, hbody] at h
                  · simp [hz, hbody] at h
                | some z =>
                  cases hbody : resolveBody rep alts dflt with
                  | none => simp [hz, hbody] at h
                  | some body =>
                    simp only [hz, hbody, Bool.and_eq_true] at h
                    obtain ⟨⟨_, hsuccOk⟩, hjmp⟩ := h
                    intro ks x ms ic cs hrel _
                    obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hbid, ⟨blk, hblk, hstmts⟩,
                      hm, hh, hsp, hro, hv, hj⟩ := hrel
                    subst hms
                    rw [hc, hcode]
                    refine ⟨?_, ?_⟩
                    · intro y hstep
                      cases hstep
                    · intro code' env' k' mc' hstep
                      cases hstep with
                      | casesTake ht =>
                        have hmem := lookup_mem hlook
                        obtain ⟨val, hval, hmatch⟩ := hv _ hmem
                        have hgood := resolve_target hmatch hval hbody
                        have hpair := Option.some.inj (hgood.symm.trans ht)
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
                        unfold succOk at hsuccOk
                        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hsuccOk
                        obtain ⟨⟨⟨hsrc, hdepth⟩, hjps⟩, hvars⟩ := hsuccOk
                        have hbb : blk = b := by
                          unfold locBlock? at hblock
                          rw [hf] at hblock
                          have hfind :
                              findBlock? ic.func.blocks.toList n.irLoc.blockId = some blk := by
                            rw [← hbid]
                            exact hblk
                          simp [hfind] at hblock
                          exact hblock.2
                        subst hbb
                        obtain ⟨tgt, tb, _, _, htb, hsil, hseg⟩ :=
                          jmp_run hf hblk hstmts hblock hjmp
                        refine ⟨j, by simp [hsucc], s, ks,
                          { ic with bid := tgt, stmts := tb.stmts.toList, st := ic.st }, cs,
                          hn, StackSegs.of_segs (.single hseg) cs, ?_⟩
                        refine ⟨body, env, k, mc, rfl, hsrc.symm, (by
                          simpa only [abiK, abiScopedK, hsil, hdepth.1] using
                            ABIFramesScoped.transport hk
                              (.single_checked hguard ⟨hf, hbid, blk, hblk, hstmts⟩ hseg) (fun _ _ => rfl)),
                          hdepth.depth hd, ?_, ?_, ?_, hm, hh,
                          hsp, hro, ?_, ?_⟩
                        · rw [hsil]
                          simp [IRLoc.func?]
                          exact hf
                        · rw [hsil]
                        · refine ⟨tb, htb, ?_⟩
                          · rw [hsil]
                            simp
                        · intro p hp
                          exact hv p (hvars p hp)
                        · exact jp_subset hjps hj
    | letBind _ _ _ => simp [hcode] at h
    | jp _ _ _ _ => simp [hcode] at h
    | jmp _ _ => simp [hcode] at h
    | ret _ => simp [hcode] at h
    | unreach => simp [hcode] at h


end Fold

namespace Arithmetic
open LeanSVM.Compiler.LowerArithmetic
/-- All prelude, guard, and selected-arm departures of the arithmetic diamond. -/
def checkDiamondGuards (ctx : LowerCtx) (n : LowerNode) (p : Plan) : Bool :=
  (checkSliceGuard ctx n.kont.site n.irLoc p.pre.length &&
    pendingNotAt ctx n.kont.site { n.irLoc with stmtIdx := n.irLoc.stmtIdx + p.pre.length }) &&
    checkSliceGuard ctx n.kont.site ⟨n.irLoc.helperLabel?, p.bZ, 0⟩ (p.zStmts.length + 1) &&
    checkSliceGuard ctx n.kont.site ⟨n.irLoc.helperLabel?, p.bN, 0⟩ 2

private theorem pre_guarded (p : Plan) (ctx : LowerCtx) (site : Option (Nat × MonoVar))
    (ic : IRCursor) (hs : ic.stmts = p.pre)
    (hreg : p.regsOk = true) {a b : UInt64} (ha : ic.st.vregs p.rNum = a)
    (hb : ic.st.vregs p.rDen = b) (loc : IRLoc)
    (hloc : loc.AtCursor ctx.target ic) (hg : checkSliceGuard ctx site loc p.pre.length = true) :
    ∃ c1 : IRCursor, ScopedSegs ctx site ic c1 ∧ c1.stmts = [] ∧ c1.func = ic.func ∧ c1.bid = ic.bid ∧
      c1.env = ic.env ∧ Writes p.written ic.st c1.st ∧ c1.st.vregs p.eN = a &&& p.mask ∧
      c1.st.vregs p.eD = b &&& p.mask := by
  by_cases hn : p.narrow = true
  · have hpre : p.pre = [.constImm p.rM p.mask, .binOp .and64 p.eN p.rNum p.rM,
        .binOp .and64 p.eD p.rDen p.rM] := by simp [Plan.pre, hn]
    simp only [Plan.regsOk, hn, ite_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hreg
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hreg
    rw [hpre] at hs
    let s1 := ic.st.setVReg p.rM p.mask
    let s2 := s1.setVReg p.eN (a &&& p.mask)
    let s3 := s2.setVReg p.eD (b &&& p.mask)
    refine ⟨{ ic with stmts := [], st := s3 }, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · have he1 : evalIRStmt (.constImm p.rM p.mask) ic.st = some s1 := rfl
      have he2 : evalIRStmt (.binOp .and64 p.eN p.rNum p.rM) s1 = some s2 := by
        simp [eval_and64, s1, s2, Ne.symm h1, ha]
      have he3 : evalIRStmt (.binOp .and64 p.eD p.rDen p.rM) s2 = some s3 := by
        simp [eval_and64, s1, s2, s3, Ne.symm h2, Ne.symm h6, h3, hb]
      have he : evalIRStmts p.pre ic.st = some s3 := by
        simp [hpre, evalIRStmts, he1, he2, he3]
      exact ⟨LowerScalar.segs_of_eval ctx.target p.pre ic [] s3 (by simpa [hpre] using hs)
        (by
          rw [hpre]
          intro stmt hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl
          all_goals rfl) he,
        guarded_eval p.pre ic [] s3 loc (by simpa [hpre] using hs)
          (by
          rw [hpre]
          intro stmt hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl
          all_goals rfl) he hloc hg⟩
    · exact (((Writes.refl _ _).trans (Writes.set (by simp [Plan.written, hn]) _)).trans
        (Writes.set (by simp [Plan.written, hn]) _)).trans (Writes.set (by simp [Plan.written, hn]) _)
    · simp [s3, s2, s1, h5]
    · simp [s3]
  · have hpre : p.pre = [] := by simp [Plan.pre, hn]
    have hm : p.mask = 0xFFFFFFFFFFFFFFFF := by simpa [Plan.narrow] using hn
    have hn' : p.narrow = false := by simpa using hn
    simp only [Plan.regsOk, hn', Bool.false_eq_true, ite_false, Bool.and_eq_true,
      beq_iff_eq] at hreg
    refine ⟨ic, .refl _, hs.trans hpre, rfl, rfl, rfl, Writes.refl _ _, ?_, ?_⟩
    · rw [hreg.1, hm, and_max, ha]
    · rw [hreg.2, hm, and_max, hb]

private theorem diamond_guarded (p : Plan) (ctx : LowerCtx) (n : LowerNode) (ic : IRCursor) (b0 zb nb jb : Block)
    (hb0 : findBlock? ic.func.blocks.toList ic.bid = some b0) (hs : ic.stmts = p.pre)
    (hterm : b0.term = p.guard)
    (hz : findBlock? ic.func.blocks.toList p.bZ = some zb) (hzp : zb.params = #[])
    (hzs : zb.stmts.toList = p.zStmts) (hzt : zb.term = .jmp p.bJ #[p.zOut])
    (hn : findBlock? ic.func.blocks.toList p.bN = some nb) (hnp : nb.params = #[])
    (hns : nb.stmts.toList = [.binOp p.nzOp p.rRes p.eN p.eD])
    (hnt : nb.term = .jmp p.bJ #[p.rRes])
    (hj : findBlock? ic.func.blocks.toList p.bJ = some jb) (hjp : jb.params = #[p.rOut])
    (hreg : p.regsOk = true) {a b : UInt64} (ha : ic.st.vregs p.rNum = a)
    (hb : ic.st.vregs p.rDen = b) (hloc : n.irLoc.AtCursor ctx.target ic)
    (hg : checkDiamondGuards ctx n p = true) :
    ∃ ic' : IRCursor, ScopedSegs ctx n.kont.site ic ic' ∧ ic'.func = ic.func ∧ ic'.bid = p.bJ ∧
      ic'.stmts = jb.stmts.toList ∧ ic'.env = ic.env ∧ Writes p.written ic.st ic'.st ∧
      ic'.st.vregs p.rOut = opFn p.mask p.isDiv a b := by
  simp only [checkDiamondGuards, Bool.and_eq_true] at hg
  obtain ⟨⟨⟨hpreGuard, htermGuard⟩, hzGuard⟩, hnGuard⟩ := hg
  obtain ⟨c1, hseg, hc1s, hc1f, hc1b, hc1e, hw1, hN, hD⟩ :=
    pre_guarded p ctx n.kont.site ic hs hreg ha hb n.irLoc hloc hpreGuard
  have hb1 : findBlock? c1.func.blocks.toList c1.bid = some b0 := by simpa [hc1f, hc1b] using hb0
  have hc1loc := advance_loc hloc hc1f hc1b
    (show c1.stmts = ic.stmts.drop p.pre.length by simp [hc1s, hs])
  have hgZ0 := slice_guard hzGuard (i := 0) (by omega)
  have hn0 := slice_guard hnGuard (i := 0) (by decide)
  have hn1 := slice_guard hnGuard (i := 1) (by decide)
  have hOut : p.rOut ∈ p.written := by simp [Plan.written]
  by_cases hd : c1.st.vregs p.eD = 0
  · have hev : evalIRTerm b0.term c1.st = .jump p.bZ #[] := by
      simp [hterm, guard_eval, hd]
    have hst := jump_empty ctx.target c1 b0 zb p.bZ hc1s hb1 hev (by simpa [hc1f] using hz) hzp
    let c2 : IRCursor := { c1 with bid := p.bZ, stmts := zb.stmts.toList }
    have hbz : findBlock? c2.func.blocks.toList c2.bid = some zb := by
      show findBlock? c1.func.blocks.toList p.bZ = some zb
      rw [hc1f]
      exact hz
    have hc2loc : (IRLoc.mk n.irLoc.helperLabel? p.bZ 0).AtCursor ctx.target c2 :=
      ⟨by simpa only [IRLoc.func?, c2, hc1f] using hloc.1, rfl, zb, hbz, rfl⟩
    have hbj : findBlock? c2.func.blocks.toList p.bJ = some jb := by
      show findBlock? c1.func.blocks.toList p.bJ = some jb
      rw [hc1f]
      exact hj
    have hdz : b &&& p.mask = 0 := hD.symm.trans hd
    cases hdiv : p.isDiv
    · have hz0 : c2.stmts = [] := by
        show zb.stmts.toList = []
        rw [hzs]
        simp [Plan.zStmts, hdiv]
      obtain ⟨c3, hjs, hf3, hb3, hs3, he3, hw3, hv3⟩ :=
        jump_out ctx.target c2 zb jb p.bJ p.eN p.rOut hz0 hbz (by simp [hzt, Plan.zOut, hdiv]) hbj hjp
      refine ⟨c3, hseg.trans ((ScopedSegs.single_checked htermGuard hc1loc hst).trans
        (.single_checked (by simpa using hgZ0) hc2loc hjs)), ?_, hb3, hs3, ?_, ?_, ?_⟩
      · exact hf3.trans hc1f
      · rw [he3]
        exact hc1e
      · exact hw1.trans (hw3.mono (by simp [Plan.written]))
      · rw [hv3]
        show c1.st.vregs p.eN = _
        simp [hN, opFn, hdz]
    · have hz1 : c2.stmts = [.constImm p.rZ 0] := by
        show zb.stmts.toList = _
        rw [hzs]
        simp [Plan.zStmts, hdiv]
      let c3 : IRCursor := { c2 with stmts := [], st := c1.st.setVReg p.rZ 0 }
      have hb3 : findBlock? c3.func.blocks.toList c3.bid = some zb := hbz
      have hbj3 : findBlock? c3.func.blocks.toList p.bJ = some jb := hbj
      obtain ⟨c4, hjs, hf4, hb4, hs4, he4, hw4, hv4⟩ :=
        jump_out ctx.target c3 zb jb p.bJ p.rZ p.rOut rfl hb3 (by simp [hzt, Plan.zOut, hdiv]) hbj3 hjp
      have hz1guard := slice_guard hzGuard (i := 1) (by simp [Plan.zStmts, hdiv])
      have hc3loc := advance_loc hc2loc (d := c3) (count := 1) rfl rfl (by simp [c3, hz1])
      refine ⟨c4, hseg.trans ((ScopedSegs.single_checked htermGuard hc1loc hst).trans
        ((ScopedSegs.single_checked (by simpa using hgZ0) hc2loc
          (.plain (s := .constImm p.rZ 0) hz1 rfl rfl)).trans
            (.single_checked (by simpa using hz1guard) hc3loc hjs))), ?_, hb4, hs4, ?_, ?_, ?_⟩
      · exact hf4.trans hc1f
      · rw [he4]
        exact hc1e
      · exact hw1.trans ((Writes.set (by simp [Plan.written]) 0).trans
          (hw4.mono (by simp [Plan.written])))
      · rw [hv4]
        simp [c3, opFn, hdz]
  · have hev : evalIRTerm b0.term c1.st = .jump p.bN #[] := by
      simp [hterm, guard_eval, hd]
    have hst := jump_empty ctx.target c1 b0 nb p.bN hc1s hb1 hev (by simpa [hc1f] using hn) hnp
    let c2 : IRCursor := { c1 with bid := p.bN, stmts := nb.stmts.toList }
    have hbn : findBlock? c2.func.blocks.toList c2.bid = some nb := by
      show findBlock? c1.func.blocks.toList p.bN = some nb
      rw [hc1f]
      exact hn
    have hc2loc : (IRLoc.mk n.irLoc.helperLabel? p.bN 0).AtCursor ctx.target c2 :=
      ⟨by simpa only [IRLoc.func?, c2, hc1f] using hloc.1, rfl, nb, hbn, rfl⟩
    have hbj : findBlock? c2.func.blocks.toList p.bJ = some jb := by
      show findBlock? c1.func.blocks.toList p.bJ = some jb
      rw [hc1f]
      exact hj
    have hres : ∃ r : UInt64, r = opFn p.mask p.isDiv a b ∧
        evalIRStmt (.binOp p.nzOp p.rRes p.eN p.eD) c1.st = some (c1.st.setVReg p.rRes r) := by
      cases hdiv : p.isDiv
      · refine ⟨_, rfl, ?_⟩
        simp only [Plan.nzOp, hdiv, Bool.false_eq_true, ite_false]
        rw [eval_mod64 _ _ _ _ hd, hN, hD]
        simp [opFn]
      · refine ⟨_, rfl, ?_⟩
        simp only [Plan.nzOp, hdiv, ite_true]
        rw [eval_div64 _ _ _ _ hd, hN, hD]
        simp [opFn]
    obtain ⟨r, hr, hev3⟩ := hres
    let c3 : IRCursor := { c2 with stmts := [], st := c1.st.setVReg p.rRes r }
    have hb3 : findBlock? c3.func.blocks.toList c3.bid = some nb := hbn
    have hbj3 : findBlock? c3.func.blocks.toList p.bJ = some jb := hbj
    obtain ⟨c4, hjs, hf4, hb4, hs4, he4, hw4, hv4⟩ :=
      jump_out ctx.target c3 nb jb p.bJ p.rRes p.rOut rfl hb3 hnt hbj3 hjp
    have hc3loc := advance_loc hc2loc (d := c3) (count := 1) rfl rfl (by simp [c3, c2, hns])
    refine ⟨c4, hseg.trans ((ScopedSegs.single_checked htermGuard hc1loc hst).trans
      ((ScopedSegs.single_checked (by simpa using hn0) hc2loc
        (.plain (s := .binOp p.nzOp p.rRes p.eN p.eD) (rest := []) hns rfl hev3)).trans
          (.single_checked (by simpa using hn1) hc3loc hjs))), ?_, hb4, hs4, ?_, ?_, ?_⟩
    · exact hf4.trans hc1f
    · rw [he4]
      exact hc1e
    · exact hw1.trans ((Writes.set (by simp [Plan.written]) r).trans
        (hw4.mono (by simp [Plan.written])))
    · rw [hv4]
      simp [c3, hr]

def checkArithmeticDiamond (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .arithDiamond && match n.srcCode, n.succs with
  | .letBind dst (.app fn [a0, a1]) body, [j] =>
    (findDecl ctx.source fn).isNone &&
    match ctx.cert.nodes[j]?, arithTable.find? (fun t => t.1 == fn) with
    | some s, some t =>
      match extract ctx n s t.2 with
      | none => false
      | some p =>
        checkDiamondGuards ctx n p && ((match modeOf ctx n.irLoc.helperLabel? with
        | none => true
        | some sg => decide (sg.out ∉ p.written)) &&
        decide (ValueRel n.varMap a0 (.reg p.rNum)) && decide (ValueRel n.varMap a1 (.reg p.rDen)) &&
        decide (∃ q ∈ s.varMap, q.1 = dst) && decide (s.srcCode = body) &&
        decide (Flow n s) &&
        decide (∀ q ∈ s.jpMap, q ∈ n.jpMap) &&
        p.written.all (fun r => decide (jpProtected ctx r s.jpMap)) &&
        s.varMap.all (fun q =>
          if q.1 = dst then decide (q.2 = .reg p.rOut)
          else decide (q ∈ n.varMap) && p.written.all (fun r => avoidsB r q.2)))
    | _, _ => false
  | _, _ => false

theorem scalar_of_reg {st : IRState} {r : VReg} {v : MonoVal} (h : (VarRep.reg r).Matches st v) :
    v = .scalar (st.vregs r) := by
  cases v
  all_goals simp_all [VarRep.Matches]

theorem checkArithmeticDiamond_sound : RuleSound checkArithmeticDiamond := by
  intro ctx n h
  simp only [checkArithmeticDiamond, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  next dst fn a0 a1 body j hcode hsucc =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hdecl, h⟩ := h
    split at h
    next s t hs ht =>
      split at h
      · contradiction
      next p hp =>
        obtain ⟨hguard, h⟩ := Bool.and_eq_true_iff.mp h
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨houtSafe, hv0⟩, hv1⟩, hdst⟩, hbody⟩, hdepth⟩, hjps⟩, hprot⟩, hvars⟩ := h
        obtain ⟨⟨⟨f, hf, ⟨b0, hb0, hpre, hterm⟩, ⟨zb, hz, hzp, hzs, hzt⟩, ⟨nb, hn, hnp, hns, hnt⟩,
          ⟨jb, hj, hjp⟩⟩, hloc, hregs⟩, hdiv, hmask⟩ := extract_sound hp
        have hfn : findDecl ctx.source fn = none := Option.isNone_iff_eq_none.mp hdecl
        have hmem := List.mem_of_find?_eq_some ht
        have hbt := List.find?_some ht
        have hbeq : t.1 = fn := eq_of_beq hbt
        have hprim : ∃ nm, (nm, (p.mask, p.isDiv)) ∈ arithTable ∧ nm = fn := by
          refine ⟨t.1, ?_, hbeq⟩
          rw [hmask, hdiv]
          exact hmem
        intro ks x ms ic cs hrel _
        obtain ⟨code, env, k, mc, hms, hc, hk, hd, hF, hB, ⟨blk, hblk, hstmts⟩,
          hm, hh, hsp, hro, hvm, hj'⟩ := hrel
        subst hms
        rw [hc, hcode]
        refine ⟨?_, ?_⟩
        · intro y hstep
          cases hstep
        · intro code' env' k' mc' hstep
          cases hstep with
          | letVal heval =>
            rename_i val
            obtain ⟨v0, he0, hm0⟩ := value_sound hvm hv0
            obtain ⟨v1, he1, hm1⟩ := value_sound hvm hv1
            have e0 := scalar_of_reg hm0
            have e1 := scalar_of_reg hm1
            subst e0
            subst e1
            have hev : evalRhs ctx.source ctx.rodata env mc (.app fn [a0, a1]) =
                .val (.scalar (opFn p.mask p.isDiv (ic.st.vregs p.rNum) (ic.st.vregs p.rDen))) mc := by
              have := evalPrim_arith (ro := ctx.rodata) (e := (p.mask, p.isDiv)) hprim
                (ic.st.vregs p.rNum) (ic.st.vregs p.rDen) mc
              simp [evalRhs, evalAtoms, he0, he1, hfn, this]
            rw [hev] at heval
            simp only [RhsOut.val.injEq] at heval
            obtain ⟨rfl, rfl⟩ := heval
            have hf1 : ic.func = f := by
              have := hF.symm.trans hf
              exact Option.some.inj this
            have hb0' : b0 = blk := by
              have h1 : findBlock? f.blocks.toList n.irLoc.blockId = some blk := by
                rw [← hf1, ← hB]
                exact hblk
              exact Option.some.inj (hb0.symm.trans h1)
            subst hb0'
            have hst : ic.stmts = p.pre := hstmts.trans hpre
            rw [← hf1] at hz hn hj
            obtain ⟨ic', ⟨hsegs, hguarded⟩, hf', hb', hs', he', hw, hout⟩ := diamond_guarded p ctx n ic b0 zb nb jb
              hblk hst hterm hz hzp hzs hzt hn hnp hns hnt hj hjp hregs
              (a := ic.st.vregs p.rNum) (b := ic.st.vregs p.rDen) rfl rfl ⟨hF, hB, b0, hblk, hstmts⟩ hguard
            obtain ⟨hwm, hwsp, hwro⟩ := hw.mem
            have hfs : s.irLoc.func? ctx.target = some ic'.func := by
              have : IRLoc.func? ctx.target s.irLoc = IRLoc.func? ctx.target n.irLoc := by
                rw [hloc]
                rfl
              rw [this, hf', hF]
            refine ⟨j, by simp [hsucc], s, ks, ic', cs, hs, StackSegs.of_segs hsegs cs, ?_⟩
            refine ⟨body, env.bind dst _, k, mc, rfl, hbody.symm, (by
              change ABIFramesScoped ctx x (modeOf ctx s.irLoc.helperLabel?) _ s.irLoc.helperLabel? s.kont k ks cs
              rw [hloc, hdepth.1]
              apply ABIFramesScoped.transport hk hguarded
              intro sg hsg
              rw [hsg] at houtSafe
              obtain ⟨bs, hbs, hws⟩ := hw
              rw [hbs]
              apply Eq.symm
              apply bindParallelVals_vregs_not_mem
              intro q v hq heq
              exact of_decide_eq_true houtSafe (heq ▸ hws (q, v) hq)), hdepth.depth hd, hfs, ?_,
              ⟨jb, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hloc, hb']
            · rw [hf', hb']
              exact hj
            · rw [hs', hloc]
              rfl
            · rw [hwm]
              exact hm
            · rw [he']
              exact hh
            · rw [hwsp]
              exact hsp
            · rw [hwro]
              exact hro
            · intro q hq
              have hpv := hvars q hq
              by_cases hq1 : q.1 = dst
              · simp only [hq1, ↓reduceIte, decide_eq_true_eq] at hpv
                refine ⟨.scalar (opFn p.mask p.isDiv (ic.st.vregs p.rNum) (ic.st.vregs p.rDen)),
                  by simp [MonoEnv.bind, hq1], ?_⟩
                rw [hpv]
                exact hout
              · simp only [hq1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
                  List.all_eq_true] at hpv
                obtain ⟨v, hev, hmatch⟩ := hvm q hpv.1
                refine ⟨v, by simpa [MonoEnv.bind, hq1] using hev, ?_⟩
                exact hw.matches (fun r hr => avoidsB_sound _ _ (hpv.2 r hr)) hmatch
            · exact hw.jp hprot (jp_subset hjps hj')
          | letCall heval =>
            obtain ⟨v0, he0, hm0⟩ := value_sound hvm hv0
            obtain ⟨v1, he1, hm1⟩ := value_sound hvm hv1
            have e0 := scalar_of_reg hm0
            have e1 := scalar_of_reg hm1
            subst e0
            subst e1
            have := evalPrim_arith (ro := ctx.rodata) (e := (p.mask, p.isDiv)) hprim
              (ic.st.vregs p.rNum) (ic.st.vregs p.rDen) mc
            simp [evalRhs, evalAtoms, he0, he1, hfn, this] at heval
    · contradiction
  · contradiction


end Arithmetic

namespace Rodata
open LeanSVM.Compiler.LowerRodata
def checkRodataGet (ctx : LowerCtx) (n : LowerNode) : Bool :=
  (n.rule == .rodata) && match n.srcCode, n.succs with
  | .letBind dst (.app fn [tblA, idxA]) body, [j] =>
    match ctx.cert.nodes[j]? with
    | some s =>
      match rodataSizeOf fn with
      | some sz =>
        match tblIdOf n.varMap tblA with
        | some tbl =>
          match idxA with
          | .var idxVar =>
            match regIdOf n.varMap idxVar with
            | some rIdx =>
              match ctx.rodata.find? (fun t => t.1 == tbl) with
              | some (eid, bytes) =>
                match n.irLoc.func? ctx.target with
                | some f =>
                  match findBlock? f.blocks.toList n.irLoc.blockId with
                  | some b0 =>
                    match guardIdsOf b0 with
                    | some (_rG, _imm, bOob, bIn) =>
                      match findBlock? f.blocks.toList bIn with
                      | some bInBlk =>
                        match loadOf bInBlk with
                        | some (szI, v, rIdxI, off, lenI) =>
                          match findBlock? f.blocks.toList bOob with
                          | some bOobBlk =>
                            match constOf bOobBlk with
                            | some (z, zVal) =>
                              match findBlock? f.blocks.toList
                                  (match bInBlk.term with | .jmp t _ => t | _ => 0) with
                              | some bJoinBlk =>
                                match paramOf bJoinBlk with
                                | some rOut =>
                                  (pendingNotAt ctx n.kont.site n.irLoc &&
                                    pendingNotAt ctx n.kont.site ⟨n.irLoc.helperLabel?, bIn, 0⟩ &&
                                    pendingNotAt ctx n.kont.site ⟨n.irLoc.helperLabel?, bIn, 1⟩ &&
                                    pendingNotAt ctx n.kont.site ⟨n.irLoc.helperLabel?, bOob, 0⟩ &&
                                    pendingNotAt ctx n.kont.site ⟨n.irLoc.helperLabel?, bOob, 1⟩) &&
                                  ((match modeOf ctx n.irLoc.helperLabel? with
                                  | none => true
                                  | some sg => decide (sg.out ∉ [v, z, rOut])) &&
                                  decide (b0.term = .brCmpImm .uge rIdx
                                      (Int32.ofNat (bytes.size / rodataStride sz)) bOob #[] bIn #[]) &&
                                  decide (n.irLoc.stmtIdx = b0.stmts.size) &&
                                  decide (bInBlk.params.toList = []) &&
                                  decide (szI = sz) && decide (rIdxI = rIdx) &&
                                  decide (lenI = bytes.size / rodataStride sz) &&
                                  decide (bInBlk.term = .jmp bJoinBlk.id #[v]) &&
                                  decide (bOobBlk.params.toList = []) &&
                                  decide (zVal = 0) &&
                                  decide (bOobBlk.term = .jmp bJoinBlk.id #[z]) &&
                                  decide (eid = tbl) &&
                                  decide (bytes.size % rodataStride sz = 0) &&
                                  decide (0 < bytes.size / rodataStride sz) &&
                                  decide (bytes.size / rodataStride sz ≤ rodataMaxElems) &&
                                  decide (off.toNat % rodataStride sz = 0) &&
                                  decide (off.toNat + bytes.size ≤ ctx.target.rodata.size) &&
                                  decide (ctx.target.rodata.size ≤ rodataMaxPoolBytes) &&
                                  bytesEq ctx.target.rodata off.toNat bytes &&
                                  tableCertOf ctx.target off bytes.size (rodataStride sz) &&
                                  !(findDecl ctx.source fn).isSome &&
                                  decide (s.srcCode = body) &&
                                  decide (Flow n s) &&
                                  decide (∀ q ∈ s.jpMap, q ∈ n.jpMap) &&
                                  decide (s.irLoc.helperLabel? = n.irLoc.helperLabel?) &&
                                  decide (s.irLoc.blockId = bJoinBlk.id) &&
                                  decide (s.irLoc.stmtIdx = 0) &&
                                  decide (∃ p ∈ s.varMap, p.1 = dst) &&
                                  decide (jpProtected ctx v s.jpMap) &&
                                  decide (jpProtected ctx z s.jpMap) &&
                                  decide (jpProtected ctx rOut s.jpMap) &&
                                  s.varMap.all (fun p =>
                                    if p.1 = dst then decide (p.2 = .reg rOut)
                                    else decide (p ∈ n.varMap) && avoids v p.2 &&
                                      avoids z p.2 && avoids rOut p.2))
                                | none => false
                              | none => false
                            | none => false
                          | none => false
                        | none => false
                      | none => false
                    | none => false
                  | none => false
                | none => false
              | none => false
            | none => false
          | _ => false
        | none => false
      | none => false
    | none => false
  | _, _ => false

private theorem branch_guarded {ctx : LowerCtx} {site : Option (Nat × MonoVar)}
    {label : Option String} {c : IRCursor} {bB bJ : Block} {stmt : Stmt} {st1 : IRState}
    {src rOut : VReg} {tgt : BlockId}
    (hcstmts : c.stmts = [stmt]) (hplain : isPlainStmt stmt = true)
    (heval : evalIRStmt stmt c.st = some st1)
    (hB : findBlock? c.func.blocks.toList c.bid = some bB)
    (hterm : bB.term = .jmp tgt #[src])
    (hJ : findBlock? c.func.blocks.toList tgt = some bJ) (hparams : bJ.params = #[rOut])
    (hf : (IRLoc.mk label c.bid 0).func? ctx.target = some c.func)
    (hbs : bB.stmts.toList = [stmt])
    (hzero : pendingNotAt ctx site ⟨label, c.bid, 0⟩ = true)
    (hone : pendingNotAt ctx site ⟨label, c.bid, 1⟩ = true) :
    GuardedFuture ctx site c
      { c with bid := tgt, stmts := bJ.stmts.toList, st := bindBlockParams bJ.params #[src] st1 } := by
  have hfirst : IRStep ctx.target c { c with stmts := [], st := st1 } :=
    .plain hcstmts hplain heval
  have hsecond : IRStep ctx.target { c with stmts := [], st := st1 }
      { c with bid := tgt, stmts := bJ.stmts.toList, st := bindBlockParams bJ.params #[src] st1 } := by
    apply IRStep.jump (c := { c with stmts := [], st := st1 }) (args := #[src])
      rfl hB (by simp [hterm, evalIRTerm]) hJ
    simp [hparams]
  apply (GuardedFuture.single_checked hzero ⟨hf, rfl, bB, hB, by simp [hbs, hcstmts]⟩ hfirst).trans
  exact GuardedFuture.single_checked hone ⟨hf, rfl, bB, hB, by simp [hbs]⟩ hsecond

/-- Every accepted `rodata` node simulates one source step for every input: the IR diamond
    reads only the immutable pool image, so no hypothesis on the input is needed. -/
theorem checkRodataGet_sound : RuleSound checkRodataGet := by
  intro ctx n h
  simp only [checkRodataGet, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  next dst fn tblA idxA body j hcode hsucc =>
    cases hn : ctx.cert.nodes[j]? with
    | none => simp [hn] at h
    | some s =>
      simp only [hn] at h
      cases hszE : rodataSizeOf fn with
      | none => simp [hszE] at h
      | some sz =>
        simp only [hszE] at h
        cases htblE : tblIdOf n.varMap tblA with
        | none => simp [htblE] at h
        | some tbl =>
          simp only [htblE] at h
          cases idxA with
          | var idxVar =>
            cases hregE : regIdOf n.varMap idxVar with
            | none => simp [hregE] at h
            | some rIdx =>
              simp only [hregE] at h
              cases hfindE : ctx.rodata.find? (fun t => t.1 == tbl) with
              | none => simp [hfindE] at h
              | some t =>
                obtain ⟨eid, bytes⟩ := t
                simp only [hfindE] at h
                cases hfuncE : n.irLoc.func? ctx.target with
                | none => simp [hfuncE] at h
                | some f =>
                  simp only [hfuncE] at h
                  cases hb0E : findBlock? f.blocks.toList n.irLoc.blockId with
                  | none => simp [hb0E] at h
                  | some b0 =>
                    simp only [hb0E] at h
                    cases hguardE : guardIdsOf b0 with
                    | none => simp [hguardE] at h
                    | some tg =>
                      obtain ⟨_g, _imm, bOob, bIn⟩ := tg
                      simp only [hguardE] at h
                      cases hbInE : findBlock? f.blocks.toList bIn with
                      | none => simp [hbInE] at h
                      | some bInBlk =>
                        simp only [hbInE] at h
                        cases hloadE : loadOf bInBlk with
                        | none => simp [hloadE] at h
                        | some tl =>
                          obtain ⟨szI, v, rIdxI, off, lenI⟩ := tl
                          simp only [hloadE] at h
                          cases hbOobE : findBlock? f.blocks.toList bOob with
                          | none => simp [hbOobE] at h
                          | some bOobBlk =>
                            simp only [hbOobE] at h
                            cases hconstE : constOf bOobBlk with
                            | none => simp [hconstE] at h
                            | some tc =>
                              obtain ⟨z, zVal⟩ := tc
                              simp only [hconstE] at h
                              cases hjoinE : findBlock? f.blocks.toList
                                  (match bInBlk.term with | .jmp t _ => t | _ => 0) with
                              | none => simp [hjoinE] at h
                              | some bJoinBlk =>
                                simp only [hjoinE] at h
                                cases hparamE : paramOf bJoinBlk with
                                | none => simp [hparamE] at h
                                | some rOut =>
                                  simp only [hparamE] at h
                                  obtain ⟨hguards, h⟩ := Bool.and_eq_true_iff.mp h
                                  simp only [Bool.and_eq_true] at hguards
                                  obtain ⟨⟨⟨⟨hg0, hgIn0⟩, hgIn1⟩, hgOob0⟩, hgOob1⟩ := hguards
                                  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                                    and_assoc] at h
                                  obtain ⟨houtSafe, h⟩ := h
                                  obtain ⟨hterm0, hstmtEnd, hinP, hszI, hrIdxI, hlenI, hinTerm, hoobP,
                                    hzVal, hoobTerm, heid, hmod, -, hlenMax, -, -, -, hbytes, -, hnoDecl,
                                    hbody, hkont, hdepth, hjpsub, hhelper, hjoinId, hstmtIdx, -,
                                    hjpv, hjpz, hjpr, hvars⟩ := h
                                  have hdrop : b0.stmts.toList.drop n.irLoc.stmtIdx = [] := by
                                    simp [hstmtEnd]
                                  subst szI
                                  subst rIdxI
                                  subst lenI
                                  subst zVal
                                  subst tbl
                                  have hjoinParams : bJoinBlk.params = #[rOut] := paramOf_params hparamE
                                  have hloadStmts : bInBlk.stmts.toList =
                                      [.rodataLoad sz v rIdx off (bytes.size / rodataStride sz)] := loadOf_stmts hloadE
                                  have hconstStmts : bOobBlk.stmts.toList =
                                      [.constImm z 0] := constOf_stmts hconstE
                                  have hJf : findBlock? f.blocks.toList bJoinBlk.id =
                                      some bJoinBlk := by
                                    rw [hinTerm] at hjoinE
                                    exact hjoinE
                                  have hinParams : bInBlk.params = #[] := by
                                    rw [← Array.toList_inj]
                                    exact hinP
                                  have hoobParams : bOobBlk.params = #[] := by
                                    rw [← Array.toList_inj]
                                    exact hoobP
                                  have hnone : findDecl ctx.source fn = none := by
                                    cases hd2 : findDecl ctx.source fn with
                                    | none => rfl
                                    | some d => simp [hd2] at hnoDecl
                                  intro ks x ms ic cs hrel _
                                  obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb,
                                    ⟨blk, hblk, hstmts⟩, hm, hh, hsp, hro, hv, hj⟩ := hrel
                                  subst ms
                                  have hfuncEq : ic.func = f := Option.some.inj (hf.symm.trans hfuncE)
                                  have hblkEq : blk = b0 := by
                                    have hh2 : findBlock? f.blocks.toList n.irLoc.blockId =
                                        some blk := by
                                      rw [← hfuncEq, ← hb]
                                      exact hblk
                                    exact Option.some.inj (hh2.symm.trans hb0E)
                                  subst blk
                                  have hblkIc : findBlock? ic.func.blocks.toList ic.bid =
                                      some b0 := by
                                    rw [hfuncEq, hb]
                                    exact hb0E
                                  have hInIc : findBlock? ic.func.blocks.toList bIn =
                                      some bInBlk := by
                                    rw [hfuncEq]
                                    exact hbInE
                                  have hOobIc : findBlock? ic.func.blocks.toList bOob =
                                      some bOobBlk := by
                                    rw [hfuncEq]
                                    exact hbOobE
                                  have hJIc : findBlock? ic.func.blocks.toList bJoinBlk.id =
                                      some bJoinBlk := by
                                    rw [hfuncEq]
                                    exact hJf
                                  obtain ⟨tv, htvE, htvM⟩ :=
                                    value_sound hv (tblIdOf_valueRel htblE)
                                  obtain ⟨iv, hivE, hivM⟩ :=
                                    value_sound hv (regIdOf_valueRel hregE)
                                  have htvEq : tv = .scalar eid := by
                                    cases tv with
                                    | scalar t =>
                                      simp only [VarRep.Matches] at htvM
                                      rw [← htvM]
                                    | nat t => simp [VarRep.Matches] at htvM
                                    | ctor t vs => simp [VarRep.Matches] at htvM
                                    | erased => simp [VarRep.Matches] at htvM
                                  subst htvEq
                                  have hivEq : iv = .scalar (ic.st.vregs rIdx) := by
                                    cases iv with
                                    | scalar t =>
                                      simp only [VarRep.Matches] at hivM
                                      rw [hivM]
                                    | nat t => simp [VarRep.Matches] at hivM
                                    | ctor t vs => simp [VarRep.Matches] at hivM
                                    | erased => simp [VarRep.Matches] at hivM
                                  subst hivEq
                                  have hevalapp :
                                      evalRhs ctx.source ctx.rodata env mc
                                          (.app fn [tblA, .var idxVar]) =
                                        .val (.scalar (rodataLoadVal bytes sz 0 (bytes.size / rodataStride sz)
                                          (ic.st.vregs rIdx))) mc := by
                                    simp only [evalRhs, evalAtoms, htvE, hivE, hnone]
                                    exact eval_rodataPrim hszE hfindE
                                  rw [hc, hcode]
                                  refine ⟨?_, ?_⟩
                                  · intro y hstep
                                    cases hstep
                                  · intro code' env' k' mc' hstep
                                    cases hstep with
                                    | letVal heval =>
                                      rw [hevalapp] at heval
                                      simp only [RhsOut.val.injEq] at heval
                                      obtain ⟨hval, hmcEq⟩ := heval
                                      subst hval
                                      subst hmcEq
                                      by_cases hlt : (ic.st.vregs rIdx).toNat < (bytes.size / rodataStride sz)
                                      · have hvalEq :
                                            rodataLoadVal ctx.target.rodata sz off (bytes.size / rodataStride sz)
                                                (ic.st.vregs rIdx) =
                                              rodataLoadVal bytes sz 0 (bytes.size / rodataStride sz)
                                                (ic.st.vregs rIdx) :=
                                          rodataLoadVal_congr hmod hbytes hlt rfl
                                        have htermEval : evalIRTerm b0.term ic.st =
                                            .jump bIn #[] := by
                                          have hnot : ¬ (bytes.size / rodataStride sz) ≤ (ic.st.vregs rIdx).toNat :=
                                            Nat.not_le_of_gt hlt
                                          simp [hterm0, evalIRTerm,
                                            bounds_branch (bytes.size / rodataStride sz) hlenMax (ic.st.vregs rIdx),
                                            hnot]
                                        have hstep0 : IRStep ctx.target ic
                                            ⟨ic.func, bIn, bInBlk.stmts.toList,
                                              bindBlockParams bInBlk.params #[] ic.st, ic.env⟩ := by
                                          refine IRStep.jump (hstmts.trans hdrop) hblkIc
                                            htermEval hInIc ?_
                                          simp [hinParams]
                                        have hevalStmt : evalIRStmt
                                            (.rodataLoad sz v rIdx off (bytes.size / rodataStride sz)) ic.st =
                                            some (ic.st.setVReg v
                                              (rodataLoadVal ctx.target.rodata sz off (bytes.size / rodataStride sz)
                                                (ic.st.vregs rIdx))) := by
                                          simp [evalIRStmt, hro]
                                        have hseg1 := branch_segs (p := ctx.target) (c :=
                                          ⟨ic.func, bIn, bInBlk.stmts.toList,
                                              bindBlockParams bInBlk.params #[] ic.st, ic.env⟩)
                                          (bB := bInBlk) (bJ := bJoinBlk)
                                          (s := .rodataLoad sz v rIdx off (bytes.size / rodataStride sz))
                                          (st1 := ic.st.setVReg v
                                            (rodataLoadVal ctx.target.rodata sz off (bytes.size / rodataStride sz)
                                              (ic.st.vregs rIdx)))
                                          (src := v) (rOut := rOut) (tgt := bJoinBlk.id)
                                          hloadStmts rfl (by simpa [hinParams] using hevalStmt) hInIc hinTerm hJIc
                                          hjoinParams
                                        have hguard1 := branch_guarded (ctx := ctx) (site := n.kont.site)
                                          (label := n.irLoc.helperLabel?) (c :=
                                          ⟨ic.func, bIn, bInBlk.stmts.toList,
                                              bindBlockParams bInBlk.params #[] ic.st, ic.env⟩)
                                          (bB := bInBlk) (bJ := bJoinBlk)
                                          (stmt := .rodataLoad sz v rIdx off (bytes.size / rodataStride sz))
                                          (st1 := ic.st.setVReg v
                                            (rodataLoadVal ctx.target.rodata sz off (bytes.size / rodataStride sz)
                                              (ic.st.vregs rIdx)))
                                          (src := v) (rOut := rOut) (tgt := bJoinBlk.id)
                                          hloadStmts rfl (by simpa [hinParams] using hevalStmt) hInIc hinTerm hJIc
                                          hjoinParams
                                          hf hloadStmts hgIn0 hgIn1
                                        have hseg := IRSegs.trans (IRSegs.single hstep0) hseg1
                                        refine ⟨j, by simp [hsucc], s, ks, _, cs, hn,
                                          StackSegs.of_segs hseg cs, ?_⟩
                                        refine ⟨body,
                                          env.bind dst (.scalar (rodataLoadVal bytes sz 0 (bytes.size / rodataStride sz)
                                            (ic.st.vregs rIdx))), k, mc, rfl, hbody.symm, (by
                                            change ABIFramesScoped ctx x (modeOf ctx s.irLoc.helperLabel?) _
                                              s.irLoc.helperLabel? s.kont k ks cs
                                            rw [hhelper, hkont]
                                            apply ABIFramesScoped.transport hk
                                              ((GuardedFuture.single_checked hg0
                                                ⟨hf, hb, b0, hblkIc, hstmts⟩ hstep0).trans hguard1)
                                            intro sg hsg
                                            rw [hsg] at houtSafe
                                            have hn := of_decide_eq_true houtSafe
                                            have hv' : sg.out ≠ v := fun he => hn (by simp [he])
                                            have hz' : sg.out ≠ z := fun he => hn (by simp [he])
                                            have hr' : sg.out ≠ rOut := fun he => hn (by simp [he])
                                            simp [hjoinParams, bindBlockParams_singleton, IRState.setVReg, hv', hr']),
                                          Flow.depth ⟨hkont, hdepth⟩ hd, ?_, ?_, ?_, ?_, hh, ?_, ?_, ?_, ?_⟩
                                        · simp only [IRLoc.func?, hhelper]
                                          exact hf
                                        · exact hjoinId.symm
                                        · refine ⟨bJoinBlk, hJIc, ?_⟩
                                          simp [hstmtIdx]
                                        · simpa [hjoinParams, hinParams] using hm
                                        · simpa [hjoinParams, hinParams] using hsp
                                        · simpa [hjoinParams, hinParams] using hro
                                        · intro p hp
                                          have hpv := hvars p hp
                                          by_cases he : p.1 = dst
                                          · simp only [he, ↓reduceIte] at hpv
                                            have hp2 : p.2 = .reg rOut :=
                                              of_decide_eq_true hpv
                                            refine ⟨.scalar (rodataLoadVal bytes sz 0 (bytes.size / rodataStride sz)
                                              (ic.st.vregs rIdx)),
                                              by simp [MonoEnv.bind, he], ?_⟩
                                            rw [hp2]
                                            simp [hvalEq, hjoinParams,
                                              VarRep.Matches]
                                          · simp only [he, ↓reduceIte, Bool.and_eq_true,
                                              decide_eq_true_eq, and_assoc] at hpv
                                            obtain ⟨valE, hev, hmatch⟩ := hv p hpv.1
                                            refine ⟨valE,
                                              by simpa [MonoEnv.bind, he] using hev, ?_⟩
                                            simp only [hjoinParams, bindBlockParams_singleton]
                                            exact matches_write hpv.2.2.2
                                              (matches_write hpv.2.1 hmatch)
                                        · have hj1 : JpEnvRel ctx s.jpMap env.jps ic.st :=
                                            jp_subset hjpsub hj
                                          have hj2 := jp_write hjpv hj1
                                            (rodataLoadVal ctx.target.rodata sz off (bytes.size / rodataStride sz)
                                              (ic.st.vregs rIdx))
                                          have hj3 := jp_write hjpr hj2
                                            ((ic.st.setVReg v
                                              (rodataLoadVal ctx.target.rodata sz off (bytes.size / rodataStride sz)
                                                (ic.st.vregs rIdx))).vregs v)
                                          simpa [hjoinParams, hinParams, MonoEnv.bind] using hj3
                                      · have hle : (bytes.size / rodataStride sz) ≤ (ic.st.vregs rIdx).toNat :=
                                          Nat.le_of_not_gt hlt
                                        have htermEval : evalIRTerm b0.term ic.st =
                                            .jump bOob #[] := by
                                          simp [hterm0, evalIRTerm,
                                            bounds_branch (bytes.size / rodataStride sz) hlenMax (ic.st.vregs rIdx),
                                            hle]
                                        have hstep0 : IRStep ctx.target ic
                                            ⟨ic.func, bOob, bOobBlk.stmts.toList,
                                              bindBlockParams bOobBlk.params #[] ic.st, ic.env⟩ := by
                                          refine IRStep.jump (hstmts.trans hdrop) hblkIc
                                            htermEval hOobIc ?_
                                          simp [hoobParams]
                                        have hevalStmt : evalIRStmt (.constImm z 0) ic.st =
                                            some (ic.st.setVReg z 0) := rfl
                                        have hseg1 := branch_segs (p := ctx.target) (c :=
                                          ⟨ic.func, bOob, bOobBlk.stmts.toList,
                                              bindBlockParams bOobBlk.params #[] ic.st, ic.env⟩)
                                          (bB := bOobBlk) (bJ := bJoinBlk)
                                          (s := .constImm z 0)
                                          (st1 := ic.st.setVReg z 0)
                                          (src := z) (rOut := rOut) (tgt := bJoinBlk.id)
                                          hconstStmts rfl (by simpa [hoobParams] using hevalStmt) hOobIc hoobTerm hJIc
                                          hjoinParams
                                        have hguard1 := branch_guarded (ctx := ctx) (site := n.kont.site)
                                          (label := n.irLoc.helperLabel?) (c :=
                                          ⟨ic.func, bOob, bOobBlk.stmts.toList,
                                              bindBlockParams bOobBlk.params #[] ic.st, ic.env⟩)
                                          (bB := bOobBlk) (bJ := bJoinBlk)
                                          (stmt := .constImm z 0)
                                          (st1 := ic.st.setVReg z 0)
                                          (src := z) (rOut := rOut) (tgt := bJoinBlk.id)
                                          hconstStmts rfl (by simpa [hoobParams] using hevalStmt) hOobIc hoobTerm hJIc
                                          hjoinParams
                                          hf hconstStmts hgOob0 hgOob1
                                        have hseg := IRSegs.trans (IRSegs.single hstep0) hseg1
                                        refine ⟨j, by simp [hsucc], s, ks, _, cs, hn,
                                          StackSegs.of_segs hseg cs, ?_⟩
                                        refine ⟨body,
                                          env.bind dst (.scalar (rodataLoadVal bytes sz 0 (bytes.size / rodataStride sz)
                                            (ic.st.vregs rIdx))), k, mc, rfl, hbody.symm, (by
                                            change ABIFramesScoped ctx x (modeOf ctx s.irLoc.helperLabel?) _
                                              s.irLoc.helperLabel? s.kont k ks cs
                                            rw [hhelper, hkont]
                                            apply ABIFramesScoped.transport hk
                                              ((GuardedFuture.single_checked hg0
                                                ⟨hf, hb, b0, hblkIc, hstmts⟩ hstep0).trans hguard1)
                                            intro sg hsg
                                            rw [hsg] at houtSafe
                                            have hn := of_decide_eq_true houtSafe
                                            have hv' : sg.out ≠ v := fun he => hn (by simp [he])
                                            have hz' : sg.out ≠ z := fun he => hn (by simp [he])
                                            have hr' : sg.out ≠ rOut := fun he => hn (by simp [he])
                                            simp [hjoinParams, bindBlockParams_singleton, IRState.setVReg, hz', hr']),
                                          Flow.depth ⟨hkont, hdepth⟩ hd, ?_, ?_, ?_, ?_, hh, ?_, ?_, ?_, ?_⟩
                                        · simp only [IRLoc.func?, hhelper]
                                          exact hf
                                        · exact hjoinId.symm
                                        · refine ⟨bJoinBlk, hJIc, ?_⟩
                                          simp [hstmtIdx]
                                        · simpa [hjoinParams, hoobParams] using hm
                                        · simpa [hjoinParams, hoobParams] using hsp
                                        · simpa [hjoinParams, hoobParams] using hro
                                        · intro p hp
                                          have hpv := hvars p hp
                                          by_cases he : p.1 = dst
                                          · simp only [he, ↓reduceIte] at hpv
                                            have hp2 : p.2 = .reg rOut :=
                                              of_decide_eq_true hpv
                                            refine ⟨.scalar (rodataLoadVal bytes sz 0 (bytes.size / rodataStride sz)
                                              (ic.st.vregs rIdx)),
                                              by simp [MonoEnv.bind, he], ?_⟩
                                            rw [hp2]
                                            have hoob2 : rodataLoadVal bytes sz 0 (bytes.size / rodataStride sz)
                                                (ic.st.vregs rIdx) = 0 :=
                                              rodataLoadVal_oob _ _ _ _ _ hle
                                            simp [hoob2, hjoinParams,
                                              VarRep.Matches]
                                          · simp only [he, ↓reduceIte, Bool.and_eq_true,
                                              decide_eq_true_eq, and_assoc] at hpv
                                            obtain ⟨valE, hev, hmatch⟩ := hv p hpv.1
                                            refine ⟨valE,
                                              by simpa [MonoEnv.bind, he] using hev, ?_⟩
                                            simp only [hjoinParams, bindBlockParams_singleton]
                                            exact matches_write hpv.2.2.2
                                              (matches_write hpv.2.2.1 hmatch)
                                        · have hj1 : JpEnvRel ctx s.jpMap env.jps ic.st :=
                                            jp_subset hjpsub hj
                                          have hj2 := jp_write hjpz hj1 0
                                          have hj3 := jp_write hjpr hj2
                                            ((ic.st.setVReg z 0).vregs z)
                                          simpa [hjoinParams, hoobParams, MonoEnv.bind] using hj3
                                    | letCall heval =>
                                      rw [hevalapp] at heval
                                      simp at heval
          | lit l => simp at h
          | erased => simp at h
  next => contradiction



end Rodata

namespace Effects
open LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerEffects

def checkSyscall (ctx : LowerCtx) (n : LowerNode) : Bool :=
  pendingNotAt ctx n.kont.site n.irLoc && (n.rule == .syscall && match n.srcCode, n.succs, syscall? ctx n with
  | .letBind dst (.externCall sym args) body, [j], some (d, irSym, rs) =>
    match ctx.cert.nodes[j]? with
    | none => false
    | some s =>
      (match modeOf ctx n.irLoc.helperLabel?, d with
      | some sg, some r => decide (sg.out ≠ r)
      | _, _ => true) &&
      decide (s.srcCode = body) && decide (s.irLoc = { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 1 }) &&
      decide (Flow n s) &&
      decide (∀ q ∈ s.jpMap, q ∈ n.jpMap) && (irSym == sym) && decide (args.length ≤ 5) &&
      arguments n.varMap args rs &&
      (match d with
      | none => true
      | some r => decide (jpProtected ctx r s.jpMap)) &&
      s.varMap.all (fun p => if p.1 = dst then
        match d with
        | none => false
        | some r => decide (p.2 = .reg r)
        else decide (p ∈ n.varMap) && match d with
          | none => true
          | some r => avoids r p.2)
  | _, _, _ => false)

private theorem arguments_eval {m env st}
    (hv : ∀ p ∈ m, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    {args rs} (ha : arguments m args rs = true) :
    evalAtoms env args = some (rs.map (fun r => MonoVal.scalar (st.vregs r))) ∧
      args.length = rs.length := by
  induction args generalizing rs with
  | nil =>
    cases rs
    all_goals simp_all [arguments, evalAtoms]
  | cons a args ih =>
    cases rs with
    | nil => simp [arguments] at ha
    | cons r rs =>
      simp only [arguments, Bool.and_eq_true, decide_eq_true_eq] at ha
      obtain ⟨v, he, hm⟩ := value_sound hv ha.1
      cases v
      all_goals simp only [VarRep.Matches] at hm
      all_goals try contradiction
      obtain ⟨hx, hl⟩ := ih ha.2
      simp [evalAtoms, he, ← hm, hx, hl]
private theorem packed (st : IRState) (rs : List VReg) (hl : rs.length ≤ 5) :
    sysArgs (rs.map (fun r => MonoVal.scalar (st.vregs r))) = some (evalCallArgs st rs.toArray) := by
  rcases rs with _ | ⟨a, rs⟩
  · rfl
  rcases rs with _ | ⟨b, rs⟩
  · simp [sysArgs, evalCallArgs]
  rcases rs with _ | ⟨c, rs⟩
  · simp [sysArgs, evalCallArgs]
  rcases rs with _ | ⟨d, rs⟩
  · simp [sysArgs, evalCallArgs]
  rcases rs with _ | ⟨e, rs⟩
  · simp [sysArgs, evalCallArgs]
  rcases rs with _ | ⟨f, rs⟩
  · simp [sysArgs, evalCallArgs]
  · simp at hl
private theorem matches_regs {a b : IRState} (h : a.vregs = b.vregs) (rep : VarRep) :
    ∀ v, rep.Matches a v → rep.Matches b v := by
  induction rep using VarRep.rec
    (motive_2 := fun rs => ∀ vs, VarRep.MatchesList a rs vs → VarRep.MatchesList b rs vs)
  all_goals intros
  all_goals rename_i v hv
  all_goals cases v
  all_goals simp_all [VarRep.Matches, VarRep.MatchesList]
private theorem jp_regs {ctx jm js a b} (h : a.vregs = b.vregs) (hj : JpEnvRel ctx jm js a) :
    JpEnvRel ctx jm js b := by
  induction hj with
  | mk hv hj ih =>
    refine .mk ?_ (fun q hq jp n hf hn => ih q hq jp n hf hn h)
    intro q hq
    obtain ⟨jp, n, hf, hn, hb, hp, hm⟩ := hv q hq
    refine ⟨jp, n, hf, hn, hb, hp, ?_⟩
    intro p hpm hnot
    obtain ⟨v, he, hv⟩ := hm p hpm hnot
    exact ⟨v, he, matches_regs h p.2 v hv⟩
private theorem syscall_run {ctx n d sym rs}
    (ha : syscall? ctx n = some (d, sym, rs)) (ic : IRCursor) (blk : Block)
    (hf : n.irLoc.func? ctx.target = some ic.func) (hb : ic.bid = n.irLoc.blockId)
    (hblk : findBlock? ic.func.blocks.toList ic.bid = some blk)
    (hs : ic.stmts = blk.stmts.toList.drop n.irLoc.stmtIdx)
    {rv mem host} (hc : solanaSyscallSem.call sym (evalCallArgs ic.st rs.toArray)
      ic.st.mem ic.env = some (rv, mem, host)) :
    IRStep ctx.target ic { ic with
      stmts := blk.stmts.toList.drop (n.irLoc.stmtIdx + 1)
      st := hostResult ic.st d rv mem
      env := host } := by
  unfold syscall? at ha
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
    next d' sym' rs' =>
      cases ha
      simp only [Array.toArray_toList] at hc
      rw [List.drop_add_one_eq_tail_drop, hd]
      exact .syscall (hs.trans hd) hc

/-- Local simulation at every input whose private region is respected by the source syscall. -/
theorem checkSyscall_sound_observable {ctx n} (hc : checkSyscall ctx n = true)
    (x : Input) (ho : ∀ dst sym args body,
      n.srcCode = .letBind dst (.externCall sym args) body → Respects x.privateRegion sym) :
    ∀ ks ms ic cs, StateRel ctx n ks x ms ic cs →
      (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
        ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧ ObsEq x y z) ∧
      (∀ code env k mc, MonoStep ctx.source ctx.rodata ms (.running code env k mc) →
        ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
          StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
          StateRel ctx n' ks' x (.running code env k mc) ic' cs') := by
  obtain ⟨hguard, hc⟩ := Bool.and_eq_true_iff.mp hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  next dst sym args body j d irSym rs hcode hsucc ha =>
    split at hc
    next => contradiction
    next s hn =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨houtSafe, hbody⟩, hloc⟩, hdepth⟩, hjps⟩, hsym⟩, hlen⟩, hargs⟩, hwrite⟩, hvars⟩ := hc
      subst irSym
      intro ks ms ic cs hrel
      obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩,
        hm, hh, hsp, hro, hv, hj⟩ := hrel
      subst ms
      rw [hc, hcode]
      obtain ⟨heval, hlength⟩ := arguments_eval hv hargs
      have hpack := packed ic.st rs (hlength ▸ hlen)
      refine ⟨?_, ?_⟩
      · intro y hstep
        cases hstep
      · intro code' env' k' mc' hstep
        cases hstep with
        | letVal he =>
          simp only [evalRhs, heval, hpack] at he
          cases hcall : solanaSyscallSem.call sym (evalCallArgs ic.st rs.toArray) mc.mem mc.host with
          | none => simp [hcall] at he
          | some result =>
            rcases result with ⟨rv, mem, host⟩
            simp only [hcall, RhsOut.val.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            obtain ⟨mem', hcall', hm'⟩ := ho dst sym args body hcode _ _ _ _ _ _ _ hm hcall
            rw [← hh] at hcall'
            have hseg := syscall_run ha ic blk hf hb hblk hstmts hcall'
            refine ⟨j, by simp [hsucc], s, ks, _, cs, hn, StackSegs.of_segs (.single hseg) cs, ?_⟩
            refine ⟨body, env.bind dst (.scalar rv), k, _, rfl, hbody.symm, (by
              change ABIFramesScoped ctx x (modeOf ctx s.irLoc.helperLabel?) _ s.irLoc.helperLabel? s.kont k ks cs
              rw [hloc, hdepth.1]
              apply ABIFramesScoped.transport hk (.single_checked hguard ⟨hf, hb, blk, hblk, hstmts⟩ hseg)
              intro sg hsg
              cases d with
              | none => rfl
              | some r =>
                rw [hsg] at houtSafe
                simp [hostResult, IRState.setVReg, IRState.setMem, of_decide_eq_true houtSafe]),
              hdepth.depth hd, ?_, ?_,
              ⟨blk, hblk, ?_⟩, ?_, rfl, ?_, ?_, ?_, ?_⟩
            · simpa [hloc, IRLoc.func?] using hf
            · simpa [hloc] using hb
            · simp [hloc]
            · cases d
              all_goals exact hm'
            · cases d
              all_goals exact hsp
            · cases d
              all_goals exact hro
            · intro p hp
              have hpv := hvars p hp
              by_cases he : p.1 = dst
              · simp only [he, ↓reduceIte] at hpv
                cases d with
                | none => contradiction
                | some r =>
                  have hr := of_decide_eq_true hpv
                  refine ⟨.scalar rv, by simp [MonoEnv.bind, he], ?_⟩
                  simp [hr, VarRep.Matches, hostResult, IRState.setVReg]
              · simp only [he, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hpv
                obtain ⟨v, hev, hmatch⟩ := hv p hpv.1
                refine ⟨v, by simpa [MonoEnv.bind, he] using hev, ?_⟩
                have hmatch' := matches_regs (a := ic.st) (b := ic.st.setMem mem') rfl p.2 v hmatch
                cases d with
                | none => exact hmatch'
                | some r => exact action_preserves (.imm r rv) _ p.2 v hpv.2 hmatch'
            · have hj' := jp_regs (a := ic.st) (b := ic.st.setMem mem') rfl (jp_subset hjps hj)
              cases d with
              | none => exact hj'
              | some r =>
                  exact jp_write (of_decide_eq_true hwrite) hj' rv
        | letCall he =>
          simp only [evalRhs, heval, hpack] at he
          split at he
          all_goals contradiction
  next => contradiction

/-- These two host operations respect arbitrary compiler-private scratch. -/
def check (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkSyscall ctx n && match n.srcCode with
  | .letBind _ (.externCall sym _) _ => sym == "sol_memset_" || sym == "sol_log_64_"
  | _ => false

theorem sound (ctx : LowerCtx) (n : LowerNode) (h : check ctx n = true) :
    NodeSimulation ctx n := by
  intro ks x ms ic cs hr _
  obtain ⟨hc, hs⟩ := Bool.and_eq_true_iff.mp h
  apply checkSyscall_sound_observable hc x ?_ ks ms ic cs hr
  intro dst sym args body he
  simp only [he, Bool.or_eq_true, beq_iff_eq] at hs
  rcases hs with rfl | rfl
  · exact LowerEffects.respects_memset x.privateRegion
  · exact LowerEffects.respects_log64 x.privateRegion

end Effects

end OrdinaryLift


private theorem ordinary_simulation {ctx n} (h : OrdinaryLift.NodeSimulation ctx n) :
    NodeSimulationABI ctx n :=
  fun ks x ms ic cs hr _ => h ks x ms ic cs hr True.intro

/-- Pure source control changes keep the target cursor unchanged. -/
def checkControlZero (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .control && match n.srcCode with
  | .cases d alts dflt => LowerControl.checkFold ctx n d alts dflt
  | .jp j ps jb body => LowerControl.checkJp ctx n j ps jb body
  | _ => false

private theorem controlZero_sound {ctx n} (h : checkControlZero ctx n = true) : NodeSimulationABI ctx n := by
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

private theorem base_simulation {ctx n} (h : checkBaseABI ctx n = true)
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

/-- Only an actual successful step may use a scalar hardware return. -/
def scalarizedOkReturn? (ctx : LowerCtx) (n : LowerNode)
    (facts : List RegFact := []) : Option (MonoVar × VReg) := do
  let .ret v := n.srcCode | none
  let rep ← n.varMap.lookup? v
  let payload ← okPayload? rep
  let f ← n.irLoc.func? ctx.target
  let b ← findBlock? f.blocks.toList n.irLoc.blockId
  let .ret r := b.term | none
  let boolMode := scalarizedOkBoolLabel ctx n.irLoc.helperLabel?
  if b.stmts.size = n.irLoc.stmtIdx && checkPayloadReturn boolMode facts payload r &&
      payloadModeCompatible boolMode payload then some (v, r) else none

def checkScalarizedOkReturn (ctx : LowerCtx) (n : LowerNode) (facts : List RegFact := []) : Bool :=
  decide (n.kont = .direct none ∧ modeOf ctx n.irLoc.helperLabel? = none) &&
    scalarizedOkLabel ctx n.irLoc.helperLabel? &&
    (match n.callDepth? with | some (_ + 1) => true | _ => false) &&
    canonicalReturnCoverage ctx.cert.nodes.size n.succs && (scalarizedOkReturn? ctx n facts).isSome

private theorem scalarizedOkReturn_run {ctx n v r facts}
    (hs : scalarizedOkReturn? ctx n facts = some (v, r))
    (ic : IRCursor) (blk : Block)
    (hf : n.irLoc.func? ctx.target = some ic.func) (hb : ic.bid = n.irLoc.blockId)
    (hblk : findBlock? ic.func.blocks.toList ic.bid = some blk)
    (hst : ic.stmts = blk.stmts.toList.drop n.irLoc.stmtIdx)
    (hfacts : FactsHold facts ic.st)
    {env : MonoEnv} (hv : ∀ p ∈ n.varMap, ∃ val, env.vars p.1 = some val ∧ p.2.Matches ic.st val) :
    n.srcCode = .ret v ∧ ∃ val, env.vars v = some (.ctor 0 [val, .erased]) ∧
      (okResultRep (scalarizedOkBoolLabel ctx n.irLoc.helperLabel?) r).Matches ic.st val ∧
      ic.Ret (ic.st.vregs r) ic.st.mem ic.env := by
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
          split at hs
          next hcheck =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
            obtain ⟨⟨hend, hpay⟩, hmode⟩ := hcheck
            cases hs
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
                    refine ⟨hc, val, hval, payloadReturn_sound hpay hmode hfacts hm.1, ?_⟩
                    refine ⟨?_, blk, hblk, ?_, rfl, rfl⟩
                    · rw [hst, ← hend]
                      simp
                    · simp [ht, evalIRTerm]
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
  obtain ⟨⟨v, r⟩, hsite⟩ := Option.isSome_iff_exists.mp hsite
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
  obtain ⟨hcode, val, heval, hmatch, hret⟩ :=
    scalarizedOkReturn_run hsite ic blk hf hb hblk hstmts hfacts hv
  let rv := ic.st.vregs r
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
        have hkret : abiK ctx s x (callRet caller fr.dst? rest rv ic.st.mem ic.env) k' ks cs := by
          change ABIFramesScoped ctx x (modeOf ctx s.irLoc.helperLabel?) _ s.irLoc.helperLabel? s.kont k' ks cs
          apply ABIFramesScoped.transport hkont (.call hguard hcall)
          intro sg hsg
          cases hr : fr.dst? with
          | none => rfl
          | some rd =>
            simp [hostResult, IRState.setVReg, IRState.setMem, hout sg rd hsg hr]
        refine ⟨fr.retNode, hj, s, ks, callRet caller fr.dst? rest rv ic.st.mem ic.env, cs,
          hs, .step (.pop hcall hret) (.refl _), ?_⟩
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
          · obtain ⟨rd, hr, hrep⟩ := hdst p hp he
            refine ⟨.ctor 0 [val, .erased], by simp [MonoEnv.bind, he], ?_⟩
            rw [hrep]
            have hmatch' : (okResultRep (scalarizedOkBoolLabel ctx n.irLoc.helperLabel?) rd).Matches
                (hostResult caller.st (some rd) rv ic.st.mem) val := by
              cases hmBool : scalarizedOkBoolLabel ctx n.irLoc.helperLabel?
              all_goals cases val
              all_goals simp_all [okResultRep, VarRep.Matches, hostResult, IRState.setVReg, rv]
            simpa [callRet, hr, VarRep.Matches, VarRep.MatchesList] using hmatch'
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
  checkScalarizedOkReturn ctx n || (checkJoinedStepReturn ctx n || checkDirect ctx n) || (checkBaseABI ctx n &&
    (LowerReturn.checkReturn ctx {n with rule := .ret} ||
      checkHelperReturnABI ctx {n with rule := .helperRet} ||
      checkFallibleReturn ctx {n with rule := .fallibleRet}))

theorem checkBase_sound (ctx : LowerCtx) (n : LowerNode)
    (hkind : checkFunctionKinds ctx.target = true) (h : checkBase ctx n = true) :
    NodeSimulation ctx n := by
  obtain hnew | hb := Bool.or_eq_true_iff.mp h
  · obtain hok | hd := Bool.or_eq_true_iff.mp hnew
    · exact checkScalarizedOkReturn_sound ctx n hok
    · obtain hj | hd := Bool.or_eq_true_iff.mp hd
      · exact checkJoinedStepReturn_sound ctx n hj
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

/-- Complete syntax dispatcher. The ABI composition below checks which lifts are available. -/
def validateLowerNodeABI (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.rule with
  | .val => LowerValue.checkValue ctx n || LowerValue.checkReuse ctx n
  | .layout => LowerBoolMaterialize.checkBoolCtorMaterialize ctx n ||
      (LowerLayout.checkLayout ctx n || checkLayoutABI ctx n)
  | .scalar => LowerScalar.checkScalar ctx n || LowerScalar.checkScalarFacts ctx n
  | .arith => false
  | .mem => LowerMemory.checkMemory ctx n || LowerStackAlloc.checkStackAllocNode ctx n
  | .syscall => LowerEffects.checkSyscall ctx n
  | .rodata => LowerRodata.checkRodataGet ctx n
  | .control => LowerControl.checkControl ctx n
  | .ret => LowerReturn.checkReturn ctx n
  | .zeroFold => LowerFold.checkZeroFold ctx n
  | .inline => InlineLift.checkBoolJoinedStepReturn ctx n
      (atLoc ctx.target (computeRegFacts ctx.target) n.irLoc) ||
      (LowerInline.checkInline ctx n || LowerInline.checkTailCall ctx n ||
      LowerInline.checkInlineRet ctx n || InlineLift.checkInlineRet ctx n ||
      ScopedInlineLift.checkInlineBody ctx n || ScopedInlineLift.checkInlineLoopEntry ctx n)
  | .helperCall => checkScalarizedOkResume ctx n || checkScalarHelperPrefix ctx n || checkFallibleCall ctx n
  | .helperRet => LowerHelpers.checkHelperReturn ctx n
  | .argPack => checkArgPack ctx n
  | .fallibleRet =>
    checkScalarizedOkReturn ctx n (atLoc ctx.target (computeRegFacts ctx.target) n.irLoc) ||
      checkFallibleReturn ctx n
  | .arithDiamond => LowerArithmetic.checkArithmeticDiamond ctx n

/-! Cursor-aware composition keeps intermediate memory exact and records both host cursors.
The explicit frontier obligation concerns source reachability, rather than a semantic conclusion. -/
namespace Cursor
open LeanSVM LeanSVM.Compiler LowerSource LowerSemantics LowerObservation LowerCertificate
open CompileProofs LowerIRBridge LowerProofs ProgramRefinement
open LowerStackAlloc LowerStackAlloc.Cursor

def RelWith (K : KontSpec) (ctx : LowerCtx) (n : LowerNode) (ks : List CallFrameRel) (x : Input)
    (ms : MonoState) (ic : IRCursor) (cs : List IRCursor) : Prop :=
  ∃ code env k mc, ms = .running code env k mc ∧
    (AllocationCursor.mk mc.sp mc.host.stackSp ic.env.stackSp).Rel mc ic ∧
    StateRelWith K ctx n ks { x with privateRegion := fun _ => False }
      (.running code env k (rebaseMach ic.env.stackSp mc)) ic cs

abbrev Rel := RelWith PlainK
abbrev RelFacts := RelWith (withFacts PlainK)

def AllocationReady (ctx : LowerCtx) (x : Input) (ms : MonoState) : Prop :=
  ∀ code env k mc, ms = .running code env k mc →
    ∀ n ∈ ctx.cert.nodes.toList, n.srcCode = code →
      ∀ site, nodeSite? ctx n = some site →
        ∀ d, n.callDepth? = some d → mc.sp = x.initStackSp + UInt64.ofNat (4096 * d)

def SimulationWith (K : KontSpec) (ctx : LowerCtx) (n : LowerNode) : Prop :=
  ∀ ks x ms ic cs, RelWith K ctx n ks x ms ic cs → AllocationReady ctx x ms →
    (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
      ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧
        CursorObsEq { x with privateRegion := fun _ => False } y z) ∧
    (∀ code env k mc, MonoStep ctx.source ctx.rodata ms (.running code env k mc) →
      ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
        StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
        RelWith K ctx n' ks' x (.running code env k mc) ic' cs')

abbrev Simulation := SimulationWith PlainK
abbrev SimulationFacts := SimulationWith (withFacts PlainK)

theorem rel_of_rebased {K : KontSpec} {ctx n ks x code env k mc ic cs}
    (hr : StateRelWith K ctx n ks { x with privateRegion := fun _ => False }
      (.running code env k (rebaseMach ic.env.stackSp mc)) ic cs) :
    RelWith K ctx n ks x (.running code env k mc) ic cs := by
  refine ⟨code, env, k, mc, rfl, ?_, hr⟩
  obtain ⟨c, e, kont, mach, he, _, _, _, _, _, _, _, hh, _⟩ := hr
  cases he
  exact ⟨rfl, rfl, rfl, hh.symm⟩

theorem ordinary {ctx n}
    (hsim : NodeSimulationWith (withFacts PlainK) LowerEndToEnd.EmptyPrivate ctx n)
    (hsafe : SafeCode n.srcCode) :
    SimulationFacts ctx n := by
  intro ks x ms ic cs hr _
  obtain ⟨code, env, k, mc, hms, hc, hr⟩ := hr
  have hcode : code = n.srcCode := by
    obtain ⟨c, e, kont, mach, he, hc, _⟩ := hr
    cases he
    exact hc
  subst ms
  obtain ⟨hh, hn⟩ := hsim ks { x with privateRegion := fun _ => False } _ ic cs hr (fun _ h => h)
  constructor
  · intro y hstep
    obtain ⟨ic', z, hseg, hret, ho⟩ := hh (rebaseOutput ic.env.stackSp y)
      (step_rebase _ (hcode ▸ hsafe) hstep)
    refine ⟨ic', z, hseg, hret, ho.1, ?_, fun addr _ => ho.2.2 addr (fun h => h)⟩
    have hh := congrArg observeHost ho.2.1
    exact hh
  · intro code' env' k' mc' hstep
    obtain ⟨j, hj, n', ks', ic', cs', hnode, hseg, hr'⟩ :=
      hn code' env' k' (rebaseMach ic.env.stackSp mc') (step_rebase _ (hcode ▸ hsafe) hstep)
    have hsp : ic'.env.stackSp = ic.env.stackSp := by
      obtain ⟨c, e, kont, mach, he, _, _, _, _, _, _, _, hh, _⟩ := hr'
      cases he
      have hs := congrArg SvmMeta.stackSp hh
      exact hs
    refine ⟨j, hj, n', ks', ic', cs', hnode, hseg, ?_⟩
    apply rel_of_rebased
    rw [hsp]
    exact hr'

end Cursor
namespace Cursor
open LeanSVM LeanSVM.Compiler LowerSource LowerSemantics LowerObservation LowerCertificate
open CompileProofs LowerIRBridge LowerProofs ProgramRefinement LowerValue SBPF Proofs
open LowerStackAlloc LowerStackAlloc.Cursor


theorem negative_offset {site : Site} (h : site.off.toInt = -(align8 site.bytes : Int)) :
    signExt16 site.off + UInt64.ofNat (align8 site.bytes) = 0 := by
  rw [LowerHelperABI.signExt16_ofInt, h]
  have he (n : Nat) : UInt64.ofInt (n : Int) = UInt64.ofNat n := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.ofInt, UInt64.toNat_ofNat']
    change ((n : Int) % ((2 ^ 64 : Nat) : Int)).toNat % 2 ^ 64 = n % 2 ^ 64
    rw [← Int.natCast_emod]
    change (n % 2 ^ 64) % 2 ^ 64 = n % 2 ^ 64
    exact Nat.mod_mod _ _
  rw [UInt64.ofInt_neg, he, UInt64.add_comm, ← UInt64.sub_eq_add_neg, UInt64.sub_self]

theorem site_code {ctx n site} (h : nodeSite? ctx n = some site) :
    ∃ dst sizeAtom stateAtom bytes body, n.srcCode = .letBind dst
      (.app `LeanSVM.rawStackAlloc [sizeAtom, stateAtom]) body ∧
      allocSize? (atLoc ctx.target (computeRegFacts ctx.target) n.irLoc)
        n.varMap sizeAtom = some bytes ∧
      allocErased n.varMap stateAtom = true ∧ site.bytes = bytes.toNat := by
  unfold nodeSite? nodeSiteWithFacts? at h
  split at h
  next var fn sizeAtom stateAtom body he =>
    split at h
    next => contradiction
    next hf =>
      have hefn : fn = `LeanSVM.rawStackAlloc := by simpa using hf
      subst fn
      split at h
      next => contradiction
      next herased =>
        have he' : allocErased n.varMap stateAtom = true := by simpa using herased
        simp only [Bind.bind, Option.bind] at h
        split at h
        next => contradiction
        next bytes hsize =>
          dsimp only at h
          split at h
          next => contradiction
          next f hfun =>
            dsimp only at h
            split at h
            next => contradiction
            next b hb =>
              dsimp only at h
              split at h
              next d off rest hstmts =>
                cases h
                exact ⟨var, sizeAtom, stateAtom, bytes, body, he, hsize, he', rfl⟩
              next => contradiction
  next => contradiction

end Cursor
namespace Cursor
open LeanSVM LeanSVM.Compiler LowerSource LowerSemantics LowerObservation LowerCertificate
open CompileProofs LowerIRBridge LowerProofs ProgramRefinement LowerValue SBPF Proofs
open LowerStackAlloc LowerStackAlloc.Cursor

theorem site_tail {ctx n site dst sizeAtom stateAtom body} {ic : IRCursor} {blk : Block}
    (hcode : n.srcCode = .letBind dst
      (.app `LeanSVM.rawStackAlloc [sizeAtom, stateAtom]) body)
    (hs : nodeSite? ctx n = some site)
    (hf : n.irLoc.func? ctx.target = some ic.func) (hb : ic.bid = n.irLoc.blockId)
    (hblk : findBlock? ic.func.blocks.toList ic.bid = some blk)
    (hstmts : ic.stmts = blk.stmts.toList.drop n.irLoc.stmtIdx) :
    ∃ rest, ic.stmts = .stackAddr site.dst site.off :: rest ∧
      rest = blk.stmts.toList.drop (n.irLoc.stmtIdx + 1) := by
  obtain ⟨_, _, _, bytes, _, hc, hsize, herased, _⟩ := site_code hs
  cases hcode.symm.trans hc
  unfold nodeSite? nodeSiteWithFacts? at hs
  simp only [hcode, bne_self_eq_false, Bool.false_eq_true, ite_false,
    herased, Bool.not_true, hsize, hf, Bind.bind, Option.bind] at hs
  rw [← hb, hblk] at hs
  dsimp only at hs
  cases ht : blk.stmts.toList.drop n.irLoc.stmtIdx with
  | nil => simp [ht] at hs
  | cons stmt rest =>
    cases stmt
    all_goals simp only [ht] at hs
    all_goals try contradiction
    next d off =>
      cases hs
      refine ⟨rest, hstmts.trans ht, ?_⟩
      rw [List.drop_add_one_eq_tail_drop, ht]
      rfl

def checkAlloc (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkStackAllocNode ctx n && n.callDepth?.isSome

theorem allocation {ctx n} (hn : n ∈ ctx.cert.nodes.toList)
    (h : checkAlloc ctx n = true) : SimulationFacts ctx n := by
  obtain ⟨hcheck, hdepth⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨dst, fn, args, body, j, site, f, s, hcode, hsucc, hsite, hfunc, hnode,
    hl, hfn, hdecl, hoff, hbody, hpres⟩ := checkStackAllocNode_sound hcheck
  obtain ⟨dst', sizeAtom, stateAtom, bytes, body', hcode', hsize, herased, hbytes⟩ := site_code hsite
  cases hcode.symm.trans hcode'
  obtain ⟨hloc, hflow, hjps, hjprot, hout, hresult, hvars⟩ := hpres
  have hinst : checkStackAlloc f site (.stackAddr site.dst site.off) = true := by
    simp [checkStackAlloc, hl]
  intro ks x ms ic cs hr hready
  obtain ⟨code, env, k, mc, hms, hcursor, hr⟩ := hr
  obtain ⟨c, e, kont, mach, he, hc, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩,
    hm, hh, hsp, hro, hv, hj⟩ := hr
  cases he
  have hhere : FactsHold (atLoc ctx.target (computeRegFacts ctx.target) n.irLoc) ic.st :=
    cursor_atLoc (hk.2 ic List.mem_cons_self) hf hb hblk hstmts
  have hargs : evalAtoms env [sizeAtom, stateAtom] =
      some [.scalar (UInt64.ofNat site.bytes), .erased] := by
    rw [hbytes, UInt64.ofNat_toNat]
    exact allocArgs_evalAtoms hsize herased hhere hv
  have hff : f = ic.func := Option.some.inj (hfunc.symm.trans hf)
  subst f
  obtain ⟨rest, htail, hrest⟩ := site_tail hcode hsite hf hb hblk hstmts
  obtain ⟨d, hd'⟩ := Option.isSome_iff_exists.mp hdepth
  have hfront : Frontier site mc ic.st := by
    unfold Frontier
    rw [UInt64.add_assoc, negative_offset hoff, UInt64.add_zero]
    rw [hready code env k mc hms n hn hc.symm site hsite d hd', hsp, hd d hd']
  let cursor := AllocationCursor.mk mc.sp mc.host.stackSp ic.env.stackSp
  have hop := stackAlloc_simulationABI hinst ctx.rodata cursor mc ic ⟨hcursor, hfront⟩
  dsimp only at hop
  let ptr := ic.st.stackPtr + signExt16 site.off
  let ic' : IRCursor := { ic with stmts := rest, st := ic.st.setVReg site.dst ptr }
  have hseg : IRSegs ctx.target ic ic' := .single (.plain htail rfl hop.1)
  subst ms
  rw [hc, hcode]
  refine ⟨?_, ?_⟩
  · intro y hs
    cases hs
  · intro code' env' k' mc' hs
    cases hs with
    | letVal heval =>
      rename_i val
      have heval' : RhsOut.val (okVal (.scalar ptr))
          { mc with sp := ptr, host := { mc.host with stackSp := ptr } } =
            RhsOut.val val mc' := by
        simp only [evalRhs, hargs, hdecl] at heval
        change evalMemPrim ctx.rodata `LeanSVM.rawStackAlloc
          [.scalar (UInt64.ofNat site.bytes), .erased] mc = _ at heval
        exact hop.2.1.symm.trans heval
      cases heval'
      refine ⟨j, by simp [hsucc], s, ks, ic', cs, hnode, StackSegs.of_segs hseg cs, ?_⟩
      apply rel_of_rebased
      refine ⟨body, _, k, _, rfl, hbody.symm, ⟨hflow.move hk.1 hseg, StackSegs_preserves_facts
          (compute_checked ctx.target) (StackSegs.of_segs hseg cs) hk.2⟩, hflow.depth hd,
        ?_, ?_, ⟨blk, hblk, ?_⟩, hm, ?_, hsp, hro, ?_, ?_⟩
      · simpa [hloc, IRLoc.func?, ic'] using hf
      · simpa [hloc, ic'] using hb
      · simpa [hloc, ic'] using hrest
      · exact hh
      · intro p hp
        by_cases heq : p.1 = dst
        · have hrep := hvars p hp
          simp only [heq, ite_true] at hrep
          refine ⟨okVal (.scalar ptr), by simp [MonoEnv.bind, heq], ?_⟩
          simp [hrep, okVal, VarRep.Matches, VarRep.MatchesList, ic', IRState.setVReg]
        · have hsave := hvars p hp
          simp only [heq, ite_false] at hsave
          obtain ⟨v, he, hm⟩ := hv p hsave.1
          exact ⟨v, by simpa [MonoEnv.bind, heq] using he,
            matches_write _ _ _ _ _ hsave.2 hm⟩
      · exact jp_write hjprot (jp_subset hjps hj) ptr
    | letCall heval =>
      simp only [evalRhs, hargs, hdecl] at heval
      change evalMemPrim ctx.rodata `LeanSVM.rawStackAlloc
        [.scalar (UInt64.ofNat site.bytes), .erased] mc = _ at heval
      rw [source_allocation] at heval
      contradiction

end Cursor
namespace Cursor
open LeanSVM LeanSVM.Compiler LowerSource LowerSemantics LowerObservation LowerCertificate
open CompileProofs LowerIRBridge LowerProofs ProgramRefinement LowerValue SBPF Proofs
open LowerStackAlloc LowerStackAlloc.Cursor

def TerminalWith (K : KontSpec) (ctx : LowerCtx) (n : LowerNode) : Prop :=
  ∀ ks x ms ic cs, RelWith K ctx n ks x ms ic cs → ∀ y,
    MonoStepStar ctx.source ctx.rodata ms (.halted y) →
      ∃ ic' z, IRSegs ctx.target (bottom ic cs) ic' ∧
        ic'.Ret z.retCode z.finalMem z.finalHost ∧ CursorObsEq { x with privateRegion := fun _ => False } y z

abbrev Terminal := TerminalWith PlainK
abbrev TerminalFacts := TerminalWith (withFacts PlainK)

theorem halt_nil {K : KontSpec} (hempty : EmptyOK K) {ctx n ks x ms ic cs y}
    (hr : RelWith K ctx n ks x ms ic cs)
    (hs : MonoStep ctx.source ctx.rodata ms (.halted y)) : ks = [] ∧ cs = [] := by
  obtain ⟨code, env, k, mc, hms, _, hr⟩ := hr
  obtain ⟨c, e, kont, mach, he, _, hk, _⟩ := hr
  cases he
  subst ms
  cases hs
  exact hempty hk

theorem star {K : KontSpec} (hempty : EmptyOK K) (ctx : LowerCtx)
    (hsim : ∀ n ∈ ctx.cert.nodes.toList, SimulationWith K ctx n ∨ TerminalWith K ctx n) :
    ∀ {ms t}, MonoStepStar ctx.source ctx.rodata ms t →
      ∀ y, t = .halted y → ∀ n ks x ic cs,
        n ∈ ctx.cert.nodes.toList → RelWith K ctx n ks x ms ic cs →
        StackGood ctx.target (ic :: cs) →
        (∀ s, MonoStepStar ctx.source ctx.rodata ms s → AllocationReady ctx x s) →
        ∃ ic' z, IRSegs ctx.target (bottom ic cs) ic' ∧
          ic'.Ret z.retCode z.finalMem z.finalHost ∧ CursorObsEq { x with privateRegion := fun _ => False } y z := by
  intro ms t hstar
  induction hstar with
  | refl s =>
    intro y he n ks x ic cs hn hr _ _
    obtain ⟨code, env, k, mc, hms, _⟩ := hr
    rw [hms] at he
    cases he
  | @step a b c hs hrest ih =>
    intro y he n ks x ic cs hn hr hg hinv
    rcases hsim n hn with hsim | hterm
    · have hnSim := hsim ks x a ic cs hr (hinv a (.refl _))
      cases b with
      | halted o =>
        have ho : o = y := by
          cases hrest with
          | refl => injection he
          | step h _ => cases h
        subst o
        obtain ⟨_, hcs⟩ := halt_nil hempty hr hs
        subst cs
        exact hnSim.1 y hs
      | trapped =>
        cases hrest with
        | refl => cases he
        | step h _ => cases h
      | running code env k mc =>
        obtain ⟨j, _, n', ks', ic', cs', hn', hseg, hr'⟩ := hnSim.2 code env k mc hs
        have hmem : n' ∈ ctx.cert.nodes.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hn')
        obtain ⟨hg', hbot⟩ := hseg.good_bottom hg
        obtain ⟨last, z, hrun, hret, ho⟩ := ih y he n' ks' x ic' cs' hmem hr' hg'
          (fun s h => hinv s (.step hs h))
        exact ⟨last, z, (hbot ic cs ic' cs' rfl rfl).trans hrun, hret, ho⟩
    · subst c
      exact hterm ks x a ic cs hr y (.step hs hrest)

theorem relWith_of_exact {K : KontSpec} {ctx n ks x ms ic cs}
    (hr : StateRelWith K ctx n ks { x with privateRegion := fun _ => False } ms ic cs) :
    RelWith K ctx n ks x ms ic cs := by
  obtain ⟨code, env, k, mc, hms, hrest⟩ := hr
  have hr : StateRelWith K ctx n ks { x with privateRegion := fun _ => False }
      (.running code env k mc) ic cs := ⟨code, env, k, mc, rfl, hrest⟩
  obtain ⟨hc, hk, hd, hf, hb, hblk, hm, hh, hsp, hro, hv, hj⟩ := hrest
  have he : rebaseMach ic.env.stackSp mc = mc := by
    unfold rebaseMach
    rw [hh]
  subst ms
  apply rel_of_rebased
  rw [he]
  exact hr

theorem rel_of_exact {ctx n ks x ms ic cs}
    (hr : StateRel ctx n ks { x with privateRegion := fun _ => False } ms ic cs) :
    Rel ctx n ks x ms ic cs := relWith_of_exact hr

theorem relFacts_of_exact {ctx n ks x ms ic cs}
    (hr : StateRelWith (withFacts PlainK) ctx n ks { x with privateRegion := fun _ => False } ms ic cs) :
    RelFacts ctx n ks x ms ic cs := relWith_of_exact hr

theorem composeWith {K : KontSpec} (hempty : EmptyOK K) (ctx : LowerCtx) (he : EntryRelWith K ctx)
    (hsim : ∀ n ∈ ctx.cert.nodes.toList, SimulationWith K ctx n ∨ TerminalWith K ctx n)
    (x : Input)
    (hinv : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      AllocationReady ctx x s) :
    LowerScratchObs.LowerRefinesCursorAt LowerScratchObs.EmptyPrivate ctx.source ctx.rodata ctx.target x := by
  intro y hy
  unfold MonoHalts at hy
  generalize hinit : MonoState.init ctx.source x = s at hy hinv
  cases s with
  | halted o =>
    unfold MonoState.init at hinit
    split at hinit
    · split at hinit
      all_goals cases hinit
    · cases hinit
  | trapped =>
    cases hy with
    | step h _ => cases h
  | running code env k mc =>
    obtain ⟨blk, hb, n, hn, hr⟩ := he { x with privateRegion := fun _ => False } code env k mc hinit
    have hm : n ∈ ctx.cert.nodes.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hn)
    obtain ⟨last, z, hrun, hret, ho⟩ := star hempty ctx hsim hy y rfl n [] x _ [] hm
      (relWith_of_exact hr) True.intro hinv
    refine ⟨z, irRun_to_halts ⟨blk, hb, last, hrun, hret⟩, ho.1, ho.2.1, ?_⟩
    intro a _
    exact ho.2.2 a (fun h => h)

abbrev compose := composeWith (K := PlainK) plain_empty
abbrev composeFacts := composeWith (K := withFacts PlainK) (withFacts_empty plain_empty)

end Cursor
namespace Cursor
open LeanSVM LeanSVM.Compiler LowerSource LowerSemantics LowerObservation LowerCertificate
open CompileProofs LowerIRBridge LowerProofs ProgramRefinement LowerValue SBPF Proofs
open LowerStackAlloc LowerStackAlloc.Cursor

def checkFoldedReturn (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.srcCode, n.irLoc.func? ctx.target with
  | .letBind addr (.app `UInt64.add [p, .lit (.uint64 offset)])
      (.letBind loaded (.app `LeanSVM.rawLoadU64 [.var arg, .erased])
        (.letBind out (.proj 0 result) (.ret returned))), some f =>
    match findBlock? f.blocks.toList n.irLoc.blockId with
    | none => false
    | some b => match b.stmts.toList.drop n.irLoc.stmtIdx, b.term with
      | [.load .b8 rd base off], .ret r =>
        decide (arg = addr ∧ result = loaded ∧ returned = out ∧ r = rd ∧
          offset = signExt16 off ∧ ValueRel n.varMap p (.reg base) ∧
          findDecl ctx.source `UInt64.add = none ∧
          findDecl ctx.source `LeanSVM.rawLoadU64 = none ∧
          n.kont = .direct none ∧ n.callDepth? = some 0)
      | _, _ => false
  | _, _ => false

theorem foldedReturn_sound {ctx n} (h : checkFoldedReturn ctx n = true) : TerminalFacts ctx n := by
  unfold checkFoldedReturn at h
  split at h
  next addr p offset loaded arg out result returned f hcode hf =>
    split at h
    next => contradiction
    next b hblk =>
      split at h
      next rd base off r hstmts hterm =>
        simp only [decide_eq_true_eq] at h
        obtain ⟨rfl, rfl, rfl, rfl, hoff, hp, hadd, hload, hkont, hdepth⟩ := h
        intro ks x ms ic cs hr y hy
        obtain ⟨code, env, k, mc, hms, hcursor, hr⟩ := hr
        obtain ⟨c, e, kont, mach, he, hc, hk, hd, hf', hb, ⟨blk, hblk', hss⟩,
          hm, hh, hsp, hro, hv, hj⟩ := hr
        cases he
        have hks : ks = [] := List.length_eq_zero_iff.mp (hd 0 hdepth)
        subst ks
        have hk := hk.1
        change KontRel _ _ _ n.kont _ _ _ at hk
        rw [hkont] at hk
        cases hk with
        | nil =>
          have hfunc : f = ic.func := Option.some.inj (hf.symm.trans hf')
          subst f
          rw [← hb] at hblk
          have hb' : b = blk := Option.some.inj (hblk.symm.trans hblk')
          subst b
          obtain ⟨v, heval, hmatch⟩ := value_sound hv hp
          cases v
          all_goals try contradiction
          next ptr =>
            have hptr : ic.st.vregs base = ptr := hmatch
            have hmem : mc.mem = ic.st.mem := funext (fun a => hm a (fun h => h))
            let value := loadBytes mc.mem (ptr + offset) .b8
            have hsource : MonoStepStar ctx.source ctx.rodata ms
                (.halted ⟨value, mc.mem, mc.host⟩) := by
              rw [hms, hc, hcode]
              refine .step (.letVal (x := .scalar (ptr + offset)) (mc' := mc) ?_) ?_
              · have ha : evalAtoms env [p, .lit (.uint64 offset)] =
                    some [.scalar ptr, .scalar offset] := by
                  simp only [evalAtoms]
                  rw [heval]
                  rfl
                simp only [evalRhs, ha, hadd]
                change RhsOut.val (.scalar ((ptr + offset) &&& 18446744073709551615)) mc = _
                rw [LowerScalar.and_ones]
              refine .step (.letVal (x := okVal (.scalar value)) (mc' := mc) ?_) ?_
              · simp only [evalRhs, evalAtoms, evalAtom, MonoEnv.bind, hload, ↓reduceIte]
                rfl
              refine .step (.letVal (x := .scalar value) (mc' := mc) ?_) ?_
              · simp [evalRhs, MonoEnv.bind, okVal]
              exact .step (.retTop (by simp [MonoEnv.bind, entryCode])) (.refl _)
            have hy' := monoStepStar_deterministic_halted hy hsource
            subst y
            let ic' : IRCursor := { ic with stmts := [], st := ic.st.setVReg r value }
            have hseg : IRSegs ctx.target ic ic' := by
              apply IRSegs.single
              apply IRStep.plain (hss.trans hstmts) rfl
              simp only [evalIRStmt, hptr, ← hoff, ← hmem]
              rfl
            refine ⟨ic', ⟨value, ic.st.mem, ic.env⟩, hseg, ?_, rfl, ?_, ?_⟩
            · refine ⟨rfl, blk, hblk', ?_, rfl, rfl⟩
              simp [hterm, evalIRTerm, ic', IRState.setVReg]
            · have h := congrArg observeHost hh
              exact h.symm
            · intro a _
              exact congrFun hmem a
      next => contradiction
  next => contradiction

end Cursor
namespace Cursor
open LeanSVM LeanSVM.Compiler LowerSource LowerSemantics LowerObservation LowerCertificate
open CompileProofs LowerIRBridge LowerProofs ProgramRefinement LowerValue SBPF Proofs
open LowerStackAlloc LowerStackAlloc.Cursor

def checkNodeOrdinary (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkAlloc ctx n || (decide (SafeCode n.srcCode) && LowerEndToEnd.validateLowerNode ctx n) ||
    checkFoldedReturn ctx n

theorem ordinaryNode_sound {ctx n} (hn : n ∈ ctx.cert.nodes.toList) (h : checkNodeOrdinary ctx n = true) :
    SimulationFacts ctx n ∨ TerminalFacts ctx n := by
  obtain ha | hf := Bool.or_eq_true_iff.mp h
  · obtain ha | ho := Bool.or_eq_true_iff.mp ha
    · exact Or.inl (allocation hn ha)
    · obtain ⟨hsafe, hold⟩ := Bool.and_eq_true_iff.mp ho
      exact Or.inl (ordinary (lift_simulation (compute_checked ctx.target)
        (LowerEndToEnd.validateLowerNode_sound ctx n hold)) (of_decide_eq_true hsafe))
  · exact Or.inr (foldedReturn_sound hf)

def checkNode (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkNodeOrdinary ctx n || LowerValue.checkReuse ctx n ||
    (decide (SafeCode n.srcCode) && LowerScalar.checkScalarFacts ctx n)

theorem checkNode_sound {ctx n} (hn : n ∈ ctx.cert.nodes.toList) (h : checkNode ctx n = true) :
    SimulationFacts ctx n ∨ TerminalFacts ctx n := by
  obtain ho | hf := Bool.or_eq_true_iff.mp h
  · have h := ho
    obtain ho | hr := Bool.or_eq_true_iff.mp h
    · exact ordinaryNode_sound hn ho
    · apply Or.inl
      apply ordinary (reuse_simulation (K := PlainK) (fun hloc hflow hk => ?_) hr)
      · simp only [checkReuse] at hr
        split at hr
        next dst atom body j hcode _ => simp [hcode, SafeCode, SafeRhs]
        next => simp at hr
      · simpa only [PlainK, hflow.1] using hk
  · obtain ⟨hsafe, hf⟩ := Bool.and_eq_true_iff.mp hf
    exact Or.inl (ordinary (LowerScalar.checkScalarFacts_sound ctx n hf) (of_decide_eq_true hsafe))

def validateProgram (m : MonoProgram) (ro : MonoRodata) (p : Program) (cert : LowerCert) : Bool :=
  checkMonoProgram m && checkProgramCFG p && OptimizeProofs.certifyLoweredProg p &&
    checkRodataCert p p.rodataTables && LowerEndToEnd.checkRootBinding m ro p cert &&
    cert.nodes.toList.all (checkNode ⟨m, ro, p, cert⟩)

def ReachableFrontierAt (ctx : LowerCtx) (x : Input) : Prop :=
  ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s → AllocationReady ctx x s

theorem validateProgram_sound_at {m ro p cert x}
    (h : validateProgram m ro p cert = true)
    (hr : ReachableFrontierAt ⟨m, ro, p, cert⟩ x) :
    LowerScratchObs.LowerRefinesCursorAt LowerScratchObs.EmptyPrivate m ro p x := by
  simp only [validateProgram, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hroot⟩, hnodes⟩ := h
  apply composeFacts ⟨m, ro, p, cert⟩
    (lift_entry (compute_checked p) (LowerEndToEnd.checkRootBinding_sound m ro p cert hroot)) ?_ x hr
  intro n hn
  exact checkNode_sound hn (hnodes n hn)

end Cursor

/-- The observation policy selects either the unchanged exact ABI gate or the cursor-aware gate. -/
def checkABICore (ctx : LowerCtx) (n : LowerNode)
    (policy : ObservationPolicy := .exactHost) : Bool :=
  match policy with
  | .allocationCursor => Cursor.checkNode ctx n
  | .exactHost =>
    match n.rule with
    | .val => checkValueABI ctx n
    | .layout => (LowerBoolMaterialize.checkBoolCtorMaterialize ctx n && checkActionABI ctx n) ||
        ((LayoutLift.checkLayoutLocal ctx n && checkActionABI ctx n) ||
        (checkBaseABI ctx n && checkLayoutABI ctx n))
    | .scalar => ScalarLift.check ctx n
    | .mem => MemoryLift.check ctx n
    | .helperCall => checkScalarizedOkResume ctx n || (checkSuspendedCall ctx n ||
        (checkBaseABI ctx n && (checkScalarHelperCallABI ctx n || checkFallibleCall ctx n)))
    | .helperRet => checkScalarReturnLift ctx n || (checkBaseABI ctx n && checkHelperReturnABI ctx n)
    | .argPack => checkBaseABI ctx n && checkArgPack ctx n
    | .fallibleRet => checkScalarizedOkReturn ctx n || (checkBaseABI ctx n && checkFallibleReturn ctx n)
    | .ret => checkBaseABI ctx n && LowerReturn.checkReturn ctx n
    | .control => checkControlABI ctx n
    | .zeroFold => OrdinaryLift.Fold.checkZeroFold ctx n
    | .arithDiamond => OrdinaryLift.Arithmetic.checkArithmeticDiamond ctx n
    | .rodata => OrdinaryLift.Rodata.checkRodataGet ctx n
    | .syscall => OrdinaryLift.Effects.check ctx n
    | .inline => InlineLift.checkInline ctx n || InlineLift.checkTailCall ctx n ||
        InlineLift.checkInlineRet ctx n
    | _ => false

theorem checkABICore_sound (ctx : LowerCtx) (n : LowerNode)
    (hkind : checkFunctionKinds ctx.target = true) (hn : n ∈ ctx.cert.nodes.toList)
    (h : checkABICore ctx n = true) : NodeSimulationABI ctx n := by
  cases hr : n.rule with
  | val => exact checkValueABI_sound ctx n (by simpa [checkABICore, hr] using h)
  | layout =>
    have hl : (LowerBoolMaterialize.checkBoolCtorMaterialize ctx n && checkActionABI ctx n) ||
        ((LayoutLift.checkLayoutLocal ctx n && checkActionABI ctx n) ||
          (checkBaseABI ctx n && checkLayoutABI ctx n)) = true := by
      simpa [checkABICore, hr] using h
    obtain hbool | hl := Bool.or_eq_true_iff.mp hl
    · exact BoolCtorLift.checkBoolCtorMaterialize_sound ctx n (Bool.and_eq_true_iff.mp hbool)
    · obtain hlocal | hctor := Bool.or_eq_true_iff.mp hl
      · exact LayoutLift.sound ctx n (Bool.and_eq_true_iff.mp hlocal)
      · obtain ⟨hg, hc⟩ := Bool.and_eq_true_iff.mp hctor
        exact base_simulation hg (scratch_simulation (checkLayoutABI_sound ctx n hc))
  | scalar => exact ScalarLift.check_sound ctx n (by simpa [checkABICore, hr] using h)
  | mem => exact MemoryLift.sound ctx n (by simpa [checkABICore, hr] using h)
  | helperCall =>
    have hc : checkScalarizedOkResume ctx n || (checkSuspendedCall ctx n ||
        (checkBaseABI ctx n && (checkScalarHelperCallABI ctx n || checkFallibleCall ctx n))) = true := by
      simpa [checkABICore, hr] using h
    obtain hok | hc := Bool.or_eq_true_iff.mp hc
    · exact checkScalarizedOkResume_sound ctx n hok
    · obtain hnew | hc := Bool.or_eq_true_iff.mp hc
      · exact checkSuspendedCall_sound ctx n hnew
      · obtain ⟨hg, hc⟩ := Bool.and_eq_true_iff.mp hc
        apply base_simulation hg
        obtain hs | hf := Bool.or_eq_true_iff.mp hc
        · exact checkScalarHelperCallABI_sound ctx n hn hs
        · exact scratch_simulation (checkFallibleCall_sound ctx n hn hf)
  | helperRet =>
    have hc : checkScalarReturnLift ctx n || (checkBaseABI ctx n && checkHelperReturnABI ctx n) = true := by
      simpa [checkABICore, hr] using h
    obtain hnew | hc := Bool.or_eq_true_iff.mp hc
    · exact checkScalarReturnLift_sound ctx n hkind hnew
    · obtain ⟨hg, hc⟩ := Bool.and_eq_true_iff.mp hc
      exact base_simulation hg (checkHelperReturnABI_sound ctx n hkind hc)
  | argPack =>
    have hc : checkBaseABI ctx n && checkArgPack ctx n = true := by
      simpa [checkABICore, hr] using h
    obtain ⟨hg, hc⟩ := Bool.and_eq_true_iff.mp hc
    exact base_simulation hg (scratch_simulation (checkArgPack_sound ctx n hn hc))
  | fallibleRet =>
    have hc : checkScalarizedOkReturn ctx n || (checkBaseABI ctx n && checkFallibleReturn ctx n) = true := by
      simpa [checkABICore, hr] using h
    obtain hok | hc := Bool.or_eq_true_iff.mp hc
    · exact checkScalarizedOkReturn_sound ctx n hok
    · obtain ⟨hg, hc⟩ := Bool.and_eq_true_iff.mp hc
      exact base_simulation hg (scratch_simulation (checkFallibleReturn_sound ctx n hc))
  | ret =>
    have hc : checkBaseABI ctx n && LowerReturn.checkReturn ctx n = true := by
      simpa [checkABICore, hr] using h
    obtain ⟨hg, hc⟩ := Bool.and_eq_true_iff.mp hc
    exact base_simulation hg (checkReturnABI_sound ctx n hc)
  | control => exact checkControlABI_sound ctx n (by simpa [checkABICore, hr] using h)
  | zeroFold =>
    exact ordinary_simulation (OrdinaryLift.Fold.checkZeroFold_sound ctx n
      (by simpa [checkABICore, hr] using h))
  | arithDiamond =>
    exact ordinary_simulation (OrdinaryLift.Arithmetic.checkArithmeticDiamond_sound ctx n
      (by simpa [checkABICore, hr] using h))
  | rodata =>
    exact ordinary_simulation (OrdinaryLift.Rodata.checkRodataGet_sound ctx n
      (by simpa [checkABICore, hr] using h))
  | syscall =>
    exact ordinary_simulation (OrdinaryLift.Effects.sound ctx n
      (by simpa [checkABICore, hr] using h))
  | inline =>
    have hc : (InlineLift.checkInline ctx n || InlineLift.checkTailCall ctx n) ||
        InlineLift.checkInlineRet ctx n = true := by simpa [checkABICore, hr] using h
    obtain hentry | hret := Bool.or_eq_true_iff.mp hc
    · obtain hi | ht := Bool.or_eq_true_iff.mp hentry
      · exact InlineLift.checkInline_sound ctx n hi
      · exact InlineLift.checkInlineLoopBackEdge_sound ctx n ht
    · exact InlineLift.checkInlineLoopExit_sound ctx n hkind hret
  | _ => simp [checkABICore, hr] at h

/-- The ABI continuation includes facts about the actual operational stack. -/
abbrev certifiedK := withFacts abiK

def checkABICoreFacts (ctx : LowerCtx) (n : LowerNode)
    (policy : ObservationPolicy := .exactHost) : Bool :=
  match policy with
  | .allocationCursor => Cursor.checkNode ctx n
  | .exactHost => (checkABICore ctx n || LowerValue.checkReuse ctx n || ScalarLift.checkFacts ctx n) ||
      (checkScalarizedOkReturn ctx n (atLoc ctx.target (computeRegFacts ctx.target) n.irLoc) ||
        InlineLift.checkBoolJoinedStepReturn ctx n (atLoc ctx.target (computeRegFacts ctx.target) n.irLoc))

theorem checkABICoreFacts_sound (ctx : LowerCtx) (n : LowerNode)
    (hkind : checkFunctionKinds ctx.target = true) (hn : n ∈ ctx.cert.nodes.toList)
    (h : checkABICoreFacts ctx n = true) :
    NodeSimulationWith certifiedK (ABIInvariant ctx) ctx n := by
  obtain hold | hret := Bool.or_eq_true_iff.mp h
  ·
    obtain ho | hf := Bool.or_eq_true_iff.mp hold
    · obtain ho | hr := Bool.or_eq_true_iff.mp ho
      · exact lift_simulation (compute_checked ctx.target) (checkABICore_sound ctx n hkind hn ho)
      · apply reuse_simulation (K := abiK) (fun hloc hflow hk => ?_) hr
        simpa only [abiK, abiScopedK, hloc, hflow.1] using hk
    · exact ScalarLift.checkFacts_sound ctx n hf
  · obtain hs | hb := Bool.or_eq_true_iff.mp hret
    · exact checkScalarizedOkReturnFacts_sound ctx n hs
    · exact InlineLift.checkBoolJoinedStepReturnFacts_sound ctx n hb

/-- Exact ABI simulations also satisfy cursor observations when no call reserves private words. -/
def checkNoScratch (ctx : LowerCtx) : Bool :=
  ctx.cert.nodes.toList.all fun n =>
    match callSyntax? ctx n, siteMode? ctx n with
    | some call, some mode => decide (reservedOffsets call mode = [])
    | _, _ => true

theorem checkNoScratch_sound {ctx : LowerCtx} (h : checkNoScratch ctx = true) (x : Input)
    (ms : MonoState) : ABIScratch ctx x ms := by
  intro code env k mc _ n hn _ _ call mode hc hm _ off hoff
  have he := List.all_eq_true.mp h n hn
  simp only [hc, hm, decide_eq_true_eq] at he
  rw [he] at hoff
  contradiction

/-- Preserve the legacy validator and additionally accept the proven ABI core. -/
def validateLowerProgramABI (m : MonoProgram) (ro : MonoRodata) (p : Program)
    (cert : LowerCert) (policy : ObservationPolicy := .exactHost) : Bool :=
  checkRegFacts p (computeRegFacts p) && match policy with
  | .allocationCursor => Cursor.validateProgram m ro p cert ||
      (checkNoScratch ⟨m, ro, p, cert⟩ &&
        (LowerEndToEnd.validateLowerProgram m ro p cert ||
      (checkMonoProgram m && checkProgramCFG p && OptimizeProofs.certifyLoweredProg p &&
        checkRodataCert p p.rodataTables && checkFunctionKinds p &&
        checkRootBindingABI m ro p cert && checkNodeLinksABI ⟨m, ro, p, cert⟩ &&
        cert.nodes.toList.all (fun n =>
          validateLowerNodeABI ⟨m, ro, p, cert⟩ n && checkABICoreFacts ⟨m, ro, p, cert⟩ n))))
  | .exactHost =>
    LowerEndToEnd.validateLowerProgram m ro p cert ||
      (checkMonoProgram m && checkProgramCFG p && OptimizeProofs.certifyLoweredProg p &&
        checkRodataCert p p.rodataTables && checkFunctionKinds p &&
        checkRootBindingABI m ro p cert && checkNodeLinksABI ⟨m, ro, p, cert⟩ &&
        cert.nodes.toList.all (fun n =>
          validateLowerNodeABI ⟨m, ro, p, cert⟩ n && checkABICoreFacts ⟨m, ro, p, cert⟩ n))

/-- Scratch ownership for the source states reachable from one actual runtime input. -/
def ReachableScratchAt (priv : Input → Ptr → Prop) (ctx : LowerCtx) (x : Input) : Prop :=
  ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
    ABIScratch ctx { x with privateRegion := priv x } s

/-- Scratch ownership over every runtime input. -/
def ReachableScratch (priv : Input → Ptr → Prop) (ctx : LowerCtx) : Prop :=
  ∀ x, ReachableScratchAt priv ctx x

/-- Kernel composition requires scratch ownership and source separation only at the actual input. -/
theorem validateLowerProgramABI_sound_at (m : MonoProgram) (ro : MonoRodata) (p : Program)
    (cert : LowerCert) (priv : Input → Ptr → Prop) (x : Input)
    (h : validateLowerProgramABI m ro p cert = true)
    (hscratch : ReachableScratchAt priv ⟨m, ro, p, cert⟩ x)
    (haccess : ∀ s, MonoStepStar m ro (MonoState.init m x) s →
      LowerMemory.LoadsOutsidePrivate { x with privateRegion := priv x } s) :
    LowerRefinesOutsideAt priv m ro p x := by
  intro y hsource
  obtain ⟨_, h⟩ := Bool.and_eq_true_iff.mp h
  obtain hlegacy | habi := Bool.or_eq_true_iff.mp h
  · exact lowerRefines_weaken (LowerEndToEnd.validateLowerProgram_sound m ro p cert hlegacy) priv x y hsource
  · simp only [Bool.and_eq_true, List.all_eq_true] at habi
    obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hkind⟩, hroot⟩, hlinks⟩, hnodes⟩ := habi
    have hentry := lift_entry (compute_checked p) (checkRootBindingABI_sound m ro p cert hroot)
    have hsim : ∀ n ∈ cert.nodes.toList,
        NodeSimulationWith certifiedK (ABIInvariant ⟨m, ro, p, cert⟩) ⟨m, ro, p, cert⟩ n := by
      intro n hn
      exact checkABICoreFacts_sound _ n hkind hn (hnodes n hn).2
    let xa : Input := { x with privateRegion := priv x }
    have _hgraph := checkNodeLinksABI_graph ⟨m, ro, p, cert⟩ hlinks
    obtain ⟨z, hz, ho⟩ := simulation_compose_with (withFacts_empty abi_empty) (ABIInvariant ⟨m, ro, p, cert⟩)
      ⟨m, ro, p, cert⟩ hentry hsim xa y hsource
      (fun state hs => ⟨hscratch state hs, haccess state hs⟩)
    exact ⟨z, hz, ho⟩

/-- Cursor-aware whole-program validation. Intermediate memory is exact, and every
allocation frontier is tied to actual source reachability. All other host fields remain exact. -/
theorem validateLowerProgramABI_stackAlloc_sound_at (m : MonoProgram) (ro : MonoRodata) (p : Program)
    (cert : LowerCert) (x : Input)
    (h : validateLowerProgramABI m ro p cert .allocationCursor = true)
    (hfrontier : Cursor.ReachableFrontierAt ⟨m, ro, p, cert⟩ x) :
    LowerRefinesCursorAt EmptyPrivate m ro p x := by
  obtain ⟨hf, hc⟩ := Bool.and_eq_true_iff.mp h
  obtain hcursor | hexact := Bool.or_eq_true_iff.mp hc
  · exact Cursor.validateProgram_sound_at hcursor hfrontier
  · obtain ⟨hscratch, hexact⟩ := Bool.and_eq_true_iff.mp hexact
    have hvalid : validateLowerProgramABI m ro p cert = true := Bool.and_eq_true_iff.mpr ⟨hf, hexact⟩
    intro y hy
    obtain ⟨z, hz, ho⟩ := validateLowerProgramABI_sound_at m ro p cert EmptyPrivate x hvalid
      (fun ms _ => checkNoScratch_sound hscratch _ ms)
      (fun ms _ => LowerMemory.loadsOutsidePrivate_no_private _ (fun _ h => h) ms) y hy
    exact ⟨z, hz, ho.cursor⟩

/-- Kernel composition with an explicit input-dependent lowering scratch policy. -/
theorem validateLowerProgramABI_sound (m : MonoProgram) (ro : MonoRodata) (p : Program)
    (cert : LowerCert) (priv : Input → Ptr → Prop)
    (h : validateLowerProgramABI m ro p cert = true)
    (hscratch : ReachableScratch priv ⟨m, ro, p, cert⟩)
    (haccess : ∀ x s, MonoStepStar m ro (MonoState.init m x) s →
      LowerMemory.LoadsOutsidePrivate { x with privateRegion := priv x } s) :
    LowerRefinesOutside priv m ro p := by
  intro x
  exact validateLowerProgramABI_sound_at m ro p cert priv x h (hscratch x) (haccess x)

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


/-- A dynamic branch runs while the caller-owned fallible result buffer is suspended. -/
def branchBody : MonoCode :=
  .cases 10 [(0, [], fallBody 0)] (some (fallBody 1))

def branchSource : MonoProgram :=
  ⟨`entry, [⟨`entry, [0], fallEntry⟩, ⟨`fall, [10], branchBody⟩]⟩

def branchTarget (clobber : Bool) : Program :=
  let ps := if clobber then #[4, 1] else #[4]
  let qs := if clobber then #[5, 1] else #[5]
  let args := if clobber then #[0, 0] else #[0]
  { fallIR 1 (-8) with helpers := #[{ fallHelper 1 with blocks := #[
      ⟨0, #[], #[], .brCmpImm .eq 0 0 1 args 2 args⟩,
      ⟨1, ps, #[.store .b8 1 0 4, .constImm 2 0], .ret 2⟩,
      ⟨2, qs, #[.store .b8 1 8 5, .constImm 6 1], .ret 6⟩] }] }

def branchNode : LowerNode :=
  { layoutN 1 with srcCode := branchBody, rule := .control, succs := [5, 7] }

def branchCert : LowerCert :=
  ⟨#[callN, branchNode,
      { retN 0 with
        irLoc := ⟨some "fall", 1, 0⟩
        varMap := [(11, .ctorTag 0 [.reg 4, .erased])]
        succs := List.range 8 },
      okN, errN,
      { layoutN 0 with id := 5, irLoc := ⟨some "fall", 1, 0⟩, varMap := [(10, .reg 4)] },
      { retN 1 with
        id := 6
        irLoc := ⟨some "fall", 2, 0⟩
        varMap := [(11, .ctorTag 1 [.reg 5, .erased])]
        succs := List.range 8 },
      { layoutN 1 with
        id := 7
        irLoc := ⟨some "fall", 2, 0⟩
        varMap := [(10, .reg 5)]
        succs := [6] }], 0, #[⟨`fall, "fall", 1⟩]⟩

theorem branch_fallible_program_accepted :
    validateLowerProgramABI branchSource [] (branchTarget false) branchCert = true := by decide

/-- Ordinary control validation accepts this extra parallel write, but the ABI gate rejects it. -/
theorem branch_output_pointer_mutation_rejected :
    LowerControl.checkControl ⟨branchSource, [], branchTarget true, branchCert⟩ branchNode = true ∧
    checkControlABI ⟨branchSource, [], branchTarget true, branchCert⟩ branchNode = false ∧
    validateLowerProgramABI branchSource [] (branchTarget true) branchCert = false := by decide

/-- Host results must also preserve the live hidden pointer. -/
def logBody : MonoCode :=
  .letBind 12 (.externCall "sol_log_64_" []) (fallBody 1)

def logSource : MonoProgram :=
  ⟨`entry, [⟨`entry, [0], fallEntry⟩, ⟨`fall, [10], logBody⟩]⟩

def logTarget (dst : VReg) : Program :=
  { fallIR 1 (-8) with helpers := #[{ fallHelper 1 with blocks := #[
      ⟨0, #[], #[.syscall (some dst) "sol_log_64_" #[], .store .b8 1 8 0, .constImm 2 1], .ret 2⟩] }] }

def logNode : LowerNode :=
  { layoutN 1 with srcCode := logBody, rule := .syscall, succs := [5] }

def logCert : LowerCert :=
  ⟨#[callN, logNode,
      { retN 1 with irLoc := ⟨some "fall", 0, 1⟩, succs := List.range 6 }, okN, errN,
      { layoutN 1 with id := 5, irLoc := ⟨some "fall", 0, 1⟩ }], 0, #[⟨`fall, "fall", 1⟩]⟩

theorem syscall_fallible_program_accepted :
    validateLowerProgramABI logSource [] (logTarget 3) logCert = true := by decide

theorem syscall_output_pointer_mutation_rejected :
    LowerEffects.checkSyscall ⟨logSource, [], logTarget 1, logCert⟩ logNode = true ∧
    checkABICore ⟨logSource, [], logTarget 1, logCert⟩ logNode = false ∧
    validateLowerProgramABI logSource [] (logTarget 1) logCert = false := by decide

/-- Branching inside a helper after a source-only call returns through its suspended ABI frame. -/
def inlineChoice (tag : Nat) : MonoCode :=
  .letBind 11 (.ctor tag [.var 12, .erased]) (.ret 11)

def inlineCases : MonoCode :=
  .cases 12 [(0, [], inlineChoice 0)] (some (inlineChoice 1))

def inlineFallBody : MonoCode :=
  .letBind 12 (.app `identity [.var 10]) inlineCases

def inlineFallSource : MonoProgram :=
  ⟨`entry, [⟨`entry, [0], fallEntry⟩, ⟨`fall, [10], inlineFallBody⟩,
    ⟨`identity, [20], .ret 20⟩]⟩

def inlineFallCert : LowerCert :=
  { branchCert with nodes := #[callN,
      { branchNode with srcCode := inlineFallBody, rule := .inline, succs := [8] },
      { branchCert.nodes[2]'(by decide) with succs := List.range 10 }, okN, errN,
      { branchCert.nodes[5]'(by decide) with srcCode := inlineChoice 0, varMap := [(12, .reg 4)] },
      { branchCert.nodes[6]'(by decide) with succs := List.range 10 },
      { branchCert.nodes[7]'(by decide) with srcCode := inlineChoice 1, varMap := [(12, .reg 5)] },
      { id := 8, srcCode := .ret 20, irLoc := ⟨some "fall", 0, 0⟩
        varMap := [(20, .reg 0)], jpMap := [], callDepth? := some 1
        rule := .inline, succs := [9], kont := .direct (some (9, 12)) },
      { branchNode with id := 9, srcCode := inlineCases, varMap := [(12, .reg 0)] }] }

theorem inline_branch_fallible_program_accepted :
    validateLowerProgramABI inlineFallSource [] (branchTarget false) inlineFallCert = true := by decide

/-- This branch executes before the inline frame returns to the fallible helper. -/
def suspendedInlineBody : MonoCode :=
  .cases 20 [(0, [], .ret 20)] (some (.ret 20))

def suspendedFallBody : MonoCode :=
  .letBind 12 (.app `identity [.var 10]) (inlineChoice 1)

def suspendedSource : MonoProgram :=
  ⟨`entry, [⟨`entry, [0], fallEntry⟩, ⟨`fall, [10], suspendedFallBody⟩,
    ⟨`identity, [20], suspendedInlineBody⟩]⟩

def suspendedTarget : Program :=
  { fallIR 1 (-8) with helpers := #[{ fallHelper 1 with blocks := #[
      ⟨0, #[], #[], .brCmpImm .eq 0 0 1 #[0] 1 #[0]⟩,
      ⟨1, #[4], #[.store .b8 1 8 4, .constImm 2 1], .ret 2⟩] }] }

def suspendedCert : LowerCert :=
  ⟨#[callN,
      { layoutN 1 with srcCode := suspendedFallBody, rule := .inline, succs := [5] },
      { retN 1 with
        irLoc := ⟨some "fall", 1, 0⟩
        varMap := [(11, .ctorTag 1 [.reg 4, .erased])]
        succs := List.range 8 }, okN, errN,
      { id := 5, srcCode := suspendedInlineBody, irLoc := ⟨some "fall", 0, 0⟩
        varMap := [(20, .reg 0)], jpMap := [], callDepth? := some 1
        rule := .control, succs := [6], kont := .direct (some (7, 12)) },
      { id := 6, srcCode := .ret 20, irLoc := ⟨some "fall", 1, 0⟩
        varMap := [(20, .reg 4)], jpMap := [], callDepth? := some 1
        rule := .inline, succs := [7], kont := .direct (some (7, 12)) },
      { layoutN 1 with
        id := 7
        srcCode := inlineChoice 1
        irLoc := ⟨some "fall", 1, 0⟩
        varMap := [(12, .reg 4)] }], 0, #[⟨`fall, "fall", 1⟩]⟩

theorem suspended_inline_branch_program_accepted :
    validateLowerProgramABI suspendedSource [] suspendedTarget suspendedCert = true := by decide

/-- All recursive-call, unwind, and direct-return gates run on the ABI path. -/
theorem tail_inline_nodes_abi_accepted :
    LowerInline.tailCtx.cert.nodes.toList.all (checkABICore LowerInline.tailCtx) = true := by decide

def changedInlineResume : LowerCert :=
  { suspendedCert with nodes := suspendedCert.nodes.modify 6 fun n =>
      { n with kont := .direct (some (7, 99)) } }

theorem inline_resume_mutation_rejected :
    validateLowerProgramABI suspendedSource [] suspendedTarget changedInlineResume = false := by decide

theorem zero_fold_abi_accepted :
    checkABICore LowerFold.zeroCtx LowerFold.zeroNode = true := by decide

theorem arithmetic_diamond_abi_accepted :
    checkABICore (LowerArithmetic.arithCtx LowerArithmetic.u64Div LowerArithmetic.divTarget)
      (LowerArithmetic.arithNode LowerArithmetic.u64Div) = true := by decide

theorem rodata_abi_accepted :
    checkABICore (LowerRodata.witnessCtx 0) LowerRodata.witnessNode = true := by decide

#print axioms ABIFramesWith.start
#print axioms ABIFramesScoped.empty
#print axioms action_guarded
#print axioms action_guard_check
#print axioms guarded_eval
#print axioms slice_guard
#print axioms advance_loc
#print axioms ScopedSegs.refl
#print axioms ScopedSegs.single_checked
#print axioms ScopedSegs.trans
#print axioms OrdinaryLift.Control.switch_guarded
#print axioms OrdinaryLift.Arithmetic.pre_guarded
#print axioms OrdinaryLift.Arithmetic.diamond_guarded
#print axioms OrdinaryLift.Rodata.branch_guarded
#print axioms controlZero_sound
#print axioms checkABICore_sound
#print axioms validateLowerProgramABI_sound

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerABIEndToEnd."

end LeanSVM.Compiler.LowerABIEndToEnd

#print axioms LeanSVM.Compiler.LowerABIEndToEnd.InlineLift.checkInlineLoopEntry_sound
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.InlineLift.checkInlineLoopBackEdge_sound
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.InlineLift.checkInlineLoopExit_sound
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.InlineLift.inlineLoop_preserves_suspended_caller

#print axioms LeanSVM.Compiler.LowerABIEndToEnd.InlineLift.checkJumpValue_sound

#print axioms LeanSVM.Compiler.LowerABIEndToEnd.checkScalarizedOkReturn_sound
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.checkScalarizedOkResume_sound

#print axioms LeanSVM.Compiler.LowerABIEndToEnd.OrdinaryLift.Control.checkJoinedStepCases_sound
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.InlineLift.checkJoinedStepReturn_sound

#print axioms LeanSVM.Compiler.LowerABIEndToEnd.validateLowerProgramABI_sound_at

#print axioms LeanSVM.Compiler.LowerABIEndToEnd.Cursor.allocation
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.Cursor.ordinary
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.Cursor.foldedReturn_sound
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.Cursor.composeFacts
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.validateLowerProgramABI_stackAlloc_sound_at

#print axioms LeanSVM.Compiler.LowerABIEndToEnd.OrdinaryLift.Control.checkFoldedJoinedStepCases_sound

#print axioms LeanSVM.Compiler.LowerABIEndToEnd.OrdinaryLift.Control.switchArm_sound

#print axioms LeanSVM.Compiler.LowerABIEndToEnd.OrdinaryLift.Control.checkSwitchChain_sound

#print axioms LeanSVM.Compiler.LowerABIEndToEnd.OrdinaryLift.Control.checkJp_sound

#print axioms LeanSVM.Compiler.LowerABIEndToEnd.OrdinaryLift.Control.checkJmp_sound

#print axioms LeanSVM.Compiler.LowerABIEndToEnd.ScalarLift.checkFacts_sound

#print axioms LeanSVM.Compiler.LowerABIEndToEnd.checkScalarizedOkReturnFacts_sound
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.checkNoScratch_sound

#print axioms LeanSVM.Compiler.LowerABIEndToEnd.ABIFramesScoped.transport

#print axioms LeanSVM.Compiler.LowerABIEndToEnd.ScopedInlineLift.checkInlineBody_sound

#print axioms LeanSVM.Compiler.LowerABIEndToEnd.ScopedInlineLift.checkInlineLoopEntry_sound

#print axioms LeanSVM.Compiler.LowerABIEndToEnd.ScopedInlineLift.checkDirect_sound
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.ScopedInlineLift.checkJoinedStepReturn_sound
