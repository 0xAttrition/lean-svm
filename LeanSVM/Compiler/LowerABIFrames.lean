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
        | some (.ctorTag 0 [.reg _, .erased]) | some (.ctorTag 0 [.boolReg _, .erased])
        | some (.ctorTag 0 [.erased, .erased]) => true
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

/-- All callers of this label agree on an erased (unit) payload when any caller uses one. -/
def scalarizedOkErasedLabel (ctx : LowerCtx) (label : Option String) : Bool :=
  ctx.cert.nodes.toList.any fun n =>
    match n.srcCode, n.succs with
    | .letBind dst (.app _ _) _, [jc, jr] =>
      match ctx.cert.nodes[jc]?, ctx.cert.nodes[jr]? with
      | some c, some r => decide (c.irLoc.helperLabel? = label) &&
        match r.varMap.lookup? dst with
        | some (.ctorTag 0 [.erased, .erased]) => true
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
    (fr : CallFrameRel) (c : IRCursor) (depth : Nat) (boolMode : Bool)
    (erasedMode : Bool := false) : Prop :=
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
    (∀ p ∈ s.varMap, p.1 = dst →
      if erasedMode then p.2 = .ctorTag 0 [.erased, .erased]
      else ∃ r, fr.dst? = some r ∧ p.2 = .ctorTag 0 [okResultRep boolMode r, .erased]) ∧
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
      ScalarizedOkWait ctx x dst body env fr caller ks.length
        (scalarizedOkBoolLabel ctx label) (scalarizedOkErasedLabel ctx label) →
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

end LeanSVM.Compiler.LowerABIEndToEnd
