import LeanSVM.Compiler.LowerABIInline
import LeanSVM.Compiler.LowerTailWrapper
import LeanSVM.Compiler.LowerScalarJoin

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
      ScopedInlineLift.checkInlineBody ctx n || ScopedInlineLift.checkInlineLoopEntry ctx n ||
      LowerTailWrapper.checkTailWrapper ctx n || LowerScalarJoin.checkScalarJoinReturn ctx n ||
      LowerPairJoinReturn.checkPairJoinReturn ctx n)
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
  have hinst : checkStackAllocProg ctx.target f site (.stackAddr site.dst site.off) = true := by
    simp [checkStackAllocProg, hl]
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
  have hop := stackAlloc_simulationABI_prog hinst ctx.rodata cursor mc ic ⟨hcursor, hfront⟩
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
        InlineLift.checkInlineRet ctx n || LowerTailWrapper.checkTailWrapper ctx n ||
        LowerScalarJoin.checkScalarJoinReturn ctx n ||
        LowerPairJoinReturn.checkPairJoinReturn ctx n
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
    have hc : ((((InlineLift.checkInline ctx n || InlineLift.checkTailCall ctx n) ||
        InlineLift.checkInlineRet ctx n) || LowerTailWrapper.checkTailWrapper ctx n) ||
        LowerScalarJoin.checkScalarJoinReturn ctx n) ||
        LowerPairJoinReturn.checkPairJoinReturn ctx n = true := by
      simpa [checkABICore, hr] using h
    obtain hprev0 | hpj := Bool.or_eq_true_iff.mp hc
    · obtain hprev | hsj := Bool.or_eq_true_iff.mp hprev0
      · obtain hprev2 | htw := Bool.or_eq_true_iff.mp hprev
        · obtain hentry | hret := Bool.or_eq_true_iff.mp hprev2
          · obtain hi | ht := Bool.or_eq_true_iff.mp hentry
            · exact InlineLift.checkInline_sound ctx n hi
            · exact InlineLift.checkInlineLoopBackEdge_sound ctx n ht
          · exact InlineLift.checkInlineLoopExit_sound ctx n hkind hret
        · exact LowerTailWrapper.checkTailWrapper_sound ctx n htw
      · exact LowerScalarJoin.checkScalarJoinReturn_sound ctx n hsj
    · exact LowerPairJoinReturn.checkPairJoinReturn_sound ctx n hpj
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


end LeanSVM.Compiler.LowerABIEndToEnd
