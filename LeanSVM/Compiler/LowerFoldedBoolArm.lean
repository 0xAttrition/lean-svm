import LeanSVM.Compiler.LowerControl
import LeanSVM.Compiler.LowerHelpers
import LeanSVM.Verify.Hygiene

/-!
Modular leaf lemmas for folded joined-step arm binding with scalar or Bool payload
(Step 98f3a, Ref #69, #70).
-/

namespace LeanSVM.Compiler.LowerFoldedBoolArm

open LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerIRBridge
open LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerControl LeanSVM.Compiler.LowerHelpers

def joinedArmWith (boolMode : Bool) (ctx : LowerCtx) (n : LowerNode) (payload : VReg)
    (ps : List MonoVar) (body : MonoCode) (tgt : BlockId) : Bool :=
  listNoDup ps && decide (ps.length = 2) && n.succs.any fun i =>
    match ctx.cert.nodes[i]?, blockAt ctx n tgt with
    | some s, some tb =>
      decide (s.srcCode = body ∧ tb.params = #[]) && edgeCheck ctx n s tgt #[] &&
      decide (∀ q ∈ s.jpMap, q ∈ n.jpMap) && s.varMap.all (fun p =>
        if p.1 ∈ ps then decide (p ∈ ps.zip [okResultRep boolMode payload, .erased])
        else decide (p ∈ n.varMap))
    | _, _ => false

theorem joinedArmWith_sound {boolMode : Bool} {ctx : LowerCtx} {n : LowerNode}
    {payload : VReg} {ps : List MonoVar} {body : MonoCode} {tgt : BlockId}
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
  exact LowerControl.joinedArmWith_sound hA hrel hval hbind hT hE

/-- Transport a checked Bool payload through the actual two-parameter join. -/
theorem joined_bool_ctor_transport {facts : List LowerRegFacts.RegFact} {rep : VarRep}
    {st : IRState} {v : MonoVal} {tag : Nat} {tr payload tagReg payloadReg : VReg}
    (hne : tr ≠ payload) (hregs : tagReg ≠ payloadReg)
    (hc : checkPayloadReturn true facts rep payload = true)
    (hf : LowerRegFacts.FactsHold facts st)
    (hm : (VarRep.ctorTag tag [rep, .erased]).Matches st v) :
    (VarRep.ctorTag tag [.boolReg payloadReg, .erased]).Matches
      (bindBlockParams #[tagReg, payloadReg] #[tr, payload]
        (st.setVReg tr (if tag = 0 then 0 else 1))) v := by
  obtain ⟨a, rfl, ha⟩ := LowerControl.ctor_pair_match hm
  have hb := LowerBoolMaterialize.joined_bool_param_matches facts rep payload st a hc hf ha
  have hp : (VarRep.boolReg payload).Matches
      (st.setVReg tr (if tag = 0 then 0 else 1)) a :=
    LowerValue.matches_write tr _ st _ a (by simpa [avoids] using hne) hb
  have hid : checkPayloadReturn true [] (.boolReg payload) payload = true := by
    simp [checkPayloadReturn]
  have hout := LowerBoolMaterialize.joined_bool_bind_params_pair tagReg payloadReg tr payload
    hregs [] (.boolReg payload) _ a hid (by simp [LowerRegFacts.FactsHold]) hp
  exact ⟨rfl, hout, True.intro, True.intro⟩

/-- Non-ABI Bool joined-step return checker for `LowerEndToEnd`. -/
def checkBoolJoinedStepReturn (ctx : LowerCtx) (n : LowerNode)
    (facts : List LowerRegFacts.RegFact := []) : Bool :=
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
      ∀ p ∈ t.varMap, p.1 = dst → p.2 = rep)
  | _, _ => false

private theorem checkBoolJoinedStepReturn_sim (ctx : LowerCtx) (n : LowerNode)
    (facts : List LowerRegFacts.RegFact) (h : checkBoolJoinedStepReturn ctx n facts = true)
    (ks : List CallFrameRel) (x : Input) (ms : MonoState) (ic : IRCursor) (cs : List IRCursor)
    (hrel : StateRel ctx n ks x ms ic cs) (hf : LowerRegFacts.FactsHold facts ic.st) :
    (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
      ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧ ObsEq x y z) ∧
    (∀ code env k mc, MonoStep ctx.source ctx.rodata ms (.running code env k mc) →
      ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
        StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
        StateRel ctx n' ks' x (.running code env k mc) ic' cs') := by
  unfold checkBoolJoinedStepReturn at h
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
    obtain ⟨hpay, hdec⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hj, _, rfl, _, hne, hregs, rfl, hparams, hloc, hrep, hdst⟩ := of_decide_eq_true hdec
    obtain ⟨code, env, k, mc, hms, hc, hk, hd, hff0, hb, ⟨blk, hblk, hstmts⟩,
      hmem, hen, hsp, hro, hv, hjp⟩ := hrel
    have hff : ic.func = f := Option.some.inj (hff0.symm.trans hf0)
    have hbb : blk = b := by
      apply Option.some.inj
      rw [hff, hb] at hblk
      exact hblk.symm.trans hb0
    subst blk
    have hstmts' : ic.stmts = [.constImm tr (if tag = 0 then 0 else 1)] := hstmts.trans hss
    let mid := { ic with stmts := [], st := ic.st.setVReg tr (if tag = 0 then 0 else 1) }
    have hfirst : IRStep ctx.target ic mid := IRStep.plain hstmts' rfl rfl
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
            exact hff0
          · rw [hloc]
          · rw [hloc]
            rfl
          · simpa [out, mid, LowerProofs.bindBlockParams, bindParallelVals_mem, IRState.setVReg] using hmem
          · simpa [out, mid, LowerProofs.bindBlockParams,
              LowerProofs.bindParallelVals_stackPtr, IRState.setVReg] using hsp
          · simpa [out, mid, LowerProofs.bindBlockParams, bindParallelVals, IRState.setVReg, hparams] using hro
          · intro p hp
            by_cases he : p.1 = dst
            · obtain ⟨val, hval, hm⟩ := hv _ (LowerControl.lookup_mem hr)
              refine ⟨val, by simpa [MonoEnv.bind, he] using hx.symm.trans hval, ?_⟩
              rw [hdst p hp he, hrep]
              simpa only [out, mid, hparams] using
                joined_bool_ctor_transport hne hregs hpay hf hm
            · obtain ⟨val, hval, hm⟩ := hsave p hp he
              exact ⟨val, by simpa [MonoEnv.bind, he] using hval, hm out (.of_segs hseg)⟩
          · rw [htjp]
            exact JpEnvRel.nil _ _ _
  next => contradiction

theorem checkBoolJoinedStepReturn_sound :
    RuleSound (fun ctx n => checkBoolJoinedStepReturn ctx n []) := by
  intro ctx n h ks x ms ic cs hrel
  exact checkBoolJoinedStepReturn_sim ctx n [] h ks x ms ic cs hrel (by simp [LowerRegFacts.FactsHold])

theorem checkBoolJoinedStepReturnFacts_sound {P} (ctx : LowerCtx) (n : LowerNode)
    (h : checkBoolJoinedStepReturn ctx n
      (LowerRegFacts.atLoc ctx.target (LowerRegFacts.computeRegFacts ctx.target) n.irLoc) = true) :
    NodeSimulationWith (LowerRegFacts.withFacts PlainK) P ctx n := by
  intro ks x ms ic cs hrel _
  obtain ⟨hplain, hf⟩ := LowerRegFacts.withFacts_rel.mp hrel
  have ⟨_, _, _, _, _, _, _, _, hfunc, hbid, ⟨blk, hblk, hstmts⟩, _, _, _, _, _, _⟩ := hplain
  have hhere := LowerRegFacts.cursor_atLoc (hf ic List.mem_cons_self) hfunc hbid hblk hstmts
  obtain ⟨hh, hs⟩ := checkBoolJoinedStepReturn_sim ctx n _ h ks x ms ic cs hplain hhere
  refine ⟨hh, fun code env k mc hstep => ?_⟩
  obtain ⟨j, hj, n', ks', ic', cs', hget, hsegs, hrel'⟩ := hs code env k mc hstep
  exact ⟨j, hj, n', ks', ic', cs', hget, hsegs,
    LowerRegFacts.withFacts_rel.mpr ⟨hrel',
      LowerRegFacts.StackSegs_preserves_facts (LowerRegFacts.compute_checked ctx.target) hsegs hf⟩⟩

end LeanSVM.Compiler.LowerFoldedBoolArm

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerFoldedBoolArm."

#print axioms LeanSVM.Compiler.LowerFoldedBoolArm.joinedArmWith_sound
#print axioms LeanSVM.Compiler.LowerFoldedBoolArm.checkBoolJoinedStepReturn_sound
#print axioms LeanSVM.Compiler.LowerFoldedBoolArm.checkBoolJoinedStepReturnFacts_sound
