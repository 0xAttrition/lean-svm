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
    · intro p hp
      rw [hst]
      by_cases hmem : p.1 ∈ ps
      · have hzip := hvars p hp
        simp only [hmem, ↓reduceIte, decide_eq_true_eq] at hzip
        exact bindAll_zip_matches ps [okResultRep boolMode payload, .erased] _ env env' hbind hnd
          (by simp [VarRep.MatchesList, VarRep.Matches, hval]) p.1 p.2 hzip
      · have hmem' := hvars p hp
        simp only [hmem, ↓reduceIte, decide_eq_true_eq] at hmem'
        obtain ⟨v0, he, hm⟩ := hv p hmem'
        exact ⟨v0, (bindAll_not_mem ps _ env env' hbind hmem).trans he, hm⟩
    · rw [hst, bindAll_jps env ps _ env' hbind]
      exact LeanSVM.Compiler.LowerValue.jp_subset hjpsub hj
  next => contradiction

end LeanSVM.Compiler.LowerFoldedBoolArm

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerFoldedBoolArm."

#print axioms LeanSVM.Compiler.LowerFoldedBoolArm.joinedArmWith_sound
