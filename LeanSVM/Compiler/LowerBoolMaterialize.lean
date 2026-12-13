import LeanSVM.Compiler.LowerHelpers
import LeanSVM.Verify.Hygiene

/-!
Modular leaf lemmas for Bool constructor materialization and joined Bool parameter transport
(Step 98f3, Ref #69, #70).
-/

namespace LeanSVM.Compiler.LowerBoolMaterialize

open LeanSVM SBPF Compiler Proofs LowerProofs LowerIRBridge LowerSource LowerSemantics LowerCertificate
open LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerValue LeanSVM.Compiler.LowerRegFacts LeanSVM.Compiler.LowerHelpers

theorem bool_materialize_matches (r : VReg) (t : Nat) (st : IRState) (ht : t ≤ 1) :
    (VarRep.boolReg r).Matches (st.setVReg r (UInt64.ofNat t)) (.ctor t []) := by
    have ht0 : t = 0 ∨ t = 1 := by omega
    rcases ht0 with rfl | rfl
    · exact ⟨rfl, by omega, IRState.setVReg_same st r 0⟩
    · exact ⟨rfl, by omega, IRState.setVReg_same st r 1⟩

theorem bool_constImm_step (r : VReg) (t : Nat) (st : IRState) (ht : t ≤ 1)
    (rep : VarRep) (v : MonoVal) (ha : avoids r rep = true) (hm : rep.Matches st v) :
    let st' := st.setVReg r (UInt64.ofNat t)
    evalIRStmt (.constImm r (UInt64.ofNat t)) st = some st' ∧
    (VarRep.boolReg r).Matches st' (.ctor t []) ∧
    rep.Matches st' v := by
    intro st'
    refine ⟨rfl, ?_, matches_write r _ st rep v ha hm⟩
    exact ⟨rfl, ht, IRState.setVReg_same st r _⟩

theorem joined_bool_param_matches (facts : List RegFact) (rep : VarRep) (r : VReg)
    (st : IRState) (v : MonoVal)
    (hc : checkPayloadReturn true facts rep r = true)
    (hf : FactsHold facts st) (hm : rep.Matches st v) :
    (VarRep.boolReg r).Matches st v := by
    have hmode : payloadModeCompatible true rep = true := by
      cases rep
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
    have h := payloadReturn_sound (boolMode := true) hc hmode hf hm
    simpa [okResultRep] using h

theorem joined_bool_bind_params_pair (pTag pPay aTag aPay : VReg) (hne : pTag ≠ pPay)
    (facts : List RegFact) (rep : VarRep) (st : IRState) (v : MonoVal)
    (hc : checkPayloadReturn true facts rep aPay = true)
    (hf : FactsHold facts st) (hm : rep.Matches st v) :
    (VarRep.boolReg pPay).Matches (bindBlockParams #[pTag, pPay] #[aTag, aPay] st) v := by
    have _hne := hne
    have hmode : payloadModeCompatible true rep = true := by
      cases rep with
      | reg _ => rfl
      | constScalar _ => rfl
      | ctorTag _ _ => rfl
      | boolReg _ => rfl
      | constNat _ => rfl
      | erased => rfl
      | joinedStep _ _ => rfl
    have hb : (okResultRep true aPay).Matches st v :=
      payloadReturn_sound hc hmode hf hm
    have hb' : (VarRep.boolReg aPay).Matches st v := by
      simpa [okResultRep] using hb
    have hreg : (LowerProofs.bindBlockParams #[pTag, pPay] #[aTag, aPay] st).vregs pPay
        = st.vregs aPay := by
      simp [LowerProofs.bindBlockParams, LowerProofs.bindParallelVals, IRState.setVReg]
    cases v with
    | scalar w =>
      have h1 := hreg
      simpa [VarRep.Matches, h1] using hb'
    | ctor t fs =>
      have h1 := hreg
      simpa [VarRep.Matches, h1] using hb'
    | nat _ => simp [VarRep.Matches] at hb'
    | erased => simp [VarRep.Matches] at hb'

theorem bool_reg_of_isBit_matches (fs : List RegFact) (r : VReg) (st : IRState) (w : UInt64)
    (hb : RegFact.isBit r ∈ fs) (hf : FactsHold fs st) (hm : (VarRep.reg r).Matches st (.scalar w)) :
    (VarRep.boolReg r).Matches st (.scalar w) := by
  have hbit := hf _ hb
  show st.vregs r = w ∧ (w = 0 ∨ w = 1)
  have hw : w = 0 ∨ w = 1 := by
    rw [← hm]
    exact hbit
  exact ⟨hm, hw⟩

/-- A nullary Bool constructor consumes exactly its matching immediate write. -/
def checkBoolCtorMaterialize (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .layout && match n.srcCode, n.succs with
  | .letBind dst (.ctor tag []) body, [j] =>
    decide (tag ≤ 1) && match ctx.cert.nodes[j]? with
    | some s =>
      match action? ctx n s with
      | some (.imm r w) =>
        decide (w = UInt64.ofNat tag ∧ s.srcCode = body ∧ Flow n s) &&
        decide (∀ q ∈ s.jpMap, q ∈ n.jpMap) && decide (jpProtected ctx r s.jpMap) &&
        decide (∃ p ∈ s.varMap, p.1 = dst) && s.varMap.all (fun p =>
          if p.1 = dst then decide (p.2 = .boolReg r)
          else decide (p ∈ n.varMap) && avoids r p.2)
      | _ => false
    | none => false
  | _, _ => false

theorem checkBoolCtorMaterialize_sound : RuleSound checkBoolCtorMaterialize := by
  intro ctx n h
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
            simp only [evalRhs, evalAtoms] at heval
            cases heval
            obtain ⟨hf', hb', hseg⟩ := action_run ha ic blk hf hb hblk hstmts
            refine ⟨j, by simp [hsucc], s, ks, _, cs, hn, StackSegs.of_segs hseg cs, ?_⟩
            refine ⟨body, env.bind dst (.ctor tag []), k, mc, rfl, hbody.symm, hflow.move hk,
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

end LeanSVM.Compiler.LowerBoolMaterialize

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerBoolMaterialize."

#print axioms LeanSVM.Compiler.LowerBoolMaterialize.bool_materialize_matches
#print axioms LeanSVM.Compiler.LowerBoolMaterialize.bool_constImm_step
#print axioms LeanSVM.Compiler.LowerBoolMaterialize.joined_bool_param_matches
#print axioms LeanSVM.Compiler.LowerBoolMaterialize.joined_bool_bind_params_pair
#print axioms LeanSVM.Compiler.LowerBoolMaterialize.bool_reg_of_isBit_matches
