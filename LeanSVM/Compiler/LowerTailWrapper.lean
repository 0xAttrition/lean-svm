import LeanSVM.Compiler.LowerTailTaggedWait
import LeanSVM.Verify.Hygiene

/-!
Modular leaf checker and soundness proof for transparent inlined tail wrappers
(`let dst := fn args` followed by `ret dst` at the same IR cursor, Step 98f3b, Ref #69, #70).
-/

namespace LeanSVM.Compiler.LowerTailWrapper

open LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerIRBridge
open LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerInline LeanSVM.Compiler.LowerABIEndToEnd
open LeanSVM.Compiler.LowerTailTaggedWait

def tailKontMatch (nk sk : KontMode) (dst : MonoVar) : Bool :=
  match nk, sk with
  | .direct i, .loop j ds => decide (j = i ∧ dst ∈ ds)
  | .loop i ds1, .loop j ds2 => decide (j = i ∧ ds1 = ds2 ∧ dst ∈ ds2)
  | _, _ => false

def checkTailWrapper (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.srcCode, n.succs with
  | .letBind dst (.app fn args) (.ret dst'), [j] => Id.run do
    let some decl := findDecl ctx.source fn | return false
    let some s := ctx.cert.nodes[j]? | return false
    return decide (
      dst' = dst ∧ s.srcCode = decl.body ∧ s.irLoc = n.irLoc ∧ s.jpMap = [] ∧
      s.callDepth? = n.callDepth? ∧ decl.params.Nodup ∧
      (∀ p ∈ s.varMap, p.1 ∈ decl.params) ∧
      checkUnique s.varMap = true ∧ checkParams n.varMap s.varMap decl.params args = true ∧
      tailKontMatch n.kont s.kont dst = true)
  | _, _ => false

theorem tailKontMatch_sound {ctx x m ic label nk sk dst env k ks cs}
    (htk : tailKontMatch nk sk dst = true)
    (hk : ABIFramesScoped ctx x m ic label nk k ks cs) :
    ABIFramesScoped ctx x m ic label sk (.call dst (.ret dst) env :: k) ks cs := by
  cases nk with
  | direct i =>
    cases sk with
    | direct _ => simp [tailKontMatch] at htk
    | loop j ds =>
      have h := of_decide_eq_true htk
      obtain ⟨hji, hdst⟩ := h
      subst hji
      exact abiFramesScoped_tail_lift hdst hk
  | loop i ds1 =>
    cases sk with
    | direct _ => simp [tailKontMatch] at htk
    | loop j ds2 =>
      have h := of_decide_eq_true htk
      obtain ⟨hji, hds, hdst⟩ := h
      subst hji
      subst hds
      exact ABIFramesScoped.tail hdst hk

theorem checkTailWrapper_sound (ctx : LowerCtx) (n : LowerNode)
    (h : checkTailWrapper ctx n = true) : NodeSimulationABI ctx n := by
  unfold checkTailWrapper at h
  split at h
  next dst fn args j hcode hsucc =>
    dsimp only [Id.run, Bind.bind, Pure.pure] at h
    split at h
    all_goals try contradiction
    rename_i decl hdecl
    split at h
    all_goals try contradiction
    rename_i s hs
    obtain ⟨rfl, hbody, hloc, hsjp, hdep, hn, huns, hu, hp, htk⟩ := of_decide_eq_true h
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
          rw [hloc]
          exact tailKontMatch_sound htk hk
        · intro d hs
          exact hd d (hdep.symm.trans hs)
        · rw [hsjp]
          exact JpEnvRel.nil _ _ _
  next => contradiction

end LeanSVM.Compiler.LowerTailWrapper

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerTailWrapper."

#print axioms LeanSVM.Compiler.LowerTailWrapper.tailKontMatch_sound
#print axioms LeanSVM.Compiler.LowerTailWrapper.checkTailWrapper_sound
