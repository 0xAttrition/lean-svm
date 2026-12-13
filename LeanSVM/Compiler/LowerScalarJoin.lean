import LeanSVM.Compiler.LowerABIFrames
import LeanSVM.Verify.Hygiene

/-!
Modular leaf checker and soundness proof for checked single-register scalar return joins
(`scalarJoin?`, `checkScalarJoinReturn`, `checkScalarJoinReturn_sound`, Ref #69, #70).
-/

namespace LeanSVM.Compiler.LowerScalarJoin

open LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerIRBridge
open LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerHelperABI LeanSVM.Compiler.LowerABIEndToEnd

/-- Recognize a single-register return join: at block end, `.jmp tgt #[r]` into a
    single-parameter block `tb(q)`. Excludes constants, constructor-valued Bools, extra
    statements, and multi-register joins. -/
def scalarJoin? (p : Program) (loc : IRLoc) (rep : VarRep) : Option (IRLoc × VarRep) :=
  match rep with
  | .reg r =>
    match loc.func? p with
    | some f =>
      match findBlock? f.blocks.toList loc.blockId with
      | some b =>
        if loc.stmtIdx == b.stmts.size then
          match b.term with
          | .jmp tgt args =>
            if args == #[r] then
              match findBlock? f.blocks.toList tgt with
              | some tb =>
                match tb.params.toList with
                | [q] => some (⟨loc.helperLabel?, tgt, 0⟩, .reg q)
                | _ => none
              | none => none
            else none
          | _ => none
        else none
      | none => none
    | none => none
  | _ => none

theorem scalarJoin?_spec {p : Program} {loc resumeLoc : IRLoc} {r q : VReg}
    (h : scalarJoin? p loc (.reg r) = some (resumeLoc, .reg q)) :
    ∃ f b tgt tb,
      loc.func? p = some f ∧
      findBlock? f.blocks.toList loc.blockId = some b ∧
      loc.stmtIdx = b.stmts.size ∧
      b.term = .jmp tgt #[r] ∧
      findBlock? f.blocks.toList tgt = some tb ∧
      tb.params = #[q] ∧
      resumeLoc = ⟨loc.helperLabel?, tgt, 0⟩ := by
  unfold scalarJoin? at h
  dsimp only at h
  cases hf : loc.func? p with
  | none => simp [hf] at h
  | some f =>
    simp only [hf] at h
    cases hb : findBlock? f.blocks.toList loc.blockId with
    | none => simp [hb] at h
    | some b =>
      simp only [hb] at h
      by_cases hidx : loc.stmtIdx = b.stmts.size
      · simp only [hidx, beq_self_eq_true, ↓reduceIte] at h
        cases hterm : b.term with
        | jmp tgt args =>
          simp only [hterm] at h
          by_cases hargs : args = #[r]
          · simp only [hargs, beq_self_eq_true, ↓reduceIte] at h
            cases htb : findBlock? f.blocks.toList tgt with
            | none => simp [htb] at h
            | some tb =>
              simp only [htb] at h
              cases hps : tb.params.toList with
              | nil => simp [hps] at h
              | cons q' rest =>
                cases rest with
                | cons _ _ => simp [hps] at h
                | nil =>
                  simp only [hps, Option.some.injEq, Prod.mk.injEq, VarRep.reg.injEq] at h
                  obtain ⟨hloc, hq⟩ := h
                  subst hq
                  have hparams : tb.params = #[q'] := by
                    cases tb_params : tb.params with
                    | mk xs =>
                      simp [tb_params] at hps
                      simp [hps]
                  exact ⟨f, b, tgt, tb, rfl, hb, hidx, hargs ▸ hterm, htb, hparams, hloc.symm⟩
          · simp [hargs] at h
        | _ => simp [hterm] at h
      · simp [hidx] at h

theorem scalar_match (st : IRState) (r q : VReg) (v : MonoVal)
    (h : (VarRep.reg r).Matches st v) :
    (VarRep.reg q).Matches (LowerProofs.bindBlockParams #[q] #[r] st) v := by
  cases v
  all_goals simp_all [VarRep.Matches, IRState.setVReg]

def checkScalarJoinReturnSyntax (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.rule, n.kont, n.srcCode with
  | .inline, .direct (some (j, dst)), .ret v => Id.run do
    let some t := ctx.cert.nodes[j]? | return false
    let some (.reg r) := n.varMap.lookup? v | return false
    let some (resumeLoc, .reg q) := scalarJoin? ctx.target n.irLoc (.reg r) | return false
    return decide (
      j ∈ n.succs ∧
      t.irLoc = resumeLoc ∧
      (dst, .reg q) ∈ t.varMap ∧
      (∀ p ∈ t.varMap, p.1 = dst → p.2 = .reg q) ∧
      ∀ sg ∈ (modeOf ctx n.irLoc.helperLabel?).toList, sg.out ≠ q)
  | _, _, _ => false

def checkScalarJoinReturn (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkScalarJoinReturnSyntax ctx n && pendingNotAt ctx n.kont.site n.irLoc

theorem checkScalarJoinReturn_sound (ctx : LowerCtx) (n : LowerNode)
    (h : checkScalarJoinReturn ctx n = true) :
    LowerABIEndToEnd.NodeSimulationABI ctx n := by
  unfold checkScalarJoinReturn at h
  obtain ⟨hsyn, hguard⟩ := Bool.and_eq_true_iff.mp h
  unfold checkScalarJoinReturnSyntax at hsyn
  split at hsyn
  next j dst v hrule hmode hcode =>
    dsimp only [Id.run, Bind.bind, Pure.pure] at hsyn
    split at hsyn
    all_goals try contradiction
    rename_i t ht
    split at hsyn
    all_goals try contradiction
    rename_i r hr
    split at hsyn
    all_goals try contradiction
    rename_i resumeLoc q hjoin
    obtain ⟨hj, hlocEq, _, hdst, hsafe⟩ := of_decide_eq_true hsyn
    obtain ⟨f, b, target, tb, hf0, hb0, hidx, hterm, htb, hparams, hresEq⟩ := scalarJoin?_spec hjoin
    have hloc : t.irLoc = ⟨n.irLoc.helperLabel?, target, 0⟩ := hlocEq.trans hresEq
    intro ks x ms ic cs hrel _
    obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩,
      hmem, hen, hsp, hro, hv, hjp⟩ := hrel
    have hff : ic.func = f := Option.some.inj (hf.symm.trans hf0)
    have hbb : blk = b := by
      apply Option.some.inj
      rw [hff, hb] at hblk
      exact hblk.symm.trans hb0
    subst blk
    have hstmtsEmpty : ic.stmts = [] := by
      rw [hstmts, hidx]
      exact List.drop_of_length_le (by simp)
    have hfind : findBlock? ic.func.blocks.toList target = some tb := by
      rw [hff]
      exact htb
    let out : IRCursor :=
      { ic with
        bid := target
        stmts := tb.stmts.toList
        st := LowerProofs.bindBlockParams tb.params #[r] ic.st }
    have hstep : IRStep ctx.target ic out := by
      apply IRStep.jump (c := ic) (blk := b) (tb := tb) (args := #[r]) hstmtsEmpty hblk
        (by simp [hterm, evalIRTerm]) hfind
      simp [hparams]
    have hseg : IRSegs ctx.target ic out := IRSegs.single hstep
    have hguarded : GuardedFuture ctx n.kont.site ic out :=
      GuardedFuture.single_checked hguard ⟨hf, hb, b, hblk, hstmts⟩ hstep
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
            have hne := hsafe sg (by simp [hsg])
            simp [out, LowerProofs.bindBlockParams, bindParallelVals, hparams, IRState.setVReg, hne]
          · rw [hloc]
            exact hf
          · rw [hloc]
          · rw [hloc]
            rfl
          · simpa [out, LowerProofs.bindBlockParams, bindParallelVals_mem] using hmem
          · simpa [out, LowerProofs.bindBlockParams, LowerProofs.bindParallelVals_stackPtr] using hsp
          · simpa [out, LowerProofs.bindBlockParams, bindParallelVals, IRState.setVReg, hparams] using hro
          · intro p hp
            by_cases he : p.1 = dst
            · obtain ⟨val, hval, hm⟩ := hv _ (LowerInline.lookup_mem hr)
              refine ⟨val, by simpa [MonoEnv.bind, he] using hx.symm.trans hval, ?_⟩
              rw [hdst p hp he]
              simpa only [out, hparams] using scalar_match ic.st r q val hm
            · obtain ⟨val, hval, hm⟩ := hsave p hp he
              exact ⟨val, by simpa [MonoEnv.bind, he] using hval, hm out (hguarded.2 _ (.head ht))⟩
          · rw [htjp]
            exact JpEnvRel.nil _ _ _
  next => contradiction

end LeanSVM.Compiler.LowerScalarJoin

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerScalarJoin."

#print axioms LeanSVM.Compiler.LowerScalarJoin.scalarJoin?_spec
#print axioms LeanSVM.Compiler.LowerScalarJoin.scalar_match
#print axioms LeanSVM.Compiler.LowerScalarJoin.checkScalarJoinReturn_sound
