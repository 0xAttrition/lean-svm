import LeanSVM.Compiler.LowerPairJoinLayout
import LeanSVM.Verify.Hygiene

/-!
Modular leaf checker and soundness proof for 3-register pair-valued inline return joins
(`checkPairJoinReturn`, `checkPairJoinReturn_sound`, Ref #69, #70).
-/

namespace LeanSVM.Compiler.LowerPairJoinReturn

open LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerIRBridge
open LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerHelperABI LeanSVM.Compiler.LowerABIEndToEnd
open LeanSVM.Compiler.LowerPairJoinLayout

/-- Parsed 3-parameter join block header for pair-valued inline returns. -/
structure PairJoinHdr where
  joinBlk : BlockId
  tagParam : VReg
  val1Param : VReg
  val2Param : VReg
  deriving DecidableEq, Repr

/-- Parsed ok-arm prefix before jumping into a 3-parameter pair join block. -/
structure PairOkArm where
  tr : VReg
  a : VReg
  b : VReg
  hdr : PairJoinHdr
  deriving DecidableEq, Repr

/-- Parsed err-arm prefix before jumping into a 3-parameter pair join block. -/
structure PairErrArm where
  pad : VReg
  tr : VReg
  a : VReg
  hdr : PairJoinHdr
  deriving DecidableEq, Repr

private def parsePairJoinHdr (f : Func) (tgt : BlockId) : Option PairJoinHdr :=
  match findBlock? f.blocks.toList tgt with
  | some tb =>
    match tb.params.toList with
    | [t, x, y] =>
      if t != x && t != y && x != y then
        some ⟨tgt, t, x, y⟩
      else none
    | _ => none
  | none => none

/-- Recognize the success arm of a pair-valued inline return:
    `constImm tr 0`, `jmp tgt #[tr, a, b]` into 3-param block `tb(t, x, y)`. -/
def pairOkArm? (p : Program) (loc : IRLoc) (rep : VarRep) : Option PairOkArm :=
  match rep with
  | .ctorTag 0 [.ctorTag k [.reg a, .reg b], .erased] =>
    if k == LowerSource.pairTag then
      match loc.func? p with
      | some f =>
        match findBlock? f.blocks.toList loc.blockId with
        | some blk =>
          match blk.stmts.toList.drop loc.stmtIdx with
          | [.constImm tr imm] =>
            if imm == 0 && a != tr && b != tr then
              match blk.term with
              | .jmp tgt args =>
                if args == #[tr, a, b] then
                  match parsePairJoinHdr f tgt with
                  | some hdr => some ⟨tr, a, b, hdr⟩
                  | none => none
                else none
              | _ => none
            else none
          | _ => none
        | none => none
      | none => none
    else none
  | _ => none

/-- Recognize the error arm of a pair-valued inline return:
    `constImm pad 0`, `constImm tr 1`, `jmp tgt #[tr, a, pad]` into 3-param block `tb(t, x, y)`. -/
def pairErrArm? (p : Program) (loc : IRLoc) (rep : VarRep) : Option PairErrArm :=
  match rep with
  | .ctorTag 1 [.reg a, .erased] =>
    match loc.func? p with
    | some f =>
      match findBlock? f.blocks.toList loc.blockId with
      | some blk =>
        match blk.stmts.toList.drop loc.stmtIdx with
        | [.constImm pad imm0, .constImm tr imm1] =>
          if imm0 == 0 && imm1 == 1 && a != tr && a != pad then
            match blk.term with
            | .jmp tgt args =>
              if args == #[tr, a, pad] then
                match parsePairJoinHdr f tgt with
                | some hdr => some ⟨pad, tr, a, hdr⟩
                | none => none
              else none
            | _ => none
          else none
        | _ => none
      | none => none
    | none => none
  | _ => none

theorem parsePairJoinHdr_spec {f : Func} {tgt : BlockId} {hdr : PairJoinHdr}
    (h : parsePairJoinHdr f tgt = some hdr) :
    ∃ tb,
      hdr.joinBlk = tgt ∧
      findBlock? f.blocks.toList tgt = some tb ∧
      tb.params = #[hdr.tagParam, hdr.val1Param, hdr.val2Param] ∧
      [hdr.tagParam, hdr.val1Param, hdr.val2Param].Nodup := by
  unfold parsePairJoinHdr at h
  cases htb : findBlock? f.blocks.toList tgt with
  | none => simp [htb] at h
  | some tb =>
    simp only [htb] at h
    cases hps : tb.params.toList with
    | nil => simp [hps] at h
    | cons t r1 =>
      cases r1 with
      | nil => simp [hps] at h
      | cons x r2 =>
        cases r2 with
        | nil => simp [hps] at h
        | cons y r3 =>
          cases r3 with
          | cons _ _ => simp [hps] at h
          | nil =>
            simp only [hps] at h
            split at h
            · rename_i hcond
              simp only [Bool.and_eq_true, bne_iff_ne] at hcond
              obtain ⟨⟨htx, hty⟩, hxy⟩ := hcond
              simp only [Option.some.injEq] at h
              subst h
              have hparams : tb.params = #[t, x, y] := by
                cases tp : tb.params with
                | mk xs =>
                  simp only [tp] at hps
                  exact congrArg Array.mk hps
              exact ⟨tb, rfl, rfl, hparams, by simp [htx, hty, hxy]⟩
            · simp at h

theorem pairOkArm?_spec {p : Program} {loc : IRLoc} {rep : VarRep} {arm : PairOkArm}
    (h : pairOkArm? p loc rep = some arm) :
    rep = pairRep arm.a arm.b ∧
    arm.a ≠ arm.tr ∧ arm.b ≠ arm.tr ∧
    ∃ f blk tb,
      loc.func? p = some f ∧
      findBlock? f.blocks.toList loc.blockId = some blk ∧
      blk.stmts.toList.drop loc.stmtIdx = [.constImm arm.tr 0] ∧
      blk.term = .jmp arm.hdr.joinBlk #[arm.tr, arm.a, arm.b] ∧
      findBlock? f.blocks.toList arm.hdr.joinBlk = some tb ∧
      tb.params = #[arm.hdr.tagParam, arm.hdr.val1Param, arm.hdr.val2Param] ∧
      [arm.hdr.tagParam, arm.hdr.val1Param, arm.hdr.val2Param].Nodup := by
  unfold pairOkArm? at h
  cases rep with
  | ctorTag tag fs =>
    cases tag with
    | succ _ => simp at h
    | zero =>
      cases fs with
      | nil => simp at h
      | cons f0 r0 =>
        cases r0 with
        | nil => simp at h
        | cons f1 r1 =>
          cases r1 with
          | cons _ _ => simp at h
          | nil =>
            cases f0 with
            | ctorTag k gs =>
              cases gs with
              | nil => simp at h
              | cons g0 s0 =>
                cases s0 with
                | nil => simp at h
                | cons g1 s1 =>
                  cases s1 with
                  | cons _ _ => simp at h
                  | nil =>
                    cases g0 with
                    | reg a =>
                      cases g1 with
                      | reg b =>
                        cases f1 with
                        | erased =>
                          simp only at h
                          split at h
                          · rename_i hk
                            simp only [beq_iff_eq] at hk
                            subst hk
                            cases hf : loc.func? p with
                            | none => simp [hf] at h
                            | some f =>
                              simp only [hf] at h
                              cases hblk : findBlock? f.blocks.toList loc.blockId with
                              | none => simp [hblk] at h
                              | some blk =>
                                simp only [hblk] at h
                                cases hst : blk.stmts.toList.drop loc.stmtIdx with
                                | nil => simp [hst] at h
                                | cons s rest =>
                                  cases rest with
                                  | cons _ _ => simp [hst] at h
                                  | nil =>
                                    cases s with
                                    | constImm tr imm =>
                                      simp only [hst] at h
                                      split at h
                                      · rename_i hne
                                        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hne
                                        obtain ⟨⟨himm, ha⟩, hb⟩ := hne
                                        subst himm
                                        cases hterm : blk.term with
                                        | jmp tgt args =>
                                          simp only [hterm] at h
                                          split at h
                                          · rename_i hargs
                                            simp only [beq_iff_eq] at hargs
                                            cases hpj : parsePairJoinHdr f tgt with
                                            | none => simp [hpj] at h
                                            | some hdr =>
                                              simp only [hpj, Option.some.injEq] at h
                                              subst h
                                              obtain ⟨tb, hj, htb, htp, hnd⟩ := parsePairJoinHdr_spec hpj
                                              exact ⟨rfl, ha, hb, f, blk, tb, rfl, hblk, hst,
                                                by simpa [hj, hargs] using hterm, hj ▸ htb, htp, hnd⟩
                                          · simp at h
                                        | _ => simp [hterm] at h
                                      · simp at h
                                    | _ => simp [hst] at h
                          · simp at h
                        | _ => simp at h
                      | _ => simp at h
                    | _ => simp at h
            | _ => simp at h
  | _ => simp at h

theorem pairErrArm?_spec {p : Program} {loc : IRLoc} {rep : VarRep} {arm : PairErrArm}
    (h : pairErrArm? p loc rep = some arm) :
    rep = errRep arm.a ∧
    arm.a ≠ arm.tr ∧ arm.a ≠ arm.pad ∧
    ∃ f blk tb,
      loc.func? p = some f ∧
      findBlock? f.blocks.toList loc.blockId = some blk ∧
      blk.stmts.toList.drop loc.stmtIdx = [.constImm arm.pad 0, .constImm arm.tr 1] ∧
      blk.term = .jmp arm.hdr.joinBlk #[arm.tr, arm.a, arm.pad] ∧
      findBlock? f.blocks.toList arm.hdr.joinBlk = some tb ∧
      tb.params = #[arm.hdr.tagParam, arm.hdr.val1Param, arm.hdr.val2Param] ∧
      [arm.hdr.tagParam, arm.hdr.val1Param, arm.hdr.val2Param].Nodup := by
  unfold pairErrArm? at h
  cases rep with
  | ctorTag tag fs =>
    cases tag with
    | zero => simp at h
    | succ n =>
      cases n with
      | succ _ => simp at h
      | zero =>
        cases fs with
        | nil => simp at h
        | cons f0 r0 =>
          cases r0 with
          | nil => simp at h
          | cons f1 r1 =>
            cases r1 with
            | cons _ _ => simp at h
            | nil =>
              cases f0 with
              | reg a =>
                cases f1 with
                | erased =>
                  cases hf : loc.func? p with
                  | none => simp [hf] at h
                  | some f =>
                    simp only [hf] at h
                    cases hblk : findBlock? f.blocks.toList loc.blockId with
                    | none => simp [hblk] at h
                    | some blk =>
                      simp only [hblk] at h
                      cases hst : blk.stmts.toList.drop loc.stmtIdx with
                      | nil => simp [hst] at h
                      | cons s0 r0' =>
                        cases r0' with
                        | nil => simp [hst] at h
                        | cons s1 r1' =>
                          cases r1' with
                          | cons _ _ => simp [hst] at h
                          | nil =>
                            cases s0 with
                            | constImm pad imm0 =>
                              cases s1 with
                              | constImm tr imm1 =>
                                simp only [hst] at h
                                split at h
                                · rename_i hne
                                  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hne
                                  obtain ⟨⟨⟨himm0, himm1⟩, ha⟩, hp⟩ := hne
                                  subst himm0
                                  subst himm1
                                  cases hterm : blk.term with
                                  | jmp tgt args =>
                                    simp only [hterm] at h
                                    split at h
                                    · rename_i hargs
                                      simp only [beq_iff_eq] at hargs
                                      cases hpj : parsePairJoinHdr f tgt with
                                      | none => simp [hpj] at h
                                      | some hdr =>
                                        simp only [hpj, Option.some.injEq] at h
                                        subst h
                                        obtain ⟨tb, hj, htb, htp, hnd⟩ := parsePairJoinHdr_spec hpj
                                        exact ⟨rfl, ha, hp, f, blk, tb, rfl, hblk, hst,
                                          by simpa [hj, hargs] using hterm, hj ▸ htb, htp, hnd⟩
                                    · simp at h
                                  | _ => simp [hterm] at h
                                · simp at h
                              | _ => simp [hst] at h
                            | _ => simp [hst] at h
                | _ => simp at h
              | _ => simp at h
  | _ => simp at h

theorem pair_ok_joinedPair_match (st : IRState) (tr a b t x y : VReg) (v : MonoVal)
    (hd : [t, x, y].Nodup) (ha : a ≠ tr) (hb : b ≠ tr)
    (h : (pairRep a b).Matches st v) :
    (VarRep.joinedPair t x y).Matches
      (LowerProofs.bindBlockParams #[t, x, y] #[tr, a, b] (st.setVReg tr 0)) v := by
  obtain ⟨ht, hpair⟩ := pair_ok_match st tr a b t x y v hd ha hb h
  cases v with
  | ctor tag fields =>
    cases fields with
    | nil => simp [pairRep, VarRep.Matches, VarRep.MatchesList] at hpair
    | cons f0 r0 =>
      cases r0 with
      | nil =>
        cases f0
        all_goals simp [pairRep, VarRep.Matches, VarRep.MatchesList] at hpair
      | cons f1 r1 =>
        cases r1 with
        | cons _ _ =>
          cases f0
          all_goals
            cases f1
            all_goals simp [pairRep, VarRep.Matches, VarRep.MatchesList] at hpair
        | nil =>
          cases f0 with
          | ctor tag2 fields2 =>
            cases fields2 with
            | nil =>
              cases f1
              all_goals simp [pairRep, VarRep.Matches, VarRep.MatchesList] at hpair
            | cons g0 s0 =>
              cases s0 with
              | nil =>
                cases g0
                all_goals
                  cases f1
                  all_goals simp [pairRep, VarRep.Matches, VarRep.MatchesList] at hpair
              | cons g1 s1 =>
                cases s1 with
                | cons _ _ =>
                  cases g0
                  all_goals
                    cases g1
                    all_goals
                      cases f1
                      all_goals simp [pairRep, VarRep.Matches, VarRep.MatchesList] at hpair
                | nil =>
                  cases g0
                  all_goals
                    cases g1
                    all_goals
                      cases f1
                      all_goals simp_all [pairRep, VarRep.Matches, VarRep.MatchesList]
          | _ =>
            cases f1
            all_goals simp [pairRep, VarRep.Matches, VarRep.MatchesList] at hpair
  | _ => simp [pairRep, VarRep.Matches] at hpair

theorem pair_err_joinedPair_match (st : IRState) (pad tr a t x y : VReg) (v : MonoVal)
    (hd : [t, x, y].Nodup) (ha : a ≠ tr) (hp : a ≠ pad)
    (h : (errRep a).Matches st v) :
    (VarRep.joinedPair t x y).Matches
      (LowerProofs.bindBlockParams #[t, x, y] #[tr, a, pad] ((st.setVReg pad 0).setVReg tr 1)) v := by
  obtain ⟨ht, herr⟩ := pair_err_match st pad tr a t x y v hd ha hp h
  have hne : (1 : UInt64) ≠ 0 := by decide
  cases v with
  | ctor tag fields =>
    cases fields with
    | nil => simp [errRep, VarRep.Matches, VarRep.MatchesList] at herr
    | cons f0 r0 =>
      cases r0 with
      | nil =>
        cases f0
        all_goals simp [errRep, VarRep.Matches, VarRep.MatchesList] at herr
      | cons f1 r1 =>
        cases r1 with
        | cons _ _ =>
          cases f0
          all_goals
            cases f1
            all_goals simp [errRep, VarRep.Matches, VarRep.MatchesList] at herr
        | nil =>
          cases f0
          all_goals
            cases f1
            all_goals simp_all [errRep, VarRep.Matches, VarRep.MatchesList]
  | _ => simp [errRep, VarRep.Matches] at herr

def checkPairJoinOkSyntax (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.rule, n.kont, n.srcCode with
  | .inline, .direct (some (j, dst)), .ret v => Id.run do
    let some t := ctx.cert.nodes[j]? | return false
    let some rep := n.varMap.lookup? v | return false
    let some arm := pairOkArm? ctx.target n.irLoc rep | return false
    let want := VarRep.joinedPair arm.hdr.tagParam arm.hdr.val1Param arm.hdr.val2Param
    return decide (
      j ∈ n.succs ∧
      t.irLoc = ⟨n.irLoc.helperLabel?, arm.hdr.joinBlk, 0⟩ ∧
      (dst, want) ∈ t.varMap ∧
      (∀ p ∈ t.varMap, p.1 = dst → p.2 = want) ∧
      ∀ sg ∈ (modeOf ctx n.irLoc.helperLabel?).toList,
        sg.out ≠ arm.tr ∧ sg.out ≠ arm.hdr.tagParam ∧
        sg.out ≠ arm.hdr.val1Param ∧ sg.out ≠ arm.hdr.val2Param)
  | _, _, _ => false

def checkPairJoinOkReturn (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkPairJoinOkSyntax ctx n &&
    pendingNotAt ctx n.kont.site n.irLoc &&
    pendingNotAt ctx n.kont.site { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 1 }

def checkPairJoinErrSyntax (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.rule, n.kont, n.srcCode with
  | .inline, .direct (some (j, dst)), .ret v => Id.run do
    let some t := ctx.cert.nodes[j]? | return false
    let some rep := n.varMap.lookup? v | return false
    let some arm := pairErrArm? ctx.target n.irLoc rep | return false
    let want := VarRep.joinedPair arm.hdr.tagParam arm.hdr.val1Param arm.hdr.val2Param
    return decide (
      j ∈ n.succs ∧
      t.irLoc = ⟨n.irLoc.helperLabel?, arm.hdr.joinBlk, 0⟩ ∧
      (dst, want) ∈ t.varMap ∧
      (∀ p ∈ t.varMap, p.1 = dst → p.2 = want) ∧
      ∀ sg ∈ (modeOf ctx n.irLoc.helperLabel?).toList,
        sg.out ≠ arm.pad ∧ sg.out ≠ arm.tr ∧ sg.out ≠ arm.hdr.tagParam ∧
        sg.out ≠ arm.hdr.val1Param ∧ sg.out ≠ arm.hdr.val2Param)
  | _, _, _ => false

def checkPairJoinErrReturn (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkPairJoinErrSyntax ctx n &&
    pendingNotAt ctx n.kont.site n.irLoc &&
    pendingNotAt ctx n.kont.site { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 1 } &&
    pendingNotAt ctx n.kont.site { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 2 }

def checkPairJoinReturn (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkPairJoinOkReturn ctx n || checkPairJoinErrReturn ctx n

theorem checkPairJoinOkReturn_sound (ctx : LowerCtx) (n : LowerNode)
    (h : checkPairJoinOkReturn ctx n = true) :
    LowerABIEndToEnd.NodeSimulationABI ctx n := by
  unfold checkPairJoinOkReturn at h
  obtain ⟨hfirst, hguardMid⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hsyn, hguard⟩ := Bool.and_eq_true_iff.mp hfirst
  unfold checkPairJoinOkSyntax at hsyn
  split at hsyn
  next j dst v hrule hmode hcode =>
    dsimp only [Id.run, Bind.bind, Pure.pure] at hsyn
    split at hsyn
    all_goals try contradiction
    rename_i t ht
    split at hsyn
    all_goals try contradiction
    rename_i rep hr
    split at hsyn
    all_goals try contradiction
    rename_i arm harm
    obtain ⟨hj, hloc, _, hdst, hsafe⟩ := of_decide_eq_true hsyn
    obtain ⟨hrepEq, ha, hb, f, blk0, tb, hf0, hb0, hss, hterm, htb, hparams, hnd⟩ := pairOkArm?_spec harm
    intro ks x ms ic cs hrel _
    obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb1, ⟨blk, hblk, hstmts⟩,
      hmem, hen, hsp, hro, hv, hjp⟩ := hrel
    have hff : ic.func = f := Option.some.inj (hf.symm.trans hf0)
    have hbb : blk = blk0 := by
      apply Option.some.inj
      rw [hff, hb1] at hblk
      exact hblk.symm.trans hb0
    subst blk
    have hstmts' : ic.stmts = [.constImm arm.tr 0] := hstmts.trans hss
    let mid : IRCursor := { ic with stmts := [], st := ic.st.setVReg arm.tr 0 }
    have hstep1 : IRStep ctx.target ic mid := IRStep.plain hstmts' rfl rfl
    have hfind : findBlock? ic.func.blocks.toList arm.hdr.joinBlk = some tb := by
      rw [hff]
      exact htb
    let out : IRCursor :=
      { mid with
        bid := arm.hdr.joinBlk
        stmts := tb.stmts.toList
        st := LowerProofs.bindBlockParams tb.params #[arm.tr, arm.a, arm.b] mid.st }
    have hstep2 : IRStep ctx.target mid out := by
      apply IRStep.jump (c := mid) (blk := blk0) (tb := tb) (args := #[arm.tr, arm.a, arm.b]) rfl hblk
        (by simp [hterm, evalIRTerm]) hfind
      simp [hparams]
    have hguarded : GuardedFuture ctx n.kont.site ic out := by
      have hg := GuardedFuture.single_checked hguard ⟨hf, hb1, blk0, hblk, hstmts⟩ hstep1
      apply hg.trans
      apply GuardedFuture.single_checked hguardMid ?_ hstep2
      refine ⟨hf, hb1, blk0, hblk, ?_⟩
      change [] = blk0.stmts.toList.drop (n.irLoc.stmtIdx + 1)
      have hm : (blk0.stmts.toList.drop n.irLoc.stmtIdx).drop 1 = [] := by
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
          have hseg : IRSegs ctx.target ic out := IRSegs.step hstep1 (IRSegs.single hstep2)
          refine ⟨j, hj, t, ks, out, cs, ht, StackSegs.of_segs hseg cs, ?_⟩
          refine ⟨_, _, _, _, rfl, hbody.symm, ?_, hdepth, ?_, ?_, ⟨tb, hfind, ?_⟩,
            ?_, hen, ?_, ?_, ?_, ?_⟩
          · change ABIFramesScoped ctx x (modeOf ctx t.irLoc.helperLabel?) out t.irLoc.helperLabel? t.kont _ _ _
            rw [hloc]
            apply ABIFramesScoped.transport hrest (hguarded.pop ht)
            intro sg hsg
            obtain ⟨h1, h2, h3, h4⟩ := hsafe sg (by simp [hsg])
            simp [out, mid, LowerProofs.bindBlockParams, bindParallelVals, hparams, IRState.setVReg,
              h1, h2, h3, h4]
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
            · obtain ⟨val, hval, hm⟩ := hv _ (LowerInline.lookup_mem hr)
              refine ⟨val, by simpa [MonoEnv.bind, he] using hx.symm.trans hval, ?_⟩
              rw [hdst p hp he]
              rw [hrepEq] at hm
              simpa only [out, mid, hparams] using
                pair_ok_joinedPair_match ic.st arm.tr arm.a arm.b
                  arm.hdr.tagParam arm.hdr.val1Param arm.hdr.val2Param val hnd ha hb hm
            · obtain ⟨val, hval, hm⟩ := hsave p hp he
              exact ⟨val, by simpa [MonoEnv.bind, he] using hval, hm out (hguarded.2 _ (.head ht))⟩
          · rw [htjp]
            exact JpEnvRel.nil _ _ _
  next => contradiction

theorem checkPairJoinErrReturn_sound (ctx : LowerCtx) (n : LowerNode)
    (h : checkPairJoinErrReturn ctx n = true) :
    LowerABIEndToEnd.NodeSimulationABI ctx n := by
  unfold checkPairJoinErrReturn at h
  obtain ⟨h01, hguard2⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h0, hguard1⟩ := Bool.and_eq_true_iff.mp h01
  obtain ⟨hsyn, hguard0⟩ := Bool.and_eq_true_iff.mp h0
  unfold checkPairJoinErrSyntax at hsyn
  split at hsyn
  next j dst v hrule hmode hcode =>
    dsimp only [Id.run, Bind.bind, Pure.pure] at hsyn
    split at hsyn
    all_goals try contradiction
    rename_i t ht
    split at hsyn
    all_goals try contradiction
    rename_i rep hr
    split at hsyn
    all_goals try contradiction
    rename_i arm harm
    obtain ⟨hj, hloc, _, hdst, hsafe⟩ := of_decide_eq_true hsyn
    obtain ⟨hrepEq, ha, hpad, f, blk0, tb, hf0, hb0, hss, hterm, htb, hparams, hnd⟩ := pairErrArm?_spec harm
    intro ks x ms ic cs hrel _
    obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb1, ⟨blk, hblk, hstmts⟩,
      hmem, hen, hsp, hro, hv, hjp⟩ := hrel
    have hff : ic.func = f := Option.some.inj (hf.symm.trans hf0)
    have hbb : blk = blk0 := by
      apply Option.some.inj
      rw [hff, hb1] at hblk
      exact hblk.symm.trans hb0
    subst blk
    have hstmts' : ic.stmts = [.constImm arm.pad 0, .constImm arm.tr 1] := hstmts.trans hss
    let mid0 : IRCursor := { ic with stmts := [.constImm arm.tr 1], st := ic.st.setVReg arm.pad 0 }
    let mid1 : IRCursor := { mid0 with stmts := [], st := mid0.st.setVReg arm.tr 1 }
    have hstep0 : IRStep ctx.target ic mid0 := IRStep.plain hstmts' rfl rfl
    have hstep1 : IRStep ctx.target mid0 mid1 := IRStep.plain rfl rfl rfl
    have hfind : findBlock? ic.func.blocks.toList arm.hdr.joinBlk = some tb := by
      rw [hff]
      exact htb
    let out : IRCursor :=
      { mid1 with
        bid := arm.hdr.joinBlk
        stmts := tb.stmts.toList
        st := LowerProofs.bindBlockParams tb.params #[arm.tr, arm.a, arm.pad] mid1.st }
    have hstep2 : IRStep ctx.target mid1 out := by
      apply IRStep.jump (c := mid1) (blk := blk0) (tb := tb) (args := #[arm.tr, arm.a, arm.pad]) rfl hblk
        (by simp [hterm, evalIRTerm]) hfind
      simp [hparams]
    have hguarded : GuardedFuture ctx n.kont.site ic out := by
      have hg0 := GuardedFuture.single_checked hguard0 ⟨hf, hb1, blk0, hblk, hstmts⟩ hstep0
      have hg1 : GuardedFuture ctx n.kont.site mid0 mid1 := by
        apply GuardedFuture.single_checked hguard1 ?_ hstep1
        refine ⟨hf, hb1, blk0, hblk, ?_⟩
        change [.constImm arm.tr 1] = blk0.stmts.toList.drop (n.irLoc.stmtIdx + 1)
        have hm : (blk0.stmts.toList.drop n.irLoc.stmtIdx).drop 1 = [.constImm arm.tr 1] := by
          rw [hss]
          rfl
        simpa only [List.drop_drop] using hm.symm
      have hg2 : GuardedFuture ctx n.kont.site mid1 out := by
        apply GuardedFuture.single_checked hguard2 ?_ hstep2
        refine ⟨hf, hb1, blk0, hblk, ?_⟩
        change [] = blk0.stmts.toList.drop (n.irLoc.stmtIdx + 2)
        have hm : (blk0.stmts.toList.drop n.irLoc.stmtIdx).drop 2 = [] := by
          rw [hss]
          rfl
        simpa only [List.drop_drop] using hm.symm
      exact (hg0.trans hg1).trans hg2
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
          have hseg : IRSegs ctx.target ic out :=
            IRSegs.step hstep0 (IRSegs.step hstep1 (IRSegs.single hstep2))
          refine ⟨j, hj, t, ks, out, cs, ht, StackSegs.of_segs hseg cs, ?_⟩
          refine ⟨_, _, _, _, rfl, hbody.symm, ?_, hdepth, ?_, ?_, ⟨tb, hfind, ?_⟩,
            ?_, hen, ?_, ?_, ?_, ?_⟩
          · change ABIFramesScoped ctx x (modeOf ctx t.irLoc.helperLabel?) out t.irLoc.helperLabel? t.kont _ _ _
            rw [hloc]
            apply ABIFramesScoped.transport hrest (hguarded.pop ht)
            intro sg hsg
            obtain ⟨h0', h1, h2, h3, h4⟩ := hsafe sg (by simp [hsg])
            simp [out, mid1, mid0, LowerProofs.bindBlockParams, bindParallelVals, hparams,
              IRState.setVReg, h0', h1, h2, h3, h4]
          · rw [hloc]
            exact hf
          · rw [hloc]
          · rw [hloc]
            rfl
          · simpa [out, mid1, mid0, LowerProofs.bindBlockParams, bindParallelVals_mem,
              IRState.setVReg] using hmem
          · simpa [out, mid1, mid0, LowerProofs.bindBlockParams,
              LowerProofs.bindParallelVals_stackPtr, IRState.setVReg] using hsp
          · simpa [out, mid1, mid0, LowerProofs.bindBlockParams, bindParallelVals,
              IRState.setVReg, hparams] using hro
          · intro p hp
            by_cases he : p.1 = dst
            · obtain ⟨val, hval, hm⟩ := hv _ (LowerInline.lookup_mem hr)
              refine ⟨val, by simpa [MonoEnv.bind, he] using hx.symm.trans hval, ?_⟩
              rw [hdst p hp he]
              rw [hrepEq] at hm
              simpa only [out, mid1, mid0, hparams] using
                pair_err_joinedPair_match ic.st arm.pad arm.tr arm.a
                  arm.hdr.tagParam arm.hdr.val1Param arm.hdr.val2Param val hnd ha hpad hm
            · obtain ⟨val, hval, hm⟩ := hsave p hp he
              exact ⟨val, by simpa [MonoEnv.bind, he] using hval, hm out (hguarded.2 _ (.head ht))⟩
          · rw [htjp]
            exact JpEnvRel.nil _ _ _
  next => contradiction

theorem checkPairJoinReturn_sound (ctx : LowerCtx) (n : LowerNode)
    (h : checkPairJoinReturn ctx n = true) :
    LowerABIEndToEnd.NodeSimulationABI ctx n := by
  unfold checkPairJoinReturn at h
  rcases Bool.or_eq_true_iff.mp h with hok | herr
  · exact checkPairJoinOkReturn_sound ctx n hok
  · exact checkPairJoinErrReturn_sound ctx n herr

end LeanSVM.Compiler.LowerPairJoinReturn

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerPairJoinReturn."

#print axioms LeanSVM.Compiler.LowerPairJoinReturn.checkPairJoinOkReturn_sound
#print axioms LeanSVM.Compiler.LowerPairJoinReturn.checkPairJoinErrReturn_sound
#print axioms LeanSVM.Compiler.LowerPairJoinReturn.checkPairJoinReturn_sound
