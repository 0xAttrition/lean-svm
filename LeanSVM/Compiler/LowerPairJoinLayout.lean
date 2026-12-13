import LeanSVM.Compiler.LowerABIFrames
import LeanSVM.Verify.Hygiene

/-!
Modular leaf parser and representation transport lemmas for 3-register pair-valued
inline return joins (`pairRep`, `errRep`, `pair_ok_match`, `pair_err_match`,
`pairJoinOk?`, `pairJoinErr?`, Ref #69, #70).
-/

namespace LeanSVM.Compiler.LowerPairJoinLayout

open LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerIRBridge
open LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerHelperABI LeanSVM.Compiler.LowerABIEndToEnd

/-- Static constructor representation of `.ok (a, b)` for pair-returning helpers. -/
def pairRep (a b : VReg) : VarRep :=
  .ctorTag 0 [.ctorTag LowerSource.pairTag [.reg a, .reg b], .erased]

/-- Static constructor representation of `.error e` for pair-returning helpers. -/
def errRep (a : VReg) : VarRep :=
  .ctorTag 1 [.reg a, .erased]

/-- Parsed join-block and branch shape shared by both arms of a pair-valued inline return. -/
structure PairJoinDesc where
  joinBlk : BlockId
  tagParam : VReg
  val1Param : VReg
  val2Param : VReg
  okBlk : BlockId
  errBlk : BlockId
  deriving DecidableEq, Repr

/-- Parsed ok-arm prefix before jumping into the pair join block. -/
structure PairOkStep where
  tr : VReg
  a : VReg
  b : VReg
  desc : PairJoinDesc
  deriving DecidableEq, Repr

/-- Parsed err-arm prefix before jumping into the pair join block. -/
structure PairErrStep where
  pad : VReg
  tr : VReg
  a : VReg
  desc : PairJoinDesc
  deriving DecidableEq, Repr

private def parseJoinBranch (f : Func) (tgt : BlockId) : Option PairJoinDesc :=
  match findBlock? f.blocks.toList tgt with
  | some tb =>
    match tb.params.toList with
    | [t, x, y] =>
      if t != x && t != y && x != y && tb.stmts.isEmpty then
        match tb.term with
        | .brCmpImm .eq t' imm okBlk okArgs errBlk errArgs =>
          if imm == 0 && t' == t && okArgs.isEmpty && errArgs.isEmpty then
            match findBlock? f.blocks.toList okBlk, findBlock? f.blocks.toList errBlk with
            | some okB, some errB =>
              if okB.params.isEmpty && errB.params.isEmpty then
                some ⟨tgt, t, x, y, okBlk, errBlk⟩
              else none
            | _, _ => none
          else none
        | _ => none
      else none
    | _ => none
  | none => none

/-- Recognize the success arm of a pair-valued inline return:
    `constImm tr 0`, `jmp tgt #[tr, a, b]` into `tb(t, x, y): brCmpImm.eq t 0 okBlk [] errBlk []`. -/
def pairJoinOk? (p : Program) (loc : IRLoc) (rep : VarRep) : Option PairOkStep :=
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
                  match parseJoinBranch f tgt with
                  | some desc => some ⟨tr, a, b, desc⟩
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
    `constImm pad 0`, `constImm tr 1`, `jmp tgt #[tr, a, pad]` into
    `tb(t, x, y): brCmpImm.eq t 0 okBlk [] errBlk []`. -/
def pairJoinErr? (p : Program) (loc : IRLoc) (rep : VarRep) : Option PairErrStep :=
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
                match parseJoinBranch f tgt with
                | some desc => some ⟨pad, tr, a, desc⟩
                | none => none
              else none
            | _ => none
          else none
        | _ => none
      | none => none
    | none => none
  | _ => none

private theorem bindBlockParams_triple (t x y a0 a1 a2 : VReg) (st : IRState)
    (htx : t ≠ x) (hty : t ≠ y) (hxy : x ≠ y) :
    let out := LowerProofs.bindBlockParams #[t, x, y] #[a0, a1, a2] st
    out.vregs t = st.vregs a0 ∧
    out.vregs x = st.vregs a1 ∧
    out.vregs y = st.vregs a2 := by
  simp [LowerProofs.bindBlockParams, bindParallelVals, IRState.setVReg, htx, hty, hxy]

theorem pair_ok_match (st : IRState) (tr a b t x y : VReg) (v : MonoVal)
    (hd : [t, x, y].Nodup) (ha : a ≠ tr) (hb : b ≠ tr)
    (h : (pairRep a b).Matches st v) :
    let out := LowerProofs.bindBlockParams #[t, x, y] #[tr, a, b] (st.setVReg tr 0)
    out.vregs t = 0 ∧ (pairRep x y).Matches out v := by
  have htx : t ≠ x := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
    exact hd.1.1
  have hty : t ≠ y := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
    exact hd.1.2
  have hxy : x ≠ y := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
    exact hd.2.1
  obtain ⟨ht, hx, hy⟩ := bindBlockParams_triple t x y tr a b (st.setVReg tr 0) htx hty hxy
  have htr : (st.setVReg tr 0).vregs tr = 0 := by simp [IRState.setVReg]
  have hva : (st.setVReg tr 0).vregs a = st.vregs a := by simp [IRState.setVReg, ha]
  have hvb : (st.setVReg tr 0).vregs b = st.vregs b := by simp [IRState.setVReg, hb]
  refine ⟨ht.trans htr, ?_⟩
  cases v with
  | ctor tag fields =>
    cases fields with
    | nil => simp [pairRep, VarRep.Matches, VarRep.MatchesList] at h
    | cons f0 r0 =>
      cases r0 with
      | nil =>
        cases f0
        all_goals simp [pairRep, VarRep.Matches, VarRep.MatchesList] at h
      | cons f1 r1 =>
        cases r1 with
        | cons _ _ =>
          cases f0
          all_goals
            cases f1
            all_goals simp [pairRep, VarRep.Matches, VarRep.MatchesList] at h
        | nil =>
          cases f0 with
          | ctor tag2 fields2 =>
            cases fields2 with
            | nil =>
              cases f1
              all_goals simp [pairRep, VarRep.Matches, VarRep.MatchesList] at h
            | cons g0 s0 =>
              cases s0 with
              | nil =>
                cases g0
                all_goals
                  cases f1
                  all_goals simp [pairRep, VarRep.Matches, VarRep.MatchesList] at h
              | cons g1 s1 =>
                cases s1 with
                | cons _ _ =>
                  cases g0
                  all_goals
                    cases g1
                    all_goals
                      cases f1
                      all_goals simp [pairRep, VarRep.Matches, VarRep.MatchesList] at h
                | nil =>
                  cases g0
                  all_goals
                    cases g1
                    all_goals
                      cases f1
                      all_goals simp_all [pairRep, VarRep.Matches, VarRep.MatchesList]
          | _ =>
            cases f1
            all_goals simp [pairRep, VarRep.Matches, VarRep.MatchesList] at h
  | _ => simp [pairRep, VarRep.Matches] at h

theorem pair_err_match (st : IRState) (pad tr a t x y : VReg) (v : MonoVal)
    (hd : [t, x, y].Nodup) (ha : a ≠ tr) (hp : a ≠ pad)
    (h : (errRep a).Matches st v) :
    let out := LowerProofs.bindBlockParams #[t, x, y] #[tr, a, pad]
      ((st.setVReg pad 0).setVReg tr 1)
    out.vregs t = 1 ∧ (errRep x).Matches out v := by
  have htx : t ≠ x := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
    exact hd.1.1
  have hty : t ≠ y := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
    exact hd.1.2
  have hxy : x ≠ y := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
    exact hd.2.1
  obtain ⟨ht, hx, _⟩ := bindBlockParams_triple t x y tr a pad ((st.setVReg pad 0).setVReg tr 1) htx hty hxy
  have htr : ((st.setVReg pad 0).setVReg tr 1).vregs tr = 1 := by simp [IRState.setVReg]
  have hva : ((st.setVReg pad 0).setVReg tr 1).vregs a = st.vregs a := by
    simp [IRState.setVReg, ha, hp]
  refine ⟨ht.trans htr, ?_⟩
  cases v with
  | ctor tag fields =>
    cases fields with
    | nil =>
      simp [errRep, VarRep.Matches, VarRep.MatchesList] at h
    | cons f0 r0 =>
      cases r0 with
      | nil =>
        cases f0
        all_goals simp [errRep, VarRep.Matches, VarRep.MatchesList] at h
      | cons f1 r1 =>
        cases r1 with
        | cons _ _ =>
          cases f0
          all_goals
            cases f1
            all_goals simp [errRep, VarRep.Matches, VarRep.MatchesList] at h
        | nil =>
          cases f0
          all_goals
            cases f1
            all_goals simp_all [errRep, VarRep.Matches, VarRep.MatchesList]
  | _ => simp [errRep, VarRep.Matches] at h

theorem parseJoinBranch_spec {f : Func} {tgt : BlockId} {desc : PairJoinDesc}
    (h : parseJoinBranch f tgt = some desc) :
    ∃ tb okB errB,
      desc.joinBlk = tgt ∧
      findBlock? f.blocks.toList tgt = some tb ∧
      tb.params = #[desc.tagParam, desc.val1Param, desc.val2Param] ∧
      [desc.tagParam, desc.val1Param, desc.val2Param].Nodup ∧
      tb.stmts.toList = [] ∧
      tb.term = .brCmpImm .eq desc.tagParam 0 desc.okBlk #[] desc.errBlk #[] ∧
      findBlock? f.blocks.toList desc.okBlk = some okB ∧
      findBlock? f.blocks.toList desc.errBlk = some errB ∧
      okB.params = #[] ∧ errB.params = #[] := by
  unfold parseJoinBranch at h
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
              simp only [Bool.and_eq_true, bne_iff_ne, Array.isEmpty_iff] at hcond
              obtain ⟨⟨⟨htx, hty⟩, hxy⟩, hst⟩ := hcond
              cases hterm : tb.term with
              | brCmpImm op t' imm okBlk okArgs errBlk errArgs =>
                cases op with
                | eq =>
                  simp only [hterm] at h
                  split at h
                  · rename_i hbr
                    simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at hbr
                    obtain ⟨⟨⟨himm, ht'⟩, hoka⟩, herra⟩ := hbr
                    subst himm
                    subst ht'
                    cases hok : findBlock? f.blocks.toList okBlk with
                    | none => simp [hok] at h
                    | some okB =>
                      cases herr : findBlock? f.blocks.toList errBlk with
                      | none => simp [hok, herr] at h
                      | some errB =>
                        simp only [hok, herr] at h
                        split at h
                        · rename_i hemp
                          simp only [Bool.and_eq_true, Array.isEmpty_iff] at hemp
                          simp only [Option.some.injEq] at h
                          subst h
                          have hparams : tb.params = #[t', x, y] := by
                            cases tp : tb.params with
                            | mk xs =>
                              simp only [tp] at hps
                              exact congrArg Array.mk hps
                          have hstmts : tb.stmts.toList = [] := by simp [hst]
                          have hnd : [t', x, y].Nodup := by
                            simp [htx, hty, hxy]
                          exact ⟨tb, okB, errB, rfl, rfl, hparams, hnd, hstmts,
                            by simpa [hoka, herra] using hterm, hok, herr, hemp.1, hemp.2⟩
                        · simp at h
                  · simp at h
                | _ => simp [hterm] at h
              | _ => simp [hterm] at h
            · simp at h

theorem pairJoinOk?_spec {p : Program} {loc : IRLoc} {rep : VarRep} {step : PairOkStep}
    (h : pairJoinOk? p loc rep = some step) :
    rep = pairRep step.a step.b ∧
    step.a ≠ step.tr ∧ step.b ≠ step.tr ∧
    ∃ f blk tb okB errB,
      loc.func? p = some f ∧
      findBlock? f.blocks.toList loc.blockId = some blk ∧
      blk.stmts.toList.drop loc.stmtIdx = [.constImm step.tr 0] ∧
      blk.term = .jmp step.desc.joinBlk #[step.tr, step.a, step.b] ∧
      findBlock? f.blocks.toList step.desc.joinBlk = some tb ∧
      tb.params = #[step.desc.tagParam, step.desc.val1Param, step.desc.val2Param] ∧
      [step.desc.tagParam, step.desc.val1Param, step.desc.val2Param].Nodup ∧
      tb.stmts.toList = [] ∧
      tb.term = .brCmpImm .eq step.desc.tagParam 0 step.desc.okBlk #[] step.desc.errBlk #[] ∧
      findBlock? f.blocks.toList step.desc.okBlk = some okB ∧
      findBlock? f.blocks.toList step.desc.errBlk = some errB ∧
      okB.params = #[] ∧ errB.params = #[] := by
  unfold pairJoinOk? at h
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
                                            cases hpj : parseJoinBranch f tgt with
                                            | none => simp [hpj] at h
                                            | some desc =>
                                              simp only [hpj, Option.some.injEq] at h
                                              subst h
                                              obtain ⟨tb, okB, errB, hj, htb, htp, hnd, hts, htt, hok, herr,
                                                hokp, herrp⟩ := parseJoinBranch_spec hpj
                                              exact ⟨rfl, ha, hb, f, blk, tb, okB, errB,
                                                rfl, hblk, hst, by simpa [hj, hargs] using hterm,
                                                hj ▸ htb, htp, hnd, hts, htt, hok, herr, hokp, herrp⟩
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

theorem pairJoinErr?_spec {p : Program} {loc : IRLoc} {rep : VarRep} {step : PairErrStep}
    (h : pairJoinErr? p loc rep = some step) :
    rep = errRep step.a ∧
    step.a ≠ step.tr ∧ step.a ≠ step.pad ∧
    ∃ f blk tb okB errB,
      loc.func? p = some f ∧
      findBlock? f.blocks.toList loc.blockId = some blk ∧
      blk.stmts.toList.drop loc.stmtIdx = [.constImm step.pad 0, .constImm step.tr 1] ∧
      blk.term = .jmp step.desc.joinBlk #[step.tr, step.a, step.pad] ∧
      findBlock? f.blocks.toList step.desc.joinBlk = some tb ∧
      tb.params = #[step.desc.tagParam, step.desc.val1Param, step.desc.val2Param] ∧
      [step.desc.tagParam, step.desc.val1Param, step.desc.val2Param].Nodup ∧
      tb.stmts.toList = [] ∧
      tb.term = .brCmpImm .eq step.desc.tagParam 0 step.desc.okBlk #[] step.desc.errBlk #[] ∧
      findBlock? f.blocks.toList step.desc.okBlk = some okB ∧
      findBlock? f.blocks.toList step.desc.errBlk = some errB ∧
      okB.params = #[] ∧ errB.params = #[] := by
  unfold pairJoinErr? at h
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
                                      cases hpj : parseJoinBranch f tgt with
                                      | none => simp [hpj] at h
                                      | some desc =>
                                        simp only [hpj, Option.some.injEq] at h
                                        subst h
                                        obtain ⟨tb, okB, errB, hj, htb, htp, hnd, hts, htt, hok, herr,
                                          hokp, herrp⟩ := parseJoinBranch_spec hpj
                                        exact ⟨rfl, ha, hp, f, blk, tb, okB, errB,
                                          rfl, hblk, hst, by simpa [hj, hargs] using hterm,
                                          hj ▸ htb, htp, hnd, hts, htt, hok, herr, hokp, herrp⟩
                                    · simp at h
                                  | _ => simp [hterm] at h
                                · simp at h
                              | _ => simp [hst] at h
                            | _ => simp [hst] at h
                | _ => simp at h
              | _ => simp at h
  | _ => simp at h

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerPairJoinLayout."
#print axioms pair_ok_match
#print axioms pair_err_match
#print axioms parseJoinBranch_spec
#print axioms pairJoinOk?_spec
#print axioms pairJoinErr?_spec

end LeanSVM.Compiler.LowerPairJoinLayout
