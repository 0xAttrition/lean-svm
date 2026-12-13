/-
  LeanSVM.Compiler.LowerControl
  Step 14 of the compiler-verification chain (`aeyakovenko/lean-svm#69`): the control-flow rule
  checker `checkControl` with `RuleSound` proof. It validates four lowering forms:
  dynamic `cases` on a register scrutinee (`Term.br` / `Term.brCmpImm`), static constructor
  selection on a `ctorTag` representation (zero IR steps), join-point declaration `jp`, and
  join-point jump `jmp` (parallel block-parameter binding).
-/
import LeanSVM.Compiler.LowerBoolMaterialize
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler.LowerControl

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerValue LeanSVM.Compiler.LowerLayout
open LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.LowerHelpers

attribute [local instance] instDecidableEqVarRep instDecidableEqMonoCode

/-! ## 1. Pure helper lemmas -/

theorem lookup_mem {m : VarMap} {x : MonoVar} {r : VarRep} (h : m.lookup? x = some r) :
    (x, r) ∈ m := by
  unfold VarMap.lookup? at h
  obtain ⟨p, hp, heq⟩ := Option.map_eq_some_iff.mp h
  have hp' := List.mem_of_find?_eq_some hp
  have hx : p.1 = x := by simpa using List.find?_some hp
  have hpe : p = (x, r) := Prod.ext hx heq
  exact hpe ▸ hp'

theorem notMem_of_contains {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a : α}
    (h : l.contains a = false) : a ∉ l := by
  intro hm
  have := List.contains_iff_mem.mpr hm
  rw [h] at this
  cases this

/-- Reading a block parameter after the parallel binding yields the matching argument value. -/
theorem bpv_zip (f : VReg → UInt64) : ∀ (bp ar : List VReg) (st : IRState),
    listNoDup bp = true → ∀ b a, (b, a) ∈ bp.zip ar →
    (bindParallelVals st (bp.zip (ar.map f))).vregs b = f a := by
  intro bp
  induction bp with
  | nil =>
    intro ar st _ b a hm
    simp at hm
  | cons p bp ih =>
    intro ar st hnd b a hm
    cases ar with
    | nil => simp at hm
    | cons a0 ar =>
      simp only [listNoDup, Bool.and_eq_true, Bool.not_eq_true'] at hnd
      obtain ⟨hNotIn, hRest⟩ := hnd
      simp only [List.map_cons, List.zip_cons_cons, bindParallelVals]
      rcases List.mem_cons.mp (List.zip_cons_cons ▸ hm) with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        have hNot : ∀ p' u', (p', u') ∈ bp.zip (ar.map f) → p' ≠ b := by
          intro p' u' hmem heq
          subst heq
          exact notMem_of_contains hNotIn (List.of_mem_zip hmem).1
        rw [bindParallelVals_vregs_not_mem _ _ _ hNot, IRState.setVReg_same]
      · exact ih ar _ hRest b a h

theorem matches_bpv (rep : VarRep) (v : MonoVal) : ∀ (bs : List (VReg × UInt64)) (st : IRState),
    (∀ q ∈ bs, avoids q.1 rep = true) → rep.Matches st v →
    rep.Matches (bindParallelVals st bs) v := by
  intro bs
  induction bs with
  | nil =>
    intro st _ hm
    exact hm
  | cons q bs ih =>
    intro st hav hm
    have h1 := action_preserves (.imm q.1 q.2) st rep v (hav q (List.mem_cons_self ..)) hm
    exact ih _ (fun q' hq' => hav q' (List.mem_cons_of_mem _ hq')) h1

theorem matches_bbp {rep : VarRep} {v : MonoVal} (params args : Array VReg) (st : IRState)
    (h : ∀ pr ∈ params.toList, avoids pr rep = true) (hm : rep.Matches st v) :
    rep.Matches (bindBlockParams params args st) v :=
  matches_bpv rep v _ st (fun q hq => h q.1 (List.of_mem_zip hq).1) hm

theorem jp_bpv {ctx : LowerCtx} {roots : List (MonoVar × Nat)} {jps : List (MonoVar × MonoJp)} :
    ∀ (bs : List (VReg × UInt64)) (st : IRState), (∀ q ∈ bs, jpProtected ctx q.1 roots) →
    JpEnvRel ctx roots jps st → JpEnvRel ctx roots jps (bindParallelVals st bs) := by
  intro bs
  induction bs with
  | nil =>
    intro st _ h
    exact h
  | cons q bs ih =>
    intro st hp h
    exact ih _ (fun q' hq' => hp q' (List.mem_cons_of_mem _ hq'))
      (jp_write (hp q (List.mem_cons_self ..)) h q.2)

theorem jp_bbp {ctx : LowerCtx} {roots : List (MonoVar × Nat)} {jps : List (MonoVar × MonoJp)}
    {st : IRState} (params args : Array VReg) (hp : ∀ pr ∈ params.toList, jpProtected ctx pr roots)
    (h : JpEnvRel ctx roots jps st) : JpEnvRel ctx roots jps (bindBlockParams params args st) :=
  jp_bpv _ st (fun q hq => hp q.1 (List.of_mem_zip hq).1) h

theorem bindAll_not_mem {x : MonoVar} : ∀ (ps : List MonoVar) (xs : List MonoVal) (e e' : MonoEnv),
    bindAll e ps xs = some e' → x ∉ ps → e'.vars x = e.vars x := by
  intro ps
  induction ps with
  | nil =>
    intro xs e e' h _
    cases xs with
    | nil =>
      simp only [bindAll, Option.some.injEq] at h
      subst h
      rfl
    | cons _ _ => simp [bindAll] at h
  | cons p ps ih =>
    intro xs e e' h hnm
    cases xs with
    | nil => simp [bindAll] at h
    | cons y xs =>
      have h' : bindAll (e.bind p y) ps xs = some e' := h
      have hxp : x ≠ p := fun he => hnm (he ▸ List.mem_cons_self ..)
      have hxs : x ∉ ps := fun he => hnm (List.mem_cons_of_mem _ he)
      rw [ih xs _ e' h' hxs]
      simp [MonoEnv.bind, hxp]

theorem bindAll_length : ∀ (ps : List MonoVar) (xs : List MonoVal) (e e' : MonoEnv),
    bindAll e ps xs = some e' → ps.length = xs.length := by
  intro ps
  induction ps with
  | nil =>
    intro xs e e' h
    cases xs with
    | nil => rfl
    | cons _ _ => simp [bindAll] at h
  | cons p ps ih =>
    intro xs e e' h
    cases xs with
    | nil => simp [bindAll] at h
    | cons y xs => exact congrArg Nat.succ (ih xs _ e' h)

/-- Binder entries `(ps[i], fields[i])` of a static fold are matched by the bound fields. -/
theorem bindAll_zip_matches {st : IRState} : ∀ (ps : List MonoVar) (fs : List VarRep)
    (vs : List MonoVal) (e e' : MonoEnv), bindAll e ps vs = some e' → listNoDup ps = true →
    VarRep.MatchesList st fs vs → ∀ x r, (x, r) ∈ ps.zip fs →
    ∃ v, e'.vars x = some v ∧ r.Matches st v := by
  intro ps
  induction ps with
  | nil =>
    intro fs vs e e' _ _ _ x r hm
    simp at hm
  | cons p ps ih =>
    intro fs vs e e' h hnd hml x r hm
    cases fs with
    | nil => simp at hm
    | cons f fs =>
      cases vs with
      | nil => simp [VarRep.MatchesList] at hml
      | cons y vs =>
        have h' : bindAll (e.bind p y) ps vs = some e' := h
        simp only [listNoDup, Bool.and_eq_true, Bool.not_eq_true'] at hnd
        rcases List.mem_cons.mp (List.zip_cons_cons ▸ hm) with hh | hh
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
          refine ⟨y, ?_, hml.1⟩
          rw [bindAll_not_mem ps vs _ e' h' (notMem_of_contains hnd.1)]
          simp [MonoEnv.bind]
        · exact ih fs vs _ e' h' hnd.2 hml.2 x r hh

/-- Parallel block-parameter binding and join-point parameter binding agree index-wise. -/
theorem bind_regs (f : VReg → UInt64) : ∀ (ps : List MonoVar) (bp ar : List VReg) (st : IRState)
    (e e' : MonoEnv), bindAll e ps ((ar.map f).map MonoVal.scalar) = some e' →
    listNoDup ps = true → listNoDup bp = true → ∀ x b, (x, b) ∈ ps.zip bp →
    ∃ w, e'.vars x = some (.scalar w) ∧ (bindParallelVals st (bp.zip (ar.map f))).vregs b = w := by
  intro ps
  induction ps with
  | nil =>
    intro bp ar st e e' _ _ _ x b hm
    simp at hm
  | cons p ps ih =>
    intro bp ar st e e' h hnp hnb x b hm
    cases bp with
    | nil => simp at hm
    | cons b0 bp =>
      cases ar with
      | nil => simp [bindAll] at h
      | cons a0 ar =>
        have h' : bindAll (e.bind p (.scalar (f a0))) ps ((ar.map f).map MonoVal.scalar) =
            some e' := h
        simp only [listNoDup, Bool.and_eq_true, Bool.not_eq_true'] at hnp hnb
        simp only [List.map_cons, List.zip_cons_cons, bindParallelVals]
        rcases List.mem_cons.mp (List.zip_cons_cons ▸ hm) with hh | hh
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
          refine ⟨f a0, ?_, ?_⟩
          · rw [bindAll_not_mem ps _ _ e' h' (notMem_of_contains hnp.1)]
            simp [MonoEnv.bind]
          · have hNot : ∀ p' u', (p', u') ∈ bp.zip (ar.map f) → p' ≠ b := by
              intro p' u' hmem heq
              subst heq
              exact notMem_of_contains hnb.1 (List.of_mem_zip hmem).1
            rw [bindParallelVals_vregs_not_mem _ _ _ hNot, IRState.setVReg_same]
        · exact ih bp ar _ _ e' h' hnp.2 hnb.2 x b hh

theorem matchesList_regs {st : IRState} : ∀ (ar : List VReg) (vs : List MonoVal),
    VarRep.MatchesList st (ar.map VarRep.reg) vs → vs = (ar.map st.vregs).map MonoVal.scalar := by
  intro ar
  induction ar with
  | nil =>
    intro vs h
    cases vs with
    | nil => rfl
    | cons _ _ => simp [VarRep.MatchesList] at h
  | cons a ar ih =>
    intro vs h
    cases vs with
    | nil => simp [VarRep.MatchesList] at h
    | cons y vs =>
      obtain ⟨h1, h2⟩ := h
      cases y with
      | scalar w =>
        have hw : st.vregs a = w := h1
        simp [hw, ih vs h2]
      | nat _ => exact absurd h1 (by simp [VarRep.Matches])
      | ctor _ _ => exact absurd h1 (by simp [VarRep.Matches])
      | erased => exact absurd h1 (by simp [VarRep.Matches])

theorem matchesList_length {st : IRState} : ∀ (fs : List VarRep) (vs : List MonoVal),
    VarRep.MatchesList st fs vs → fs.length = vs.length := by
  intro fs
  induction fs with
  | nil =>
    intro vs h
    cases vs with
    | nil => rfl
    | cons _ _ => simp [VarRep.MatchesList] at h
  | cons f fs ih =>
    intro vs h
    cases vs with
    | nil => simp [VarRep.MatchesList] at h
    | cons y vs => exact congrArg Nat.succ (ih vs h.2)

theorem checkFields_length (m : VarMap) : ∀ (args : List MonoAtom) (fs : List VarRep),
    checkFields m args fs = true → args.length = fs.length := by
  intro args
  induction args with
  | nil =>
    intro fs h
    cases fs with
    | nil => rfl
    | cons _ _ => simp [checkFields] at h
  | cons a args ih =>
    intro fs h
    cases fs with
    | nil => simp [checkFields] at h
    | cons r fs => exact congrArg Nat.succ (ih fs (Bool.and_eq_true_iff.mp h).2)

/-- Field validation (as in `LowerLayout`) yields the evaluated atoms. -/
theorem fields_sound' {m : VarMap} {env : MonoEnv} {st : IRState}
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

theorem zip_fst_snd {α β : Type} : ∀ (l : List (α × β)), (l.map Prod.fst).zip (l.map Prod.snd) = l := by
  intro l
  induction l with
  | nil => rfl
  | cons p l ih => simp [ih]

theorem noRet_noHalt {m : MonoProgram} {ro : MonoRodata} {code : MonoCode} {env : MonoEnv}
    {k : MonoKont} {mc : MonoMach} {y : Output} (h : ∀ v, code ≠ .ret v) :
    ¬ MonoStep m ro (.running code env k mc) (.halted y) := by
  intro hs
  cases hs
  exact h _ rfl

/-! ## 2. IR jump edges -/

/-- Block `tgt` of the function designated by `n.irLoc`. -/
def blockAt (ctx : LowerCtx) (n : LowerNode) (tgt : BlockId) : Option Block :=
  match n.irLoc.func? ctx.target with
  | none => none
  | some f => findBlock? f.blocks.toList tgt

/-- Terminator of the block of `n`, provided `n` sits at the end of its statements. -/
def termAt (ctx : LowerCtx) (n : LowerNode) : Option Term :=
  match n.irLoc.func? ctx.target with
  | none => none
  | some f =>
    match findBlock? f.blocks.toList n.irLoc.blockId with
    | none => none
    | some blk => if blk.stmts.size ≤ n.irLoc.stmtIdx then some blk.term else none

/-- Structural check of one IR jump `n ⟶ s` to block `tgt` with arguments `args`: the successor
    sits at statement `0` of the target block of the same function, the argument count matches,
    the block parameters are pairwise distinct, and every captured join point of `s` is protected
    against all parameter writes. -/
def edgeCheck (ctx : LowerCtx) (n s : LowerNode) (tgt : BlockId) (args : Array VReg) : Bool :=
  decide (s.irLoc = ⟨n.irLoc.helperLabel?, tgt, 0⟩) &&
  decide (Flow n s) &&
  match blockAt ctx n tgt with
  | none => false
  | some tb =>
    args.size == tb.params.size && listNoDup tb.params.toList &&
      tb.params.toList.all (fun pr => decide (jpProtected ctx pr s.jpMap))

/-- Cursor after the IR jump into block `tb` with parallel parameter binding. -/
def jumpCursor (ic : IRCursor) (tb : Block) (tgt : BlockId) (args : Array VReg) : IRCursor :=
  { ic with bid := tgt, stmts := tb.stmts.toList, st := LowerProofs.bindBlockParams tb.params args ic.st }

theorem edge_run {ctx : LowerCtx} {n s : LowerNode} {t : Term} {tgt : BlockId} {args : Array VReg}
    {ic : IRCursor} {blk : Block}
    (hT : termAt ctx n = some t) (hE : evalIRTerm t ic.st = .jump tgt args)
    (hC : edgeCheck ctx n s tgt args = true)
    (hf : n.irLoc.func? ctx.target = some ic.func) (hb : ic.bid = n.irLoc.blockId)
    (hblk : findBlock? ic.func.blocks.toList ic.bid = some blk)
    (hst : ic.stmts = blk.stmts.toList.drop n.irLoc.stmtIdx) :
    ∃ tb, blockAt ctx n tgt = some tb ∧ findBlock? ic.func.blocks.toList tgt = some tb ∧
      args.size = tb.params.size ∧
      listNoDup tb.params.toList = true ∧ (∀ pr ∈ tb.params.toList, jpProtected ctx pr s.jpMap) ∧
      s.irLoc = ⟨n.irLoc.helperLabel?, tgt, 0⟩ ∧
      (Flow n s) ∧
      IRStep ctx.target ic (jumpCursor ic tb tgt args) := by
  unfold edgeCheck at hC
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
  obtain ⟨⟨hloc, hdep⟩, hm⟩ := hC
  cases hbt : blockAt ctx n tgt with
  | none => simp [hbt] at hm
  | some tb =>
    simp only [hbt, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hm
    obtain ⟨⟨hsz, hnd⟩, hjp⟩ := hm
    have hfind : findBlock? ic.func.blocks.toList tgt = some tb := by
      unfold blockAt at hbt
      simpa [hf] using hbt
    unfold termAt at hT
    simp only [hf] at hT
    rw [← hb, hblk] at hT
    dsimp only at hT
    by_cases hle : blk.stmts.size ≤ n.irLoc.stmtIdx
    · simp only [hle, ↓reduceIte, Option.some.injEq] at hT
      subst hT
      have hnil : ic.stmts = [] := by
        rw [hst]
        exact List.drop_eq_nil_of_le (by simpa using hle)
      exact ⟨tb, rfl, hfind, hsz, hnd, hjp, hloc, hdep, IRStep.jump hnil hblk hE hfind (by simpa using hsz)⟩
    · simp [hle] at hT

/-- The relation after one IR jump: all structural components are transported, the remaining
    obligations are the variable and join-point matching under the rebound IR state. -/
theorem jump_rel {ctx : LowerCtx} {n s : LowerNode} {ks : List CallFrameRel} {x : Input}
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
    (hr : IRSegs ctx.target ic (jumpCursor ic tb tgt args) := by
      apply IRSegs.single
      assumption) :
    StateRel ctx s ks x (.running code' env' k mc) (jumpCursor ic tb tgt args) cs := by
  obtain ⟨code, env0, k0, mc0, hms, _, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩, hm, hh, hsp, hro,
    _, _⟩ := hrel
  cases hms
  unfold jumpCursor
  refine ⟨code', env', k, mc, rfl, hcode, hdep.move hk, hdep.depth hd, ?_, ?_, ⟨tb, hfind, ?_⟩, ?_, hh, ?_, ?_, hv, hj⟩
  · rw [hloc]
    exact hf
  · rw [hloc]
  · rw [hloc]
    rfl
  · simpa [LowerProofs.bindBlockParams, LowerProofs.bindParallelVals_mem] using hm
  · simpa [LowerProofs.bindBlockParams, LowerProofs.bindParallelVals_stackPtr] using hsp
  · simpa [LowerProofs.bindBlockParams] using hro

/-- Zero-IR-step relation transport: the successor sits at the same IR location. -/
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
  refine ⟨code', env', k, mc, rfl, hcode, hdep.move hk, hdep.depth hd, (hloc ▸ hf), (hloc ▸ hb),
    ⟨blk, hblk, hloc ▸ hstmts⟩, hm, hh, hsp, hro, hv, hj⟩

/-! ## 3. Dynamic branches -/

/-- One arm `n ⟶ s` of a dynamic branch: an IR jump whose successor keeps every live variable
    (outside the block parameters) or receives it through a block parameter fed by its register. -/
def armCheck (ctx : LowerCtx) (n s : LowerNode) (tgt : BlockId) (args : Array VReg) : Bool :=
  edgeCheck ctx n s tgt args && decide (∀ q ∈ s.jpMap, q ∈ n.jpMap) &&
  match blockAt ctx n tgt with
  | none => false
  | some tb => s.varMap.all (fun p =>
      (decide (p ∈ n.varMap) && tb.params.toList.all (fun pr => avoids pr p.2)) ||
      (tb.params.toList.zip args.toList).any (fun q =>
        decide (p.2 = .reg q.1) && decide ((p.1, VarRep.reg q.2) ∈ n.varMap)))

/-- Some successor whose source code is `body` is reached through the jump `(tgt, args)`. -/
def armTo (ctx : LowerCtx) (n : LowerNode) (body : MonoCode) (tgt : BlockId)
    (args : Array VReg) : Bool :=
  n.succs.any (fun i =>
    match ctx.cert.nodes[i]? with
    | none => false
    | some s => decide (s.srcCode = body) && armCheck ctx n s tgt args)

theorem arm_sound {ctx : LowerCtx} {n : LowerNode} {body : MonoCode} {tgt : BlockId}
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

/-- Two-way dispatch shapes: `(register, then-body, else-body, then-edge, else-edge)`. The
    `then` side must cover every non-trapping scalar the `else` side does not. -/
def branchShape (alts : List (Nat × List MonoVar × MonoCode)) (dflt : Option MonoCode) (t : Term) :
    Option (VReg × MonoCode × MonoCode × (BlockId × Array VReg) × (BlockId × Array VReg)) :=
  match t, alts, dflt with
  | .br c tB tA eB eA, [(0, [], f), (1, [], b)], none => some (c, b, f, (tB, tA), (eB, eA))
  | .br c tB tA eB eA, [(0, [], f)], some b => some (c, b, f, (tB, tA), (eB, eA))
  | .brCmpImm .eq l imm tB tA eB eA, [(k, [], b)], some d =>
    if (signExt32 imm).toNat = k then some (l, b, d, (tB, tA), (eB, eA)) else none
  | .brCmpImm .eq l imm tB tA eB eA, [(k, [], b), (k2, [], d)], none =>
    if k ≠ k2 ∧ (signExt32 imm).toNat = k then some (l, b, d, (tB, tA), (eB, eA)) else none
  | .brCmpImm .ne l imm tB tA eB eA, [(k, [], b)], some d =>
    if (signExt32 imm).toNat = k then some (l, b, d, (eB, eA), (tB, tA)) else none
  | .brCmpImm .ne l imm tB tA eB eA, [(k, [], b), (k2, [], d)], none =>
    if k ≠ k2 ∧ (signExt32 imm).toNat = k then some (l, b, d, (eB, eA), (tB, tA)) else none
  | _, _, _ => none

theorem branchShape_sound {alts : List (Nat × List MonoVar × MonoCode)} {dflt : Option MonoCode}
    {t : Term} {r : VReg} {bT bF : MonoCode} {T E : BlockId × Array VReg}
    (h : branchShape alts dflt t = some (r, bT, bF, T, E)) (env : MonoEnv) (v : UInt64)
    (e' : MonoEnv) (b' : MonoCode) (hsel : selectAlt env alts dflt (.scalar v) = some (e', b'))
    (st : IRState) (hv : st.vregs r = v) :
    e' = env ∧ ((evalIRTerm t st = .jump T.1 T.2 ∧ b' = bT) ∨
      (evalIRTerm t st = .jump E.1 E.2 ∧ b' = bF)) := by
  unfold branchShape at h
  split at h
  next c tB tA eB eA f b =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    by_cases hz : v = 0
    · subst hz
      simp [selectAlt, bindAll] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      simp [evalIRTerm, hv]
    · have hz' : v.toNat ≠ 0 := fun he => hz (UInt64.toNat_inj.mp (by simpa using he))
      by_cases h1 : v.toNat = 1
      · simp [selectAlt, bindAll, h1] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        simp [evalIRTerm, hv, hz]
      · simp [selectAlt, Ne.symm hz', Ne.symm h1] at hsel
  next c tB tA eB eA f b =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    by_cases hz : v = 0
    · subst hz
      simp [selectAlt, bindAll] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      simp [evalIRTerm, hv]
    · have hz' : v.toNat ≠ 0 := fun he => hz (UInt64.toNat_inj.mp (by simpa using he))
      simp [selectAlt, Ne.symm hz'] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      simp [evalIRTerm, hv, hz]
  next l imm tB tA eB eA k b d =>
    by_cases hk : (signExt32 imm).toNat = k
    · simp only [hk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      by_cases hve : v = signExt32 imm
      · subst hve
        simp [selectAlt, bindAll, hk] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        simp [evalIRTerm, hv, CmpOp.evalU64]
      · have hne : v.toNat ≠ k := fun he => hve (UInt64.toNat_inj.mp (he.trans hk.symm))
        simp [selectAlt, Ne.symm hne] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        simp [evalIRTerm, hv, CmpOp.evalU64, hve]
    · simp [hk] at h
  next l imm tB tA eB eA k b k2 d =>
    split at h
    next hk =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      by_cases hve : v = signExt32 imm
      · subst hve
        simp [selectAlt, bindAll, hk.2] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        simp [evalIRTerm, hv, CmpOp.evalU64]
      · have hne : v.toNat ≠ k := fun he => hve (UInt64.toNat_inj.mp (he.trans hk.2.symm))
        by_cases h2 : v.toNat = k2
        · simp [selectAlt, bindAll, h2, hk.1] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          simp [evalIRTerm, hv, CmpOp.evalU64, hve]
        · simp [selectAlt, Ne.symm hne, Ne.symm h2] at hsel
    next => simp at h
  next l imm tB tA eB eA k b d =>
    by_cases hk : (signExt32 imm).toNat = k
    · simp only [hk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      by_cases hve : v = signExt32 imm
      · subst hve
        simp [selectAlt, bindAll, hk] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        simp [evalIRTerm, hv, CmpOp.evalU64]
      · have hne : v.toNat ≠ k := fun he => hve (UInt64.toNat_inj.mp (he.trans hk.symm))
        simp [selectAlt, Ne.symm hne] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        simp [evalIRTerm, hv, CmpOp.evalU64, hve]
    · simp [hk] at h
  next l imm tB tA eB eA k b k2 d =>
    split at h
    next hk =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      by_cases hve : v = signExt32 imm
      · subst hve
        simp [selectAlt, bindAll, hk.2] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        simp [evalIRTerm, hv, CmpOp.evalU64]
      · have hne : v.toNat ≠ k := fun he => hve (UInt64.toNat_inj.mp (he.trans hk.2.symm))
        by_cases h2 : v.toNat = k2
        · simp [selectAlt, bindAll, h2, hk.1] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          simp [evalIRTerm, hv, CmpOp.evalU64, hve]
        · simp [selectAlt, Ne.symm hne, Ne.symm h2] at hsel
    next => simp at h
  next => simp at h

/-- Decode scalar dispatch in source order. Only empty comparison blocks may extend a chain. -/
def switchChain? (f : Func) (r : VReg) :
    List (Nat × List MonoVar × MonoCode) → Option MonoCode → Term → Option (List (MonoCode × BlockId))
  | [], _, _ => none
  | (k, ps, body) :: rest, dflt, t =>
    match branchShape ((k, ps, body) :: rest) dflt t with
    | some (r', yes, no, T, E) =>
      if r = r' ∧ T.2 = #[] ∧ E.2 = #[] then some [(yes, T.1), (no, E.1)] else none
    | none =>
      match ps, t with
      | [], .brCmpImm .eq r' imm hit ys next ns =>
        if r = r' ∧ (signExt32 imm).toNat = k ∧ ys = #[] ∧ ns = #[] then
          match findBlock? f.blocks.toList next with
          | some nb =>
            if nb.params = #[] ∧ nb.stmts = #[] then
              (switchChain? f r rest dflt nb.term).map ((body, hit) :: ·)
            else none
          | none => none
        else none
      | _, _ => none

/-- An accepted decoder path executes only real IR jumps, with no source transitions. -/
theorem switchChain?_sound {f : Func} {r : VReg} {alts : List (Nat × List MonoVar × MonoCode)}
    {dflt : Option MonoCode} {t : Term} {arms : List (MonoCode × BlockId)}
    (h : switchChain? f r alts dflt t = some arms) {p : Program} {ic : IRCursor} {blk : Block}
    (hf : ic.func = f) (hb : findBlock? f.blocks.toList ic.bid = some blk)
    (ht : blk.term = t) (hnil : ic.stmts = [])
    (ha : ∀ a ∈ arms, ∃ tb, findBlock? f.blocks.toList a.2 = some tb ∧ tb.params = #[])
    (env : MonoEnv) (v : UInt64) (env' : MonoEnv) (body : MonoCode)
    (hs : selectAlt env alts dflt (.scalar v) = some (env', body)) (hv : ic.st.vregs r = v) :
    env' = env ∧ ∃ tgt tb, (body, tgt) ∈ arms ∧
      findBlock? f.blocks.toList tgt = some tb ∧ tb.params = #[] ∧
      IRSegs p ic { ic with bid := tgt, stmts := tb.stmts.toList } := by
  induction alts generalizing t arms ic blk with
  | nil => simp [switchChain?] at h
  | cons a rest ih =>
    obtain ⟨k, ps, b⟩ := a
    simp only [switchChain?] at h
    cases hshape : branchShape ((k, ps, b) :: rest) dflt t with
    | some sh =>
      obtain ⟨r', yes, no, T, E⟩ := sh
      simp only [hshape] at h
      split at h
      next hok =>
        obtain ⟨rfl, hT, hE⟩ := hok
        cases h
        obtain ⟨henv, hor⟩ := branchShape_sound hshape env v env' body hs ic.st hv
        refine ⟨henv, ?_⟩
        rcases hor with ⟨heval, rfl⟩ | ⟨heval, rfl⟩
        · obtain ⟨tb, htb, hp⟩ := ha (body, T.1) (by simp)
          refine ⟨T.1, tb, by simp, htb, hp, ?_⟩
          have hj : IRStep p ic (jumpCursor ic tb T.1 #[]) :=
            .jump hnil (hf ▸ hb) (by simpa [ht, hT] using heval) (hf ▸ htb) (by simp [hp])
          simpa [jumpCursor, hp, LowerProofs.bindBlockParams, bindParallelVals] using IRSegs.single hj
        · obtain ⟨tb, htb, hp⟩ := ha (body, E.1) (by simp)
          refine ⟨E.1, tb, by simp, htb, hp, ?_⟩
          have hj : IRStep p ic (jumpCursor ic tb E.1 #[]) :=
            .jump hnil (hf ▸ hb) (by simpa [ht, hE] using heval) (hf ▸ htb) (by simp [hp])
          simpa [jumpCursor, hp, LowerProofs.bindBlockParams, bindParallelVals] using IRSegs.single hj
      next => simp at h
    | none =>
      simp only [hshape] at h
      split at h
      next r' imm hit ys next ns =>
        split at h
        next hok =>
          obtain ⟨rfl, himm, rfl, rfl⟩ := hok
          cases hnb : findBlock? f.blocks.toList next with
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
                have hj : IRStep p ic (jumpCursor ic tb hit #[]) :=
                  .jump hnil (hf ▸ hb) (by simp [ht, evalIRTerm, hv, heq, CmpOp.evalU64])
                    (hf ▸ htb) (by simp [hparams])
                simpa [jumpCursor, hparams, LowerProofs.bindBlockParams, bindParallelVals] using IRSegs.single hj
              · have htag : k ≠ v.toNat := by
                  intro he
                  exact heq (UInt64.toNat_inj.mp (he.symm.trans himm.symm))
                have hsel : selectAlt env rest dflt (.scalar v) = some (env', body) := by
                  simpa [selectAlt, htag] using hs
                let ci : IRCursor := { ic with bid := next, stmts := [] }
                have hj : IRStep p ic ci := by
                  have hj0 : IRStep p ic (jumpCursor ic nb next #[]) :=
                    .jump hnil (hf ▸ hb) (by simp [ht, evalIRTerm, hv, heq, CmpOp.evalU64])
                      (hf ▸ hnb) (by simp [hp])
                  simpa [jumpCursor, ci, hp, hstmts, LowerProofs.bindBlockParams, bindParallelVals] using hj0
                obtain ⟨henv, tgt, tb, hm, htb, hparams, hrun⟩ :=
                  ih htail (ic := ci) hf hnb rfl rfl
                    (fun a ha' => ha a (List.mem_cons_of_mem _ ha')) hsel hv
                refine ⟨henv, tgt, tb, List.mem_cons_of_mem _ hm, htb, hparams, ?_⟩
                exact (IRSegs.single hj).trans hrun
            next => simp at h
        next => simp at h
      next => simp at h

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
  intro ks x ms ic cs hrel
  have hrel0 := hrel
  obtain ⟨code, env, k, mc, hms, hcode, _⟩ := hrel0
  subst hms
  subst hcode
  exact ⟨fun y hy => (noRet_noHalt hnr hy).elim, fun code' env' k' mc' hs =>
    h ks x env k mc ic cs hrel code' env' k' mc' hs⟩

theorem mem_zip_map {α β γ : Type} (f : β → γ) : ∀ (ps : List α) (bp : List β) (x : α) (r : γ),
    (x, r) ∈ ps.zip (bp.map f) → ∃ b, r = f b ∧ (x, b) ∈ ps.zip bp := by
  intro ps
  induction ps with
  | nil =>
    intro bp x r hm
    simp at hm
  | cons p ps ih =>
    intro bp x r hm
    cases bp with
    | nil => simp at hm
    | cons b0 bp =>
      rcases List.mem_cons.mp (List.zip_cons_cons ▸ hm) with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨b0, rfl, List.mem_cons_self ..⟩
      · obtain ⟨b, hb, hm'⟩ := ih bp x r h
        exact ⟨b, hb, List.mem_cons_of_mem _ hm'⟩

/-- Bool representations select the same alternative as their certified register word. -/
theorem selectAlt_boolReg {st : IRState} {r : VReg} {v : MonoVal}
    (hm : (VarRep.boolReg r).Matches st v) (env : MonoEnv)
    (alts : List (Nat × List MonoVar × MonoCode)) (dflt : Option MonoCode) :
    ∃ w, st.vregs r = w ∧ selectAlt env alts dflt v = selectAlt env alts dflt (.scalar w) := by
  cases v with
  | scalar w => exact ⟨w, hm.1, rfl⟩
  | ctor t fs =>
    obtain ⟨rfl, ht, hr⟩ := hm
    have ht' : t = 0 ∨ t = 1 := by omega
    rcases ht' with rfl | rfl
    all_goals exact ⟨_, hr, by simp [selectAlt]⟩
  | nat _ => simp [VarRep.Matches] at hm
  | erased => simp [VarRep.Matches] at hm

/-- The scrutinee register of a dynamic branch is dispatched through `Term.br` / `brCmpImm`. -/
def checkBranch (ctx : LowerCtx) (n : LowerNode) (d : MonoVar)
    (alts : List (Nat × List MonoVar × MonoCode)) (dflt : Option MonoCode) : Bool :=
  match n.varMap.lookup? d, termAt ctx n with
  | some (.reg r), some t | some (.boolReg r), some t =>
    match branchShape alts dflt t with
    | some (r', bT, bF, T, E) => r == r' && armTo ctx n bT T.1 T.2 && armTo ctx n bF E.1 E.2
    | none => false
  | _, _ => false

theorem checkBranch_sound {ctx : LowerCtx} {n : LowerNode} {d : MonoVar}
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
      | joinedPair _ _ _ => simp [hl] at h
      | ctorTag _ _ => simp [hl] at h

/-- A checked arm of a scalar chain has no parallel parameter writes. -/
def switchArm (ctx : LowerCtx) (n : LowerNode) (a : MonoCode × BlockId) : Bool :=
  armTo ctx n a.1 a.2 #[] &&
    match blockAt ctx n a.2 with
    | some tb => decide (tb.params = #[])
    | none => false

/-- Certify a complete scalar switch as one source control step. -/
def checkSwitchChain (ctx : LowerCtx) (n : LowerNode) (d : MonoVar)
    (alts : List (Nat × List MonoVar × MonoCode)) (dflt : Option MonoCode) : Bool :=
  match n.varMap.lookup? d, n.irLoc.func? ctx.target, termAt ctx n with
  | some (.reg r), some f, some t =>
    match switchChain? f r alts dflt t with
    | some arms => arms.all (switchArm ctx n)
    | none => false
  | _, _, _ => false

theorem switchArm_sound {ctx : LowerCtx} {n : LowerNode} {body : MonoCode} {tgt : BlockId}
    {ks : List CallFrameRel} {x : Input} {env : MonoEnv} {k : MonoKont} {mc : MonoMach}
    {ic : IRCursor} {cs : List IRCursor} {tb : Block}
    (hA : armTo ctx n body tgt #[] = true)
    (hrel : StateRel ctx n ks x (.running n.srcCode env k mc) ic cs)
    (hfind : findBlock? ic.func.blocks.toList tgt = some tb) (hp : tb.params = #[])
    (hrun : IRSegs ctx.target ic (jumpCursor ic tb tgt #[])) :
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
    refine jump_rel hrel hfind hloc hdep hbody.symm ?_ ?_ hrun
    · intro p hmem
      have hpn : p ∈ n.varMap := by simpa using hvm p hmem
      obtain ⟨val, hval, hmt⟩ := hv p hpn
      exact ⟨val, hval, by simpa [jumpCursor, hp, LowerProofs.bindBlockParams, bindParallelVals] using hmt⟩
    · simpa [jumpCursor, hp, LowerProofs.bindBlockParams, bindParallelVals] using jp_subset hjpsub hj

theorem checkSwitchChain_sound {ctx : LowerCtx} {n : LowerNode} {d : MonoVar}
    {alts : List (Nat × List MonoVar × MonoCode)} {dflt : Option MonoCode}
    (hc : n.srcCode = .cases d alts dflt) (h : checkSwitchChain ctx n d alts dflt = true) :
    NodeSimulation ctx n := by
  refine sim_intro (fun v hv => nomatch hc.symm.trans hv) ?_
  intro ks x env k mc ic cs hrel code' env' k' mc' hstep
  rw [hc] at hstep
  cases hstep with
  | casesTake hJ =>
    unfold checkSwitchChain at h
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
            obtain ⟨rfl, tgt, tb, hmem, hfind, hp, hrun⟩ :=
              switchChain?_sound hs hff (hff ▸ hblk) ht hnil ha env w env' code' hJ hmt
            have hA := (Bool.and_eq_true_iff.mp (h (code', tgt) hmem)).1
            apply switchArm_sound hA hrel (hff ▸ hfind) hp
            simpa [jumpCursor, hp, LowerProofs.bindBlockParams, bindParallelVals] using hrun
          | nat _ => exact absurd hmt (by simp [VarRep.Matches])
          | ctor _ _ => exact absurd hmt (by simp [VarRep.Matches])
          | erased => exact absurd hmt (by simp [VarRep.Matches])
        next => simp_all
    next => simp at h

/-! ## 4. Static constructor selection -/

/-- `cases` on a statically known constructor: zero IR steps, the single successor is the matching
    alternative (or the default), binders are bound to the statically known fields. -/
def checkFold (ctx : LowerCtx) (n : LowerNode) (d : MonoVar)
    (alts : List (Nat × List MonoVar × MonoCode)) (dflt : Option MonoCode) : Bool :=
  match n.varMap.lookup? d, n.succs with
  | some (.ctorTag tag fields), [i] =>
    match ctx.cert.nodes[i]? with
    | none => false
    | some s =>
      decide (s.irLoc = n.irLoc) && decide (Flow n s) &&
      decide (∀ q ∈ s.jpMap, q ∈ n.jpMap) &&
      match alts.find? (fun a => a.1 == tag) with
      | some (_, ps, b) =>
        decide (s.srcCode = b) && listNoDup ps && ps.length == fields.length &&
          s.varMap.all (fun p =>
            if p.1 ∈ ps then decide (p ∈ ps.zip fields) else decide (p ∈ n.varMap))
      | none =>
        match dflt with
        | some b => decide (s.srcCode = b) && s.varMap.all (fun p => decide (p ∈ n.varMap))
        | none => false
  | _, _ => false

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
      | joinedPair _ _ _ => simp [hl] at h

/-! ## 5. Join-point declaration -/

/-- Expand flattened IR arguments in source binder order. Only registers consume an IR slot. -/
def joinFields : List VarRep → List VReg → List VReg → Option (List VarRep)
  | [], [], [] => some []
  | .erased :: fs, bp, ar => (joinFields fs bp ar).map (.erased :: ·)
  | .reg r :: fs, b :: bp, a :: ar =>
    if r = b then (joinFields fs bp ar).map (.reg a :: ·) else none
  | .boolReg r :: fs, b :: bp, a :: ar =>
    if r = b then (joinFields fs bp ar).map (.boolReg a :: ·) else none
  | _, _, _ => none

/-- Expanded fields match the entry layout after the corresponding parallel register writes. -/
theorem joinFields_matches {st post : IRState} : ∀ (fs : List VarRep) (bp ar : List VReg)
    (fields : List VarRep) (vs : List MonoVal), joinFields fs bp ar = some fields →
    (∀ b a, (b, a) ∈ bp.zip ar → post.vregs b = st.vregs a) →
    VarRep.MatchesList st fields vs → VarRep.MatchesList post fs vs := by
  intro fs
  induction fs with
  | nil =>
    intro bp ar fields vs h _ hm
    cases bp
    all_goals cases ar
    all_goals simp only [joinFields, Option.some.injEq] at h
    all_goals first | contradiction | subst fields
    cases vs
    · trivial
    · exact False.elim hm
  | cons f fs ih =>
    intro bp ar fields vs h hz hm
    cases f with
    | erased =>
      obtain ⟨rest, hr, rfl⟩ := Option.map_eq_some_iff.mp h
      cases vs with
      | nil => simp [VarRep.MatchesList] at hm
      | cons v vs =>
        refine ⟨?_, ih bp ar rest vs hr hz hm.2⟩
        have hv := hm.1
        cases v
        all_goals simp_all only [VarRep.Matches]
    | reg r =>
      cases bp with
      | nil => simp [joinFields] at h
      | cons b bp =>
        cases ar with
        | nil => simp [joinFields] at h
        | cons a ar =>
          simp only [joinFields] at h
          split at h
          next he =>
            subst b
            obtain ⟨rest, hr, rfl⟩ := Option.map_eq_some_iff.mp h
            cases vs with
            | nil => simp [VarRep.MatchesList] at hm
            | cons v vs =>
              refine ⟨?_, ih bp ar rest vs hr ?_ hm.2⟩
              · have hv := hm.1
                cases v
                all_goals simp_all only [VarRep.Matches, hz r a (List.mem_cons_self ..)]
              · intro b a ha
                exact hz b a (List.mem_cons_of_mem _ ha)
          next he => simp at h
    | boolReg r =>
      cases bp with
      | nil => simp [joinFields] at h
      | cons b bp =>
        cases ar with
        | nil => simp [joinFields] at h
        | cons a ar =>
          simp only [joinFields] at h
          split at h
          next he =>
            subst b
            obtain ⟨rest, hr, rfl⟩ := Option.map_eq_some_iff.mp h
            cases vs with
            | nil => simp [VarRep.MatchesList] at hm
            | cons v vs =>
              refine ⟨?_, ih bp ar rest vs hr ?_ hm.2⟩
              · have hv := hm.1
                cases v
                all_goals simp_all only [VarRep.Matches, hz r a (List.mem_cons_self ..), and_self]
              · intro b a ha
                exact hz b a (List.mem_cons_of_mem _ ha)
          next he => simp at h
    | _ => simp [joinFields] at h

/-- The join entry node `i` is the body `jb`, sits at statement `0` of an existing block whose
    parameters are the join parameters (in order), and captures only live variables of `n`. -/
def jpEntryOK (ctx : LowerCtx) (n : LowerNode) (ps : List MonoVar) (jb : MonoCode)
    (i : Nat) : Bool :=
  match ctx.cert.nodes[i]? with
  | none => false
  | some e =>
    decide (e.srcCode = jb) && decide (∀ q ∈ e.jpMap, q ∈ n.jpMap) && listNoDup ps &&
    decide ((e.varMap.take ps.length).map Prod.fst = ps) &&
    e.varMap.all (fun p => decide (p.1 ∈ ps) || decide (p ∈ n.varMap)) &&
    decide (e.irLoc = ⟨n.irLoc.helperLabel?, e.irLoc.blockId, 0⟩) &&
    match blockAt ctx n e.irLoc.blockId with
    | none => false
    | some jbk => decide (joinFields ((e.varMap.take ps.length).map Prod.snd)
      jbk.params.toList jbk.params.toList = some ((e.varMap.take ps.length).map Prod.snd))

/-- `jp j ps jb body`: zero IR steps, the continuation node binds `j` to a valid entry node. -/
def checkJp (ctx : LowerCtx) (n : LowerNode) (j : MonoVar) (ps : List MonoVar)
    (jb body : MonoCode) : Bool :=
  match n.succs with
  | [i] =>
    match ctx.cert.nodes[i]? with
    | none => false
    | some s =>
      decide (s.srcCode = body) && decide (s.irLoc = n.irLoc) &&
      decide (Flow n s) &&
      decide (∀ p ∈ s.varMap, p ∈ n.varMap) && decide (∃ q ∈ s.jpMap, q.1 = j) &&
      s.jpMap.all (fun q => if q.1 = j then jpEntryOK ctx n ps jb q.2 else decide (q ∈ n.jpMap))
  | _ => false

theorem findJpIn_head (j : MonoVar) (jp : MonoJp) (jps : List (MonoVar × MonoJp)) :
    findJpIn ((j, jp) :: jps) j = some jp := by
  simp [findJpIn]

theorem findJpIn_tail (j q : MonoVar) (jp : MonoJp) (jps : List (MonoVar × MonoJp)) (h : q ≠ j) :
    findJpIn ((j, jp) :: jps) q = findJpIn jps q := by
  simp [findJpIn, Ne.symm h]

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

/-! ## 6. Join-point jump -/

/-- `jmp j args`: the IR terminator is `Term.jmp` to the block of `j`'s entry node, the arguments
    are registers holding `args`, the block parameters are pairwise distinct and are exactly the
    leading entries of the join node's `varMap`, and every other entry avoids all parameters. -/
def checkJmp (ctx : LowerCtx) (n : LowerNode) (j : MonoVar) (args : List MonoAtom) : Bool :=
  match termAt ctx n, n.jpMap.find? (fun q => q.1 == j) with
  | some (.jmp tgt irArgs), some q =>
    n.succs.contains q.2 &&
    match ctx.cert.nodes[q.2]?, blockAt ctx n tgt with
    | some s, some tb =>
      match joinFields ((s.varMap.take args.length).map Prod.snd) tb.params.toList irArgs.toList with
      | none => false
      | some fields =>
        edgeCheck ctx n s tgt irArgs && checkFields n.varMap args fields &&
        decide (fields.length = args.length) &&
        listNoDup ((s.varMap.take args.length).map Prod.fst) &&
        (s.varMap.drop args.length).all (fun p =>
          decide (p.1 ∉ (s.varMap.take args.length).map Prod.fst) &&
          tb.params.toList.all (fun pr => avoids pr p.2))
    | _, _ => false
  | _, _ => false

theorem checkJmp_sound {ctx : LowerCtx} {n : LowerNode} {j : MonoVar} {args : List MonoAtom}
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


/-- One joined-result arm binds the payload and the erased state field. -/
def joinedArm (ctx : LowerCtx) (n : LowerNode) (payload : VReg)
    (ps : List MonoVar) (body : MonoCode) (tgt : BlockId) : Bool :=
  listNoDup ps && decide (ps.length = 2) && n.succs.any fun i =>
    match ctx.cert.nodes[i]?, blockAt ctx n tgt with
    | some s, some tb =>
      decide (s.srcCode = body ∧ tb.params = #[]) && edgeCheck ctx n s tgt #[] &&
      decide (∀ q ∈ s.jpMap, q ∈ n.jpMap) && s.varMap.all (fun p =>
        if p.1 ∈ ps then decide (p ∈ ps.zip [.reg payload, .erased]) else decide (p ∈ n.varMap))
    | _, _ => false

/-- Dispatch a dynamic SvmStep using the actual zero-tag branch. -/
def checkJoinedStepCases (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.srcCode with
  | .cases d [(0, ps, okBody), (1, qs, errBody)] none =>
    match n.varMap.lookup? d, termAt ctx n with
    | some (.joinedStep tag payload), some (.brCmpImm .eq r imm ok ys err ns) =>
      decide (tag = r ∧ imm = 0 ∧ ys = #[] ∧ ns = #[]) &&
        joinedArm ctx n payload ps okBody ok && joinedArm ctx n payload qs errBody err
    | _, _ => false
  | _ => false

theorem joinedArm_sound {ctx : LowerCtx} {n : LowerNode} {payload : VReg}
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

theorem checkJoinedStepCases_sound {ctx : LowerCtx} {n : LowerNode}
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

/-- Match the ok arm of a dynamic 3-register pair join: binds `[pair(v1, v2), erased]`. -/
def joinedPairOkArm (ctx : LowerCtx) (n : LowerNode) (v1 v2 : VReg) (ps : List MonoVar)
    (body : MonoCode) (tgt : BlockId) : Bool :=
  listNoDup ps && decide (ps.length = 2) && n.succs.any fun i =>
    match ctx.cert.nodes[i]?, blockAt ctx n tgt with
    | some s, some tb =>
      decide (s.srcCode = body ∧ tb.params = #[]) && edgeCheck ctx n s tgt #[] &&
      decide (∀ q ∈ s.jpMap, q ∈ n.jpMap) && s.varMap.all (fun p =>
        if p.1 ∈ ps then
          decide (p ∈ ps.zip [.ctorTag LowerSource.pairTag [.reg v1, .reg v2], .erased])
        else decide (p ∈ n.varMap))
    | _, _ => false

/-- Dispatch a dynamic pair-valued SvmStep using the actual zero-tag branch. -/
def checkJoinedPairCases (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.srcCode with
  | .cases d [(0, ps, okBody), (1, qs, errBody)] none =>
    match n.varMap.lookup? d, termAt ctx n with
    | some (.joinedPair tag v1 v2), some (.brCmpImm .eq r imm ok ys err ns) =>
      decide (tag = r ∧ imm = 0 ∧ ys = #[] ∧ ns = #[]) &&
        joinedPairOkArm ctx n v1 v2 ps okBody ok && joinedArm ctx n v1 qs errBody err
    | _, _ => false
  | _ => false

theorem joinedPairOkArm_sound {ctx : LowerCtx} {n : LowerNode} {v1 v2 : VReg}
    {ps : List MonoVar} {body : MonoCode} {tgt : BlockId}
    {ks : List CallFrameRel} {x : Input} {env env' : MonoEnv} {k : MonoKont}
    {mc : MonoMach} {ic : IRCursor} {cs : List IRCursor} {t : Term}
    (hA : joinedPairOkArm ctx n v1 v2 ps body tgt = true)
    (hrel : StateRel ctx n ks x (.running n.srcCode env k mc) ic cs)
    (hbind : bindAll env ps
      [.ctor LowerSource.pairTag [.scalar (ic.st.vregs v1), .scalar (ic.st.vregs v2)], .erased] =
      some env')
    (hT : termAt ctx n = some t) (hE : evalIRTerm t ic.st = .jump tgt #[]) :
    ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
      StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
      StateRel ctx n' ks' x (.running body env' k mc) ic' cs' := by
  simp only [joinedPairOkArm, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hA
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
        exact bindAll_zip_matches ps [.ctorTag LowerSource.pairTag [.reg v1, .reg v2], .erased] _
          env env' hbind hnd (by simp [VarRep.MatchesList, VarRep.Matches]) p.1 p.2 hzip
      · have hmem' := hvars p hp
        simp only [hmem, ↓reduceIte, decide_eq_true_eq] at hmem'
        obtain ⟨v, he, hm⟩ := hv p hmem'
        exact ⟨v, (bindAll_not_mem ps _ env env' hbind hmem).trans he, hm⟩
    · rw [hst, bindAll_jps env ps _ env' hbind]
      exact jp_subset hjpsub hj
  next => contradiction

theorem checkJoinedPairCases_sound {ctx : LowerCtx} {n : LowerNode}
    (h : checkJoinedPairCases ctx n = true) : NodeSimulation ctx n := by
  unfold checkJoinedPairCases at h
  split at h
  next d ps okBody qs errBody hc =>
    split at h
    next tag v1 v2 r imm ok ys err ns hl ht =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl, rfl, rfl, rfl⟩, hok⟩, herr⟩ := h
      refine sim_intro (fun v hv => nomatch hc.symm.trans hv) ?_
      intro ks x env k mc ic cs hr code' env' k' mc' hs
      have hr0 := hr
      obtain ⟨_, _, _, _, hms, _, _, _, _, _, _, _, _, _, _, hv, _⟩ := hr0
      cases hms
      obtain ⟨v, he, hm⟩ := hv _ (lookup_mem hl)
      rw [hc] at hs
      cases hs with
      | casesTake htake =>
        have hzext : signExt32 0 = 0 := rfl
        by_cases hz : ic.st.vregs tag = 0
        · simp only [VarRep.Matches, hz, ↓reduceIte] at hm
          subst v
          simp [casesTarget, he, selectAlt] at htake
          obtain ⟨e, hb, rfl, rfl⟩ := htake
          exact joinedPairOkArm_sound hok hr hb ht (by simp [evalIRTerm, CmpOp.evalU64, hzext, hz])
        · simp only [VarRep.Matches, hz, ↓reduceIte] at hm
          subst v
          simp [casesTarget, he, selectAlt] at htake
          obtain ⟨e, hb, rfl, rfl⟩ := htake
          exact joinedArm_sound herr hr hb ht (by simp [evalIRTerm, CmpOp.evalU64, hzext, hz])
    next => contradiction
  next => contradiction

theorem ctor_pair_match {st : IRState} {tag : Nat} {rep : VarRep} {v : MonoVal}
    (hm : (VarRep.ctorTag tag [rep, .erased]).Matches st v) :
    ∃ a, v = .ctor tag [a, .erased] ∧ rep.Matches st a := by
  cases v
  all_goals try contradiction
  next t fs =>
    obtain ⟨rfl, hm⟩ := hm
    cases fs with
    | nil => contradiction
    | cons a fs =>
      cases fs with
      | nil => simp [VarRep.MatchesList] at hm
      | cons b fs =>
        cases fs with
        | cons _ _ => simp [VarRep.MatchesList] at hm
        | nil =>
          obtain ⟨ha, hb, _⟩ := hm
          cases b
          all_goals try contradiction
          next => exact ⟨a, rfl, ha⟩

/-- A folded two-parameter SvmStep join jumps directly to its statically selected arm. -/
def checkFoldedJoinedStepCases (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.srcCode with
  | .cases d alts _ =>
    match n.varMap.lookup? d, blockAt ctx n n.irLoc.blockId, termAt ctx n with
    | some (.ctorTag tag [.reg payload, .erased]), some b, some (.jmp tgt args) =>
      decide (args = #[] ∧ b.params.size = 2 ∧ b.stmts = #[] ∧ n.irLoc.stmtIdx = 0) &&
        match alts.find? (fun a => a.1 == tag) with
        | some (_, ps, body) => joinedArm ctx n payload ps body tgt
        | none => false
    | _, _, _ => false
  | _ => false

/-- Exact static constructor fields, without interpreting a dynamic joined tag. -/
theorem ctor_payload_match {st : IRState} {tag : Nat} {payload : VReg} {v : MonoVal}
    (hm : (VarRep.ctorTag tag [.reg payload, .erased]).Matches st v) :
    v = .ctor tag [.scalar (st.vregs payload), .erased] := by
  cases v
  all_goals try contradiction
  next t fs =>
    obtain ⟨rfl, hm⟩ := hm
    cases fs with
    | nil => contradiction
    | cons a fs =>
      cases fs with
      | nil => simp [VarRep.MatchesList] at hm
      | cons b fs =>
        cases fs with
        | cons _ _ => simp [VarRep.MatchesList] at hm
        | nil =>
          obtain ⟨ha, hb, _⟩ := hm
          cases a
          all_goals try contradiction
          next w =>
            cases b
            all_goals try contradiction
            next =>
              change st.vregs payload = w at ha
              subst w
              rfl

theorem checkFoldedJoinedStepCases_sound {ctx : LowerCtx} {n : LowerNode}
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

def checkFoldedBoolJoinedStepCases (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.srcCode with
  | .cases d alts _ =>
    match n.varMap.lookup? d, blockAt ctx n n.irLoc.blockId, termAt ctx n with
    | some (.ctorTag tag [.boolReg payload, .erased]), some b, some (.jmp tgt args) =>
      decide (args = #[] ∧ b.params.size = 2 ∧ b.stmts = #[] ∧ n.irLoc.stmtIdx = 0) &&
        match alts.find? (fun a => a.1 == tag) with
        | some (_, ps, body) => joinedArmWith true ctx n payload ps body tgt
        | none => false
    | _, _, _ => false
  | _ => false

theorem checkFoldedBoolJoinedStepCases_sound {ctx : LowerCtx} {n : LowerNode}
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

/-! ## 7. The control rule -/

/-- Control-flow lowering: static fold / dynamic branch, join-point declaration, join-point jump. -/
def checkControl (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .control &&
  match n.srcCode with
  | .cases d alts dflt =>
    checkFoldedBoolJoinedStepCases ctx n ||
      (checkFoldedJoinedStepCases ctx n || checkJoinedStepCases ctx n || checkJoinedPairCases ctx n) ||
      (checkFold ctx n d alts dflt || checkBranch ctx n d alts dflt || checkSwitchChain ctx n d alts dflt)
  | .jp j ps jb body => checkJp ctx n j ps jb body
  | .jmp j args => checkJmp ctx n j args
  | _ => false

theorem checkControl_sound : RuleSound checkControl := by
  intro ctx n h
  unfold checkControl at h
  obtain ⟨_, h⟩ := Bool.and_eq_true_iff.mp h
  cases hc : n.srcCode with
  | cases d alts dflt =>
    simp only [hc, Bool.or_eq_true] at h
    rcases h with (h | ((h | h) | h)) | (h | h) | h
    · exact checkFoldedBoolJoinedStepCases_sound h
    · exact checkFoldedJoinedStepCases_sound h
    · exact checkJoinedStepCases_sound h
    · exact checkJoinedPairCases_sound h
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

/-! ## 8. Kernel-checked witnesses -/

/-- Minimal context: source `mkProg code`, one entry function with the given blocks. -/
def mkCtx (code : MonoCode) (nodes : Array LowerNode) (blocks : Array Block) : LowerCtx :=
  { source := mkProg code, rodata := []
    target := { entry := { name := "control", params := #[0], blocks := blocks }
                rodata := ByteArray.empty }
    cert := { nodes := nodes, entry := 0, helpers := #[] } }

/-- Certificate node at `(block, stmt)` of the entry function, call depth `0`. -/
def mkNode (id : Nat) (code : MonoCode) (bid stmt : Nat) (vars : VarMap)
    (jps : List (MonoVar × Nat)) (succs : List Nat) (rule : LowerRule) : LowerNode :=
  { id := id, srcCode := code, irLoc := ⟨none, bid, stmt⟩, varMap := vars, jpMap := jps
    callDepth? := some 0, rule := rule, succs := succs }

/-! ### Diamond: a dynamic branch whose arms join with `10` and `20` -/

def armElse : MonoCode := .letBind 1 (.atom (.lit (.uint64 10))) (.jmp 5 [.var 1])
def armThen : MonoCode := .letBind 2 (.atom (.lit (.uint64 20))) (.jmp 5 [.var 2])
def diamondCases : MonoCode := .cases 0 [(0, [], armElse), (1, [], armThen)] none
def diamondCode : MonoCode := .jp 5 [3] (.ret 3) diamondCases

def diamondBlocks : Array Block := #[
  { id := 0, stmts := #[], term := .br 0 2 #[] 1 #[] },
  { id := 1, stmts := #[.constImm 1 10], term := .jmp 3 #[1] },
  { id := 2, stmts := #[.constImm 2 20], term := .jmp 3 #[2] },
  { id := 3, params := #[3], stmts := #[], term := .ret 3 }]

def dn0 : LowerNode := mkNode 0 diamondCode 0 0 [(0, .reg 0)] [] [1] .control
def dn1 : LowerNode := mkNode 1 diamondCases 0 0 [(0, .reg 0)] [(5, 6)] [2, 3] .control
def dn2 : LowerNode := mkNode 2 armThen 2 0 [(0, .reg 0)] [(5, 6)] [4] .val
def dn3 : LowerNode := mkNode 3 armElse 1 0 [(0, .reg 0)] [(5, 6)] [5] .val
def dn4 : LowerNode :=
  mkNode 4 (.jmp 5 [.var 2]) 2 1 [(2, .reg 2), (0, .reg 0)] [(5, 6)] [6] .control
def dn5 : LowerNode :=
  mkNode 5 (.jmp 5 [.var 1]) 1 1 [(1, .reg 1), (0, .reg 0)] [(5, 6)] [6] .control
def dn6 : LowerNode := mkNode 6 (.ret 3) 3 0 [(3, .reg 3)] [] [] .ret

def diamondNodes : Array LowerNode := #[dn0, dn1, dn2, dn3, dn4, dn5, dn6]
def diamondCtx : LowerCtx := mkCtx diamondCode diamondNodes diamondBlocks

/-- The join declaration, the dynamic branch and both `jmp` edges are accepted. -/
theorem diamond_ok :
    checkControl diamondCtx dn0 = true ∧ checkControl diamondCtx dn1 = true ∧
    checkControl diamondCtx dn4 = true ∧ checkControl diamondCtx dn5 = true := by decide

/-- The two incoming values are the distinct constants `10` and `20` (the arms materialize them
    into registers `1` and `2`, then jump to the join block with parameter `3`). -/
theorem diamond_values :
    (diamondBlocks[1]?.map (·.stmts)) = some #[.constImm 1 10] ∧
    (diamondBlocks[2]?.map (·.stmts)) = some #[.constImm 2 20] := ⟨rfl, rfl⟩

theorem diamond_simulation :
    NodeSimulation diamondCtx dn0 ∧ NodeSimulation diamondCtx dn1 ∧
    NodeSimulation diamondCtx dn4 ∧ NodeSimulation diamondCtx dn5 :=
  ⟨checkControl_sound _ _ diamond_ok.1, checkControl_sound _ _ diamond_ok.2.1,
    checkControl_sound _ _ diamond_ok.2.2.1, checkControl_sound _ _ diamond_ok.2.2.2⟩

/-- Production lowering compares tag zero with two explicit alternatives and no default. -/
def productionDiamondBlocks : Array Block :=
  diamondBlocks.set! 0 { id := 0, stmts := #[], term := .brCmpImm .eq 0 0 1 #[] 2 #[] }

def productionDiamondCtx : LowerCtx := mkCtx diamondCode diamondNodes productionDiamondBlocks

theorem production_diamond_ok :
    checkControl productionDiamondCtx dn0 = true ∧ checkControl productionDiamondCtx dn1 = true ∧
    checkControl productionDiamondCtx dn4 = true ∧ checkControl productionDiamondCtx dn5 = true := by
  decide

theorem production_diamond_simulation : NodeSimulation productionDiamondCtx dn1 :=
  checkControl_sound _ _ production_diamond_ok.2.1

/-! ### Two-register swap through `jmp` -/

def swapBody : MonoCode := .jmp 5 [.var 2, .var 1]
def swapJoin : MonoCode := .jp 5 [3, 4] (.ret 3) swapBody
def swapCode : MonoCode :=
  .letBind 1 (.atom (.lit (.uint64 10)))
    (.letBind 2 (.atom (.lit (.uint64 20))) swapJoin)

def swapBlocks : Array Block := #[
  { id := 0, stmts := #[.constImm 1 10, .constImm 2 20], term := .jmp 1 #[2, 1] },
  { id := 1, params := #[1, 2], stmts := #[], term := .ret 1 }]

def swapVars : VarMap := [(1, .reg 1), (2, .reg 2)]
def sn0 : LowerNode := mkNode 0 swapJoin 0 2 swapVars [] [1] .control
def sn1 : LowerNode := mkNode 1 swapBody 0 2 swapVars [(5, 2)] [2] .control
def sn2 : LowerNode := mkNode 2 (.ret 3) 1 0 [(3, .reg 1), (4, .reg 2)] [] [] .ret
def swapNodes : Array LowerNode := #[sn0, sn1, sn2,
  mkNode 3 swapCode 0 0 [(0, .reg 0)] [] [4] .val,
  mkNode 4 (.letBind 2 (.atom (.lit (.uint64 20))) swapJoin) 0 1
    [(1, .reg 1), (0, .reg 0)] [] [0] .val]
def swapCtx : LowerCtx :=
  { mkCtx swapCode swapNodes swapBlocks with cert := { nodes := swapNodes, entry := 3, helpers := #[] } }

/-- Both literal bindings connect the initialized entry to the checked join declaration. -/
theorem swap_prefix_ok :
    checkValue swapCtx swapNodes[3] = true ∧ checkValue swapCtx swapNodes[4] = true := by
  simp [checkValue, swapCtx, swapNodes, sn0, swapVars, mkCtx, mkNode, swapCode, swapJoin, swapBody,
    action?, IRLoc.func?, findBlock?, swapBlocks, Action.write, Action.input, avoids, jpProtected,
    jpClosure]
  decide

theorem swap_well_formed : checkMonoProgram swapCtx.source = true := by decide

theorem swap_halts (x : Input) : MonoHalts swapCtx.source [] x ⟨20, x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step .jpDef ?_
  refine .step (.jmp rfl) ?_
  exact .step (.retTop rfl) (.refl _)

theorem swap_ir_halts (x : Input) : IRHalts swapCtx.target x ⟨20, x.initMem, x.hostState⟩ := by
  refine ⟨2, ?_⟩
  unfold IRHaltsWithFuel evalIRProg
  simp [swapCtx, mkCtx, swapBlocks, evalIRProgBlocks, evalIRProgBlocks.evalIRProgStmts,
    evalIRStmt, evalIRTerm, initFuncIRState, findBlock?, LowerProofs.bindBlockParams, bindParallelVals,
    IRState.setVReg]

theorem swap_ok : checkControl swapCtx sn0 = true ∧ checkControl swapCtx sn1 = true := by decide

theorem swap_simulation : NodeSimulation swapCtx sn0 ∧ NodeSimulation swapCtx sn1 :=
  ⟨checkControl_sound _ _ swap_ok.1, checkControl_sound _ _ swap_ok.2⟩

/-- The accepted parallel binding of `#[1, 2]` from `#[2, 1]` really exchanges the registers. -/
theorem swap_exchanges (st : IRState) :
    (bindBlockParams #[1, 2] #[2, 1] st).vregs 1 = st.vregs 2 ∧
    (bindBlockParams #[1, 2] #[2, 1] st).vregs 2 = st.vregs 1 :=
  ⟨bpv_zip st.vregs [1, 2] [2, 1] st (by decide) 1 2 (by decide),
    bpv_zip st.vregs [1, 2] [2, 1] st (by decide) 2 1 (by decide)⟩

/-! ### Static constructor selection -/

def foldCases : MonoCode := .cases 1 [(0, [], .ret 0), (1, [7], .ret 7)] none
def foldCode : MonoCode := .letBind 1 (.ctor 1 [.lit (.uint64 9)]) foldCases
def foldRep : VarRep := .ctorTag 1 [.constScalar 9]
def fn0 : LowerNode := mkNode 0 foldCases 0 0 [(1, foldRep)] [] [1] .control
def fn1 : LowerNode := mkNode 1 (.ret 7) 0 0 [(7, .constScalar 9), (1, foldRep)] [] [] .ret
def foldBlocks : Array Block := #[{ id := 0, stmts := #[.constImm 0 9], term := .ret 0 }]
def foldNodes : Array LowerNode :=
  #[fn0, fn1, mkNode 2 foldCode 0 0 [(0, .reg 0)] [] [0] .layout]
def foldCtx : LowerCtx :=
  { mkCtx foldCode foldNodes foldBlocks with cert := { nodes := foldNodes, entry := 2, helpers := #[] } }

/-- Constructor construction connects the initialized entry to the checked static fold. -/
theorem fold_prefix_ok : checkLayout foldCtx foldNodes[2] = true := by decide

theorem fold_well_formed : checkMonoProgram foldCtx.source = true := by decide

theorem fold_halts (x : Input) : MonoHalts foldCtx.source [] x ⟨9, x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.casesTake rfl) ?_
  exact .step (.retTop rfl) (.refl _)

theorem fold_ir_halts (x : Input) : IRHalts foldCtx.target x ⟨9, x.initMem, x.hostState⟩ := by
  refine ⟨1, ?_⟩
  unfold IRHaltsWithFuel evalIRProg
  simp [foldCtx, mkCtx, foldBlocks, evalIRProgBlocks, evalIRProgBlocks.evalIRProgStmts,
    evalIRStmt, evalIRTerm, initFuncIRState, findBlock?, bindParallelVals, IRState.setVReg]

theorem fold_ok : checkControl foldCtx fn0 = true := by decide

theorem fold_simulation : NodeSimulation foldCtx fn0 := checkControl_sound _ _ fold_ok

/-- The bound field must be the statically known one. -/
theorem fold_wrong_field_rejected :
    checkControl (mkCtx foldCode #[fn0, { fn1 with varMap := [(7, .constScalar 8), (1, foldRep)] }]
      foldBlocks) fn0 = false := by decide

/-- A missing constructor field is rejected even when the successor drops every binder. -/
theorem fold_too_many_binders_rejected :
    checkControl (mkCtx foldCode #[fn0, { fn1 with varMap := [] }] foldBlocks)
      { fn0 with varMap := [(1, .ctorTag 1 [])] } = false := by decide

/-- An extra constructor field is rejected even when the successor drops every binder. -/
theorem fold_too_few_binders_rejected :
    checkControl (mkCtx foldCode #[fn0, { fn1 with varMap := [] }] foldBlocks)
      { fn0 with varMap := [(1, .ctorTag 1 [.constScalar 9, .constScalar 10])] } = false := by decide

/-! ### Rejections -/

/-- `jmp` to the wrong target block is rejected. -/
theorem jmp_wrong_target_rejected :
    checkControl (mkCtx diamondCode diamondNodes #[
      { id := 0, stmts := #[], term := .br 0 2 #[] 1 #[] },
      { id := 1, stmts := #[.constImm 1 10], term := .jmp 2 #[1] },
      { id := 2, stmts := #[.constImm 2 20], term := .jmp 3 #[2] },
      { id := 3, params := #[3], stmts := #[], term := .ret 3 }]) dn5 = false := by decide

/-- Duplicate block parameters make the parallel binding ill-defined and are rejected. -/
theorem jmp_duplicate_params_rejected :
    checkControl (mkCtx swapCode
      #[sn0, sn1, { sn2 with varMap := [(3, .reg 1), (4, .reg 1)] }] #[
      { id := 0, stmts := #[.constImm 1 10, .constImm 2 20], term := .jmp 1 #[2, 1] },
      { id := 1, params := #[1, 1], stmts := #[], term := .ret 1 }]) sn1 = false := by decide

/-- The join node must receive the arguments in the block-parameter order. -/
theorem jmp_swapped_param_order_rejected :
    checkControl (mkCtx swapCode
      #[sn0, sn1, { sn2 with varMap := [(3, .reg 2), (4, .reg 1)] }] swapBlocks) sn1 = false := by
  decide

/-- Exchanged alternatives do not match the branch edges. -/
theorem branch_swapped_arms_rejected :
    checkControl diamondCtx
      { dn1 with srcCode := .cases 0 [(0, [], armThen), (1, [], armElse)] none } = false := by
  decide

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerControl."

end LeanSVM.Compiler.LowerControl

#print axioms LeanSVM.Compiler.LowerControl.checkJoinedStepCases_sound

#print axioms LeanSVM.Compiler.LowerControl.ctor_payload_match

#print axioms LeanSVM.Compiler.LowerControl.checkFoldedJoinedStepCases_sound

#print axioms LeanSVM.Compiler.LowerControl.branchShape_sound

#print axioms LeanSVM.Compiler.LowerControl.switchChain?_sound

#print axioms LeanSVM.Compiler.LowerControl.switchArm_sound

#print axioms LeanSVM.Compiler.LowerControl.checkSwitchChain_sound

#print axioms LeanSVM.Compiler.LowerControl.joinFields_matches

#print axioms LeanSVM.Compiler.LowerControl.checkJp_sound

#print axioms LeanSVM.Compiler.LowerControl.checkJmp_sound

#print axioms LeanSVM.Compiler.LowerControl.selectAlt_boolReg
