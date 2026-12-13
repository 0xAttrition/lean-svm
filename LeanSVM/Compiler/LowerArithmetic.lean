import LeanSVM.Compiler.LowerValue
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler.LowerArithmetic

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerValue

attribute [local instance] instDecidableEqVarRep instDecidableEqMonoCode

/-! ## 1. Machine-word division / modulo primitives

Only fixed-width `UIntN.div` / `UIntN.mod` are accepted.  They act on `UInt64`-register words
after masking with `mask`, while the mathematical `Nat.sub` / `Nat.div` act on `.nat` values that never
live in a register, so they are rejected here. -/

/-- `(primitive, mask, isDiv)` of every guarded unsigned division / modulo. -/
def arithTable : List (Lean.Name × UInt64 × Bool) :=
  [ (wn "UInt8" "div", 0xFF, true), (wn "UInt8" "mod", 0xFF, false),
    (wn "UInt16" "div", 0xFFFF, true), (wn "UInt16" "mod", 0xFFFF, false),
    (wn "UInt32" "div", 0xFFFFFFFF, true), (wn "UInt32" "mod", 0xFFFFFFFF, false),
    (wn "UInt64" "div", 0xFFFFFFFFFFFFFFFF, true), (wn "UInt64" "mod", 0xFFFFFFFFFFFFFFFF, false) ]

/-- Exact source semantics: masked operands, `a / 0 = 0`, `a % 0 = a` (total Lean semantics). -/
def opFn (mask : UInt64) (isDiv : Bool) (a b : UInt64) : UInt64 :=
  if isDiv then (a &&& mask) / (b &&& mask) else (a &&& mask) % (b &&& mask)

theorem arithTable_sound : ∀ e ∈ arithTable,
    scalarBinOps.lookup e.1 = some (opFn e.2.1 e.2.2) := by
  intro e he
  simp only [arithTable, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

theorem evalPrim_arith {ro : MonoRodata} {fn : Lean.Name} {e : UInt64 × Bool}
    (he : ∃ nm, (nm, e) ∈ arithTable ∧ nm = fn) (a b : UInt64) (mc : MonoMach) :
    evalPrim ro fn [.scalar a, .scalar b] mc = .val (.scalar (opFn e.1 e.2 a b)) mc := by
  obtain ⟨nm, hm, rfl⟩ := he
  have := arithTable_sound (nm, e) hm
  simp only [evalPrim, this]

/-! ## 2. The diamond plan -/

/-- Registers and blocks of one guarded diamond. `eN`/`eD` are the (masked) operands consumed by
    the guard and by the division, and for full-width primitives they are the source registers. -/
structure Plan where
  isDiv : Bool
  mask : UInt64
  rNum : VReg
  rDen : VReg
  eN : VReg
  eD : VReg
  rM : VReg
  rZ : VReg
  rRes : VReg
  rOut : VReg
  bZ : BlockId
  bN : BlockId
  bJ : BlockId
  swapped : Bool

def Plan.narrow (p : Plan) : Bool := p.mask != 0xFFFFFFFFFFFFFFFF

/-- Mask the two source operands into fresh temporaries (narrow widths only). -/
def Plan.pre (p : Plan) : List Stmt :=
  if p.narrow then
    [.constImm p.rM p.mask, .binOp .and64 p.eN p.rNum p.rM, .binOp .and64 p.eD p.rDen p.rM]
  else []

def Plan.guard (p : Plan) : Term :=
  if p.swapped then .brCmpImm .ne p.eD 0 p.bN #[] p.bZ #[]
  else .brCmpImm .eq p.eD 0 p.bZ #[] p.bN #[]

def Plan.zStmts (p : Plan) : List Stmt := if p.isDiv then [.constImm p.rZ 0] else []

def Plan.zOut (p : Plan) : VReg := if p.isDiv then p.rZ else p.eN

def Plan.nzOp (p : Plan) : BinOp := if p.isDiv then .div64 else .mod64

/-- Every register the diamond may write. -/
def Plan.written (p : Plan) : List VReg :=
  (if p.narrow then [p.rM, p.eN, p.eD] else []) ++ [p.rZ, p.rRes, p.rOut]

/-- Operand registers: distinct temporaries when masked, the source registers otherwise. -/
def Plan.regsOk (p : Plan) : Bool :=
  if p.narrow then
    p.rM != p.rNum && p.rM != p.rDen && p.rM != p.eN && p.rM != p.eD && p.eN != p.eD &&
      p.eN != p.rDen
  else p.eN == p.rNum && p.eD == p.rDen

/-- Semantic content of a successful extraction. -/
structure Plan.Facts (ctx : LowerCtx) (n s : LowerNode) (p : Plan) : Prop where
  func : ∃ f, n.irLoc.func? ctx.target = some f ∧
    (∃ b0, findBlock? f.blocks.toList n.irLoc.blockId = some b0 ∧
      b0.stmts.toList.drop n.irLoc.stmtIdx = p.pre ∧ b0.term = p.guard) ∧
    (∃ zb, findBlock? f.blocks.toList p.bZ = some zb ∧ zb.params = #[] ∧
      zb.stmts.toList = p.zStmts ∧ zb.term = .jmp p.bJ #[p.zOut]) ∧
    (∃ nb, findBlock? f.blocks.toList p.bN = some nb ∧ nb.params = #[] ∧
      nb.stmts.toList = [.binOp p.nzOp p.rRes p.eN p.eD] ∧ nb.term = .jmp p.bJ #[p.rRes]) ∧
    (∃ jb, findBlock? f.blocks.toList p.bJ = some jb ∧ jb.params = #[p.rOut])
  loc : s.irLoc = ⟨n.irLoc.helperLabel?, p.bJ, 0⟩
  regs : p.regsOk = true

/-- Syntactic extraction of the plan from the actual IR blocks. -/
def zeroGuard? : Term → Option (BlockId × BlockId × VReg × Bool)
  | .brCmpImm .eq r imm z za nz na =>
    if imm = 0 ∧ za = #[] ∧ na = #[] then some (z, nz, r, false) else none
  | .brCmpImm .ne r imm nz na z za =>
    if imm = 0 ∧ za = #[] ∧ na = #[] then some (z, nz, r, true) else none
  | _ => none


/-- Register operands of the narrow-width masking prefix (`rM`, `rNum`, `rDen`). -/
def peekPre : List Stmt → VReg × VReg × VReg
  | [.constImm m _, .binOp _ _ a _, .binOp _ _ b _] => (m, a, b)
  | _ => (0, 0, 0)

/-- Division statement operands (`dst`, `lhs`). -/
def peekNz : List Stmt → VReg × VReg
  | [.binOp _ r l _] => (r, l)
  | _ => (0, 0)

def peekZ : List Stmt → VReg
  | [.constImm z _] => z
  | _ => 0

def peekOut : List VReg → VReg
  | [o] => o
  | _ => 0

/-- Assemble the plan from the actual blocks (every guessed register is re-validated). -/
def mkPlan (e : UInt64 × Bool) (pre : VReg × VReg × VReg) (nz : VReg × VReg) (z : VReg)
    (out : VReg) (eD : VReg) (bZ bN bJ : BlockId) (sw : Bool) : Plan :=
  { isDiv := e.2, mask := e.1, rNum := if e.1 != 0xFFFFFFFFFFFFFFFF then pre.2.1 else nz.2,
    rDen := if e.1 != 0xFFFFFFFFFFFFFFFF then pre.2.2 else eD, eN := nz.2, eD := eD, rM := pre.1,
    rZ := if e.2 then z else nz.1, rRes := nz.1, rOut := out, bZ := bZ, bN := bN, bJ := bJ,
    swapped := sw }

def Plan.ok (p : Plan) (n s : LowerNode) (b0 zb nb jb : Block) : Bool :=
  decide (b0.stmts.toList.drop n.irLoc.stmtIdx = p.pre ∧ b0.term = p.guard ∧ zb.params = #[] ∧
    zb.stmts.toList = p.zStmts ∧ zb.term = .jmp p.bJ #[p.zOut] ∧ nb.params = #[] ∧
    nb.stmts.toList = [.binOp p.nzOp p.rRes p.eN p.eD] ∧ nb.term = .jmp p.bJ #[p.rRes] ∧
    jb.params = #[p.rOut] ∧ s.irLoc = ⟨n.irLoc.helperLabel?, p.bJ, 0⟩) && p.regsOk

def extract (ctx : LowerCtx) (n s : LowerNode) (e : UInt64 × Bool) : Option Plan :=
  match n.irLoc.func? ctx.target with
  | none => none
  | some f =>
  match findBlock? f.blocks.toList n.irLoc.blockId with
  | none => none
  | some b0 =>
  match zeroGuard? b0.term with
  | none => none
  | some (bZ, bN, eD, sw) =>
  match findBlock? f.blocks.toList bZ, findBlock? f.blocks.toList bN,
    findBlock? f.blocks.toList s.irLoc.blockId with
  | some zb, some nb, some jb =>
    if (mkPlan e (peekPre (b0.stmts.toList.drop n.irLoc.stmtIdx)) (peekNz nb.stmts.toList)
        (peekZ zb.stmts.toList) (peekOut jb.params.toList) eD bZ bN s.irLoc.blockId sw).ok
        n s b0 zb nb jb then
      some (mkPlan e (peekPre (b0.stmts.toList.drop n.irLoc.stmtIdx)) (peekNz nb.stmts.toList)
        (peekZ zb.stmts.toList) (peekOut jb.params.toList) eD bZ bN s.irLoc.blockId sw)
    else none
  | _, _, _ => none

theorem extract_sound {ctx : LowerCtx} {n s : LowerNode} {e : UInt64 × Bool} {p : Plan}
    (h : extract ctx n s e = some p) : p.Facts ctx n s ∧ p.isDiv = e.2 ∧ p.mask = e.1 := by
  unfold extract at h
  split at h
  · contradiction
  next f hf =>
  split at h
  · contradiction
  next b0 hb0 =>
  split at h
  · contradiction
  next bZ bN eD sw hg =>
  split at h
  next zb nb jb hz hn hj =>
    split at h
    next hok =>
      injection h with hp
      subst hp
      simp only [Plan.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, h11⟩ := hok
      refine ⟨⟨⟨f, hf, ⟨b0, hb0, h1, h2⟩, ⟨zb, hz, h3, h4, h5⟩, ⟨nb, hn, h6, h7, h8⟩,
        ⟨jb, hj, h9⟩⟩, h10, h11⟩, rfl, rfl⟩
    · contradiction
  · contradiction

/-! ## 3. Register-write footprints -/

/-- `st'` is `st` after parallel register writes confined to `ws`. -/
def Writes (ws : List VReg) (st st' : IRState) : Prop :=
  ∃ W : List (VReg × UInt64), st' = bindParallelVals st W ∧ ∀ w ∈ W, w.1 ∈ ws

theorem bindParallelVals_append (st : IRState) (a b : List (VReg × UInt64)) :
    bindParallelVals st (a ++ b) = bindParallelVals (bindParallelVals st a) b := by
  induction a generalizing st with
  | nil => rfl
  | cons x a ih => exact ih _

theorem Writes.refl (ws : List VReg) (st : IRState) : Writes ws st st := ⟨[], rfl, by simp⟩

theorem Writes.set {ws : List VReg} {st : IRState} {r : VReg} (h : r ∈ ws) (v : UInt64) :
    Writes ws st (st.setVReg r v) :=
  ⟨[(r, v)], rfl, by simpa using h⟩

theorem Writes.trans {ws : List VReg} {a b c : IRState} (h1 : Writes ws a b) (h2 : Writes ws b c) :
    Writes ws a c := by
  obtain ⟨W1, rfl, hW1⟩ := h1
  obtain ⟨W2, rfl, hW2⟩ := h2
  refine ⟨W1 ++ W2, (bindParallelVals_append _ _ _).symm, ?_⟩
  intro w hw
  rcases List.mem_append.mp hw with h | h
  · exact hW1 w h
  · exact hW2 w h

theorem Writes.mono {ws ws' : List VReg} (hs : ∀ r ∈ ws, r ∈ ws') {a b : IRState}
    (h : Writes ws a b) : Writes ws' a b := by
  obtain ⟨W, rfl, hW⟩ := h
  exact ⟨W, rfl, fun w hw => hs _ (hW w hw)⟩

theorem Writes.params {ps : Array VReg} {args : Array VReg} {st : IRState} :
    Writes ps.toList st (bindBlockParams ps args st) := by
  refine ⟨_, rfl, ?_⟩
  intro w hw
  exact (List.of_mem_zip hw).1

theorem Writes.mem {ws : List VReg} {a b : IRState} (h : Writes ws a b) :
    b.mem = a.mem ∧ b.stackPtr = a.stackPtr ∧ b.rodataBytes = a.rodataBytes := by
  obtain ⟨W, rfl, _⟩ := h
  simp

theorem Writes.matches {ws : List VReg} {a b : IRState} (h : Writes ws a b) {rep : VarRep}
    {v : MonoVal} (hav : ∀ r ∈ ws, avoids r rep = true) (hm : rep.Matches a v) :
    rep.Matches b v := by
  obtain ⟨W, rfl, hW⟩ := h
  induction W generalizing a with
  | nil => exact hm
  | cons w W ih =>
    exact ih (action_preserves (.imm w.1 w.2) a rep v (hav _ (hW w List.mem_cons_self)) hm)
      (fun x hx => hW x (List.mem_cons_of_mem _ hx))

theorem Writes.jp {ctx : LowerCtx} {ws : List VReg} {a b : IRState} (h : Writes ws a b)
    {roots : List (MonoVar × Nat)} {jps : List (MonoVar × MonoJp)}
    (hp : ∀ r ∈ ws, jpProtected ctx r roots) (hj : JpEnvRel ctx roots jps a) :
    JpEnvRel ctx roots jps b := by
  obtain ⟨W, rfl, hW⟩ := h
  induction W generalizing a with
  | nil => exact hj
  | cons w W ih =>
    exact ih (jp_write (hp _ (hW w List.mem_cons_self)) hj w.2)
      (fun x hx => hW x (List.mem_cons_of_mem _ hx))

/-! ## 4. Executing the diamond -/

theorem guard_eval (p : Plan) (st : IRState) :
    evalIRTerm p.guard st =
      if st.vregs p.eD = 0 then .jump p.bZ #[] else .jump p.bN #[] := by
  have h0 : signExt32 0 = 0 := rfl
  unfold Plan.guard
  cases p.swapped
  all_goals simp [evalIRTerm, CmpOp.evalU64, h0]

theorem and_max (a : UInt64) : a &&& 0xFFFFFFFFFFFFFFFF = a := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and]
  have h : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
  rw [h, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt a.toNat_lt

theorem eval_and64 (d l r : VReg) (st : IRState) :
    evalIRStmt (.binOp .and64 d l r) st = some (st.setVReg d (st.vregs l &&& st.vregs r)) := by
  have h1 : (BinOp.and64 == BinOp.div64) = false := rfl
  have h2 : (BinOp.and64 == BinOp.mod64) = false := rfl
  have h3 : (BinOp.and64 == BinOp.div32) = false := rfl
  have h4 : (BinOp.and64 == BinOp.mod32) = false := rfl
  simp [evalIRStmt, h1, h2, h3, h4, evalBinOp, evalAlu64, BinOp.is32, BinOp.toAluOp]

theorem eval_div64 (d l r : VReg) (st : IRState) (h : st.vregs r ≠ 0) :
    evalIRStmt (.binOp .div64 d l r) st = some (st.setVReg d (st.vregs l / st.vregs r)) := by
  have h3 : (BinOp.div64 == BinOp.div32) = false := rfl
  have h4 : (BinOp.div64 == BinOp.mod32) = false := rfl
  simp [evalIRStmt, h3, h4, h, evalBinOp, evalAlu64, BinOp.is32, BinOp.toAluOp]

theorem eval_mod64 (d l r : VReg) (st : IRState) (h : st.vregs r ≠ 0) :
    evalIRStmt (.binOp .mod64 d l r) st = some (st.setVReg d (st.vregs l % st.vregs r)) := by
  have h3 : (BinOp.mod64 == BinOp.div32) = false := rfl
  have h4 : (BinOp.mod64 == BinOp.mod32) = false := rfl
  simp [evalIRStmt, h3, h4, h, evalBinOp, evalAlu64, BinOp.is32, BinOp.toAluOp]

theorem pre_run (p : Plan) (T : Program) (ic : IRCursor) (hs : ic.stmts = p.pre)
    (hreg : p.regsOk = true) {a b : UInt64} (ha : ic.st.vregs p.rNum = a)
    (hb : ic.st.vregs p.rDen = b) :
    ∃ c1 : IRCursor, IRSegs T ic c1 ∧ c1.stmts = [] ∧ c1.func = ic.func ∧ c1.bid = ic.bid ∧
      c1.env = ic.env ∧ Writes p.written ic.st c1.st ∧ c1.st.vregs p.eN = a &&& p.mask ∧
      c1.st.vregs p.eD = b &&& p.mask := by
  by_cases hn : p.narrow = true
  · have hpre : p.pre = [.constImm p.rM p.mask, .binOp .and64 p.eN p.rNum p.rM,
        .binOp .and64 p.eD p.rDen p.rM] := by simp [Plan.pre, hn]
    simp only [Plan.regsOk, hn, ite_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hreg
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hreg
    rw [hpre] at hs
    let s1 := ic.st.setVReg p.rM p.mask
    let s2 := s1.setVReg p.eN (a &&& p.mask)
    let s3 := s2.setVReg p.eD (b &&& p.mask)
    refine ⟨{ ic with stmts := [], st := s3 }, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · refine .step (.plain (s := .constImm p.rM p.mask) hs rfl rfl) ?_
      refine .step (.plain (s := .binOp .and64 p.eN p.rNum p.rM) (st1 := s2) rfl rfl ?_) ?_
      · simp [eval_and64, s1, s2, Ne.symm h1, ha]
      refine .step (.plain (s := .binOp .and64 p.eD p.rDen p.rM) (st1 := s3) rfl rfl ?_) (.refl _)
      simp [eval_and64, s1, s2, s3, Ne.symm h2, Ne.symm h6, h3, hb]
    · exact (((Writes.refl _ _).trans (Writes.set (by simp [Plan.written, hn]) _)).trans
        (Writes.set (by simp [Plan.written, hn]) _)).trans (Writes.set (by simp [Plan.written, hn]) _)
    · simp [s3, s2, s1, h5]
    · simp [s3]
  · have hpre : p.pre = [] := by simp [Plan.pre, hn]
    have hm : p.mask = 0xFFFFFFFFFFFFFFFF := by simpa [Plan.narrow] using hn
    have hn' : p.narrow = false := by simpa using hn
    simp only [Plan.regsOk, hn', Bool.false_eq_true, ite_false, Bool.and_eq_true,
      beq_iff_eq] at hreg
    refine ⟨ic, .refl _, hs.trans hpre, rfl, rfl, rfl, Writes.refl _ _, ?_, ?_⟩
    · rw [hreg.1, hm, and_max, ha]
    · rw [hreg.2, hm, and_max, hb]

/-- Unconditional jump into a block without parameters. -/
theorem jump_empty (T : Program) (c : IRCursor) (blk tb : Block) (tgt : BlockId)
    (hs : c.stmts = []) (hb : findBlock? c.func.blocks.toList c.bid = some blk)
    (he : evalIRTerm blk.term c.st = .jump tgt #[])
    (ht : findBlock? c.func.blocks.toList tgt = some tb) (hp : tb.params = #[]) :
    IRStep T c { c with bid := tgt, stmts := tb.stmts.toList } := by
  have h := IRStep.jump (p := T) hs hb he ht (by simp [hp])
  have e : bindBlockParams tb.params #[] c.st = c.st := by
    rw [hp]
    rfl
  rw [e] at h
  exact h

/-- Final jump into the join block, binding its single parameter. -/
theorem jump_out (T : Program) (c : IRCursor) (blk jb : Block) (bJ : BlockId) (x rOut : VReg)
    (hs : c.stmts = []) (hb : findBlock? c.func.blocks.toList c.bid = some blk)
    (ht : blk.term = .jmp bJ #[x]) (hj : findBlock? c.func.blocks.toList bJ = some jb)
    (hp : jb.params = #[rOut]) :
    ∃ c' : IRCursor, IRStep T c c' ∧ c'.func = c.func ∧ c'.bid = bJ ∧ c'.stmts = jb.stmts.toList ∧
      c'.env = c.env ∧ Writes [rOut] c.st c'.st ∧ c'.st.vregs rOut = c.st.vregs x := by
  have h := IRStep.jump (p := T) (args := #[x]) (tgt := bJ) hs hb (by simp [ht, evalIRTerm]) hj
    (by simp [hp])
  refine ⟨_, h, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · show Writes [rOut] c.st (LowerProofs.bindBlockParams jb.params #[x] c.st)
    rw [hp]
    exact Writes.params (ps := #[rOut]) (args := #[x]) (st := c.st)
  · show (LowerProofs.bindBlockParams jb.params #[x] c.st).vregs rOut = _
    rw [hp]
    simp [LowerProofs.bindBlockParams, bindParallelVals]

theorem diamond_run (p : Plan) (T : Program) (ic : IRCursor) (b0 zb nb jb : Block)
    (hb0 : findBlock? ic.func.blocks.toList ic.bid = some b0) (hs : ic.stmts = p.pre)
    (hterm : b0.term = p.guard)
    (hz : findBlock? ic.func.blocks.toList p.bZ = some zb) (hzp : zb.params = #[])
    (hzs : zb.stmts.toList = p.zStmts) (hzt : zb.term = .jmp p.bJ #[p.zOut])
    (hn : findBlock? ic.func.blocks.toList p.bN = some nb) (hnp : nb.params = #[])
    (hns : nb.stmts.toList = [.binOp p.nzOp p.rRes p.eN p.eD])
    (hnt : nb.term = .jmp p.bJ #[p.rRes])
    (hj : findBlock? ic.func.blocks.toList p.bJ = some jb) (hjp : jb.params = #[p.rOut])
    (hreg : p.regsOk = true) {a b : UInt64} (ha : ic.st.vregs p.rNum = a)
    (hb : ic.st.vregs p.rDen = b) :
    ∃ ic' : IRCursor, IRSegs T ic ic' ∧ ic'.func = ic.func ∧ ic'.bid = p.bJ ∧
      ic'.stmts = jb.stmts.toList ∧ ic'.env = ic.env ∧ Writes p.written ic.st ic'.st ∧
      ic'.st.vregs p.rOut = opFn p.mask p.isDiv a b := by
  obtain ⟨c1, hseg, hc1s, hc1f, hc1b, hc1e, hw1, hN, hD⟩ := pre_run p T ic hs hreg ha hb
  have hb1 : findBlock? c1.func.blocks.toList c1.bid = some b0 := by simpa [hc1f, hc1b] using hb0
  have hOut : p.rOut ∈ p.written := by simp [Plan.written]
  by_cases hd : c1.st.vregs p.eD = 0
  · have hev : evalIRTerm b0.term c1.st = .jump p.bZ #[] := by
      simp [hterm, guard_eval, hd]
    have hst := jump_empty T c1 b0 zb p.bZ hc1s hb1 hev (by simpa [hc1f] using hz) hzp
    let c2 : IRCursor := { c1 with bid := p.bZ, stmts := zb.stmts.toList }
    have hbz : findBlock? c2.func.blocks.toList c2.bid = some zb := by
      show findBlock? c1.func.blocks.toList p.bZ = some zb
      rw [hc1f]
      exact hz
    have hbj : findBlock? c2.func.blocks.toList p.bJ = some jb := by
      show findBlock? c1.func.blocks.toList p.bJ = some jb
      rw [hc1f]
      exact hj
    have hdz : b &&& p.mask = 0 := hD.symm.trans hd
    cases hdiv : p.isDiv
    · have hz0 : c2.stmts = [] := by
        show zb.stmts.toList = []
        rw [hzs]
        simp [Plan.zStmts, hdiv]
      obtain ⟨c3, hjs, hf3, hb3, hs3, he3, hw3, hv3⟩ :=
        jump_out T c2 zb jb p.bJ p.eN p.rOut hz0 hbz (by simp [hzt, Plan.zOut, hdiv]) hbj hjp
      refine ⟨c3, hseg.trans (.step hst (.single hjs)), ?_, hb3, hs3, ?_, ?_, ?_⟩
      · exact hf3.trans hc1f
      · rw [he3]
        exact hc1e
      · exact hw1.trans (hw3.mono (by simp [Plan.written]))
      · rw [hv3]
        show c1.st.vregs p.eN = _
        simp [hN, opFn, hdz]
    · have hz1 : c2.stmts = [.constImm p.rZ 0] := by
        show zb.stmts.toList = _
        rw [hzs]
        simp [Plan.zStmts, hdiv]
      let c3 : IRCursor := { c2 with stmts := [], st := c1.st.setVReg p.rZ 0 }
      have hb3 : findBlock? c3.func.blocks.toList c3.bid = some zb := hbz
      have hbj3 : findBlock? c3.func.blocks.toList p.bJ = some jb := hbj
      obtain ⟨c4, hjs, hf4, hb4, hs4, he4, hw4, hv4⟩ :=
        jump_out T c3 zb jb p.bJ p.rZ p.rOut rfl hb3 (by simp [hzt, Plan.zOut, hdiv]) hbj3 hjp
      refine ⟨c4, hseg.trans (.step hst (.step (.plain (s := .constImm p.rZ 0) hz1 rfl rfl)
        (.single hjs))), ?_, hb4, hs4, ?_, ?_, ?_⟩
      · exact hf4.trans hc1f
      · rw [he4]
        exact hc1e
      · exact hw1.trans ((Writes.set (by simp [Plan.written]) 0).trans
          (hw4.mono (by simp [Plan.written])))
      · rw [hv4]
        simp [c3, opFn, hdz]
  · have hev : evalIRTerm b0.term c1.st = .jump p.bN #[] := by
      simp [hterm, guard_eval, hd]
    have hst := jump_empty T c1 b0 nb p.bN hc1s hb1 hev (by simpa [hc1f] using hn) hnp
    let c2 : IRCursor := { c1 with bid := p.bN, stmts := nb.stmts.toList }
    have hbn : findBlock? c2.func.blocks.toList c2.bid = some nb := by
      show findBlock? c1.func.blocks.toList p.bN = some nb
      rw [hc1f]
      exact hn
    have hbj : findBlock? c2.func.blocks.toList p.bJ = some jb := by
      show findBlock? c1.func.blocks.toList p.bJ = some jb
      rw [hc1f]
      exact hj
    have hres : ∃ r : UInt64, r = opFn p.mask p.isDiv a b ∧
        evalIRStmt (.binOp p.nzOp p.rRes p.eN p.eD) c1.st = some (c1.st.setVReg p.rRes r) := by
      cases hdiv : p.isDiv
      · refine ⟨_, rfl, ?_⟩
        simp only [Plan.nzOp, hdiv, Bool.false_eq_true, ite_false]
        rw [eval_mod64 _ _ _ _ hd, hN, hD]
        simp [opFn]
      · refine ⟨_, rfl, ?_⟩
        simp only [Plan.nzOp, hdiv, ite_true]
        rw [eval_div64 _ _ _ _ hd, hN, hD]
        simp [opFn]
    obtain ⟨r, hr, hev3⟩ := hres
    let c3 : IRCursor := { c2 with stmts := [], st := c1.st.setVReg p.rRes r }
    have hb3 : findBlock? c3.func.blocks.toList c3.bid = some nb := hbn
    have hbj3 : findBlock? c3.func.blocks.toList p.bJ = some jb := hbj
    obtain ⟨c4, hjs, hf4, hb4, hs4, he4, hw4, hv4⟩ :=
      jump_out T c3 nb jb p.bJ p.rRes p.rOut rfl hb3 hnt hbj3 hjp
    refine ⟨c4, hseg.trans (.step hst (.step (.plain (s := .binOp p.nzOp p.rRes p.eN p.eD)
      (rest := []) hns rfl hev3) (.single hjs))), ?_, hb4, hs4, ?_, ?_, ?_⟩
    · exact hf4.trans hc1f
    · rw [he4]
      exact hc1e
    · exact hw1.trans ((Writes.set (by simp [Plan.written]) r).trans
        (hw4.mono (by simp [Plan.written])))
    · rw [hv4]
      simp [c3, hr]

/-! ## 5. The validator and its soundness -/

mutual
/-- Structurally recursive (kernel-reducible) variant of `avoids`. -/
def avoidsB (r : VReg) : VarRep → Bool
  | .joinedStep t p => r != t && r != p
  | .joinedPair t x y => r != t && r != x && r != y
  | .reg s | .boolReg s => r != s
  | .ctorTag _ fs => avoidsListB r fs
  | _ => true
def avoidsListB (r : VReg) : List VarRep → Bool
  | [] => true
  | f :: fs => avoidsB r f && avoidsListB r fs
end

theorem avoidsB_sound (r : VReg) (rep : VarRep) : avoidsB r rep = true → avoids r rep = true := by
  induction rep using VarRep.rec
    (motive_2 := fun fs => avoidsListB r fs = true → fs.all (avoids r) = true)
  all_goals simp_all [avoidsB, avoidsListB, avoids]

/-- Validate one guarded unsigned division / modulo diamond `letBind dst (UIntN.div/mod a b)`:
    the entry block zero-guards the (masked) denominator, the zero branch yields `0` (div) or the
    masked numerator (mod), the non-zero branch runs the trapping IR op only on a proven non-zero
    denominator, and every live variable survives all written registers. -/
def checkArithmeticDiamond (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .arithDiamond && match n.srcCode, n.succs with
  | .letBind dst (.app fn [a0, a1]) body, [j] =>
    (findDecl ctx.source fn).isNone &&
    match ctx.cert.nodes[j]?, arithTable.find? (fun t => t.1 == fn) with
    | some s, some t =>
      match extract ctx n s t.2 with
      | none => false
      | some p =>
        decide (ValueRel n.varMap a0 (.reg p.rNum)) && decide (ValueRel n.varMap a1 (.reg p.rDen)) &&
        decide (∃ q ∈ s.varMap, q.1 = dst) && decide (s.srcCode = body) &&
        decide (Flow n s) &&
        decide (∀ q ∈ s.jpMap, q ∈ n.jpMap) &&
        p.written.all (fun r => decide (jpProtected ctx r s.jpMap)) &&
        s.varMap.all (fun q =>
          if q.1 = dst then decide (q.2 = .reg p.rOut)
          else decide (q ∈ n.varMap) && p.written.all (fun r => avoidsB r q.2))
    | _, _ => false
  | _, _ => false

theorem scalar_of_reg {st : IRState} {r : VReg} {v : MonoVal} (h : (VarRep.reg r).Matches st v) :
    v = .scalar (st.vregs r) := by
  cases v
  all_goals simp_all [VarRep.Matches]

theorem checkArithmeticDiamond_sound : RuleSound checkArithmeticDiamond := by
  intro ctx n h
  simp only [checkArithmeticDiamond, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  next dst fn a0 a1 body j hcode hsucc =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hdecl, h⟩ := h
    split at h
    next s t hs ht =>
      split at h
      · contradiction
      next p hp =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨hv0, hv1⟩, hdst⟩, hbody⟩, hdepth⟩, hjps⟩, hprot⟩, hvars⟩ := h
        obtain ⟨⟨⟨f, hf, ⟨b0, hb0, hpre, hterm⟩, ⟨zb, hz, hzp, hzs, hzt⟩, ⟨nb, hn, hnp, hns, hnt⟩,
          ⟨jb, hj, hjp⟩⟩, hloc, hregs⟩, hdiv, hmask⟩ := extract_sound hp
        have hfn : findDecl ctx.source fn = none := Option.isNone_iff_eq_none.mp hdecl
        have hmem := List.mem_of_find?_eq_some ht
        have hbt := List.find?_some ht
        have hbeq : t.1 = fn := eq_of_beq hbt
        have hprim : ∃ nm, (nm, (p.mask, p.isDiv)) ∈ arithTable ∧ nm = fn := by
          refine ⟨t.1, ?_, hbeq⟩
          rw [hmask, hdiv]
          exact hmem
        intro ks x ms ic cs hrel
        obtain ⟨code, env, k, mc, hms, hc, hk, hd, hF, hB, ⟨blk, hblk, hstmts⟩,
          hm, hh, hsp, hro, hvm, hj'⟩ := hrel
        subst hms
        rw [hc, hcode]
        refine ⟨?_, ?_⟩
        · intro y hstep
          cases hstep
        · intro code' env' k' mc' hstep
          cases hstep with
          | letVal heval =>
            rename_i val
            obtain ⟨v0, he0, hm0⟩ := value_sound hvm hv0
            obtain ⟨v1, he1, hm1⟩ := value_sound hvm hv1
            have e0 := scalar_of_reg hm0
            have e1 := scalar_of_reg hm1
            subst e0
            subst e1
            have hev : evalRhs ctx.source ctx.rodata env mc (.app fn [a0, a1]) =
                .val (.scalar (opFn p.mask p.isDiv (ic.st.vregs p.rNum) (ic.st.vregs p.rDen))) mc := by
              have := evalPrim_arith (ro := ctx.rodata) (e := (p.mask, p.isDiv)) hprim
                (ic.st.vregs p.rNum) (ic.st.vregs p.rDen) mc
              simp [evalRhs, evalAtoms, he0, he1, hfn, this]
            rw [hev] at heval
            simp only [RhsOut.val.injEq] at heval
            obtain ⟨rfl, rfl⟩ := heval
            have hf1 : ic.func = f := by
              have := hF.symm.trans hf
              exact Option.some.inj this
            have hb0' : b0 = blk := by
              have h1 : findBlock? f.blocks.toList n.irLoc.blockId = some blk := by
                rw [← hf1, ← hB]
                exact hblk
              exact Option.some.inj (hb0.symm.trans h1)
            subst hb0'
            have hst : ic.stmts = p.pre := hstmts.trans hpre
            rw [← hf1] at hz hn hj
            obtain ⟨ic', hsegs, hf', hb', hs', he', hw, hout⟩ := diamond_run p ctx.target ic b0 zb nb jb
              hblk hst hterm hz hzp hzs hzt hn hnp hns hnt hj hjp hregs
              (a := ic.st.vregs p.rNum) (b := ic.st.vregs p.rDen) rfl rfl
            obtain ⟨hwm, hwsp, hwro⟩ := hw.mem
            have hfs : s.irLoc.func? ctx.target = some ic'.func := by
              have : IRLoc.func? ctx.target s.irLoc = IRLoc.func? ctx.target n.irLoc := by
                rw [hloc]
                rfl
              rw [this, hf', hF]
            refine ⟨j, by simp [hsucc], s, ks, ic', cs, hs, StackSegs.of_segs hsegs cs, ?_⟩
            refine ⟨body, env.bind dst _, k, mc, rfl, hbody.symm, hdepth.move hk, hdepth.depth hd, hfs, ?_,
              ⟨jb, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hloc, hb']
            · rw [hf', hb']
              exact hj
            · rw [hs', hloc]
              rfl
            · rw [hwm]
              exact hm
            · rw [he']
              exact hh
            · rw [hwsp]
              exact hsp
            · rw [hwro]
              exact hro
            · intro q hq
              have hpv := hvars q hq
              by_cases hq1 : q.1 = dst
              · simp only [hq1, ↓reduceIte, decide_eq_true_eq] at hpv
                refine ⟨.scalar (opFn p.mask p.isDiv (ic.st.vregs p.rNum) (ic.st.vregs p.rDen)),
                  by simp [MonoEnv.bind, hq1], ?_⟩
                rw [hpv]
                exact hout
              · simp only [hq1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
                  List.all_eq_true] at hpv
                obtain ⟨v, hev, hmatch⟩ := hvm q hpv.1
                refine ⟨v, by simpa [MonoEnv.bind, hq1] using hev, ?_⟩
                exact hw.matches (fun r hr => avoidsB_sound _ _ (hpv.2 r hr)) hmatch
            · exact hw.jp hprot (jp_subset hjps hj')
          | letCall heval =>
            obtain ⟨v0, he0, hm0⟩ := value_sound hvm hv0
            obtain ⟨v1, he1, hm1⟩ := value_sound hvm hv1
            have e0 := scalar_of_reg hm0
            have e1 := scalar_of_reg hm1
            subst e0
            subst e1
            have := evalPrim_arith (ro := ctx.rodata) (e := (p.mask, p.isDiv)) hprim
              (ic.st.vregs p.rNum) (ic.st.vregs p.rDen) mc
            simp [evalRhs, evalAtoms, he0, he1, hfn, this] at heval
    · contradiction
  · contradiction

/-! ## 6. Concrete diamonds: acceptance, rejection and execution witnesses -/

/-- Entry block: `v2 == 0 ? bb1 : bb2` (full-width operands `v1`, `v2`). -/
def guardBlk : Block := { id := 0, term := .brCmpImm .eq 2 0 1 #[] 2 #[] }

/-- Join block: parameter `v6` carries the result. -/
def joinBlk : Block := { id := 3, params := #[6], term := .ret 6 }

/-- Non-zero branch: the trapping IR op, reached only with `v2 ≠ 0`. -/
def nzBlk (op : BinOp) : Block := { id := 2, stmts := #[.binOp op 4 1 2], term := .jmp 3 #[4] }

/-- Division zero branch yields the constant `0`. -/
def divZeroBlk : Block := { id := 1, stmts := #[.constImm 5 0], term := .jmp 3 #[5] }

/-- Modulo zero branch passes the numerator through (`a % 0 = a`). -/
def modZeroBlk : Block := { id := 1, term := .jmp 3 #[1] }

def diamondTarget (blocks : Array Block) : Program :=
  { entry := { name := "arith", params := #[1, 2], blocks := blocks }, rodata := ByteArray.empty }

def divTarget : Program := diamondTarget #[guardBlk, divZeroBlk, nzBlk .div64, joinBlk]
def modTarget : Program := diamondTarget #[guardBlk, modZeroBlk, nzBlk .mod64, joinBlk]

def arithNode (fn : Lean.Name) : LowerNode :=
  { id := 0, srcCode := .letBind 10 (.app fn [.var 7, .var 8]) (.ret 10), irLoc := ⟨none, 0, 0⟩
    varMap := [(7, .reg 1), (8, .reg 2)], jpMap := [], callDepth? := some 0
    rule := .arithDiamond, succs := [1] }

def arithSucc : LowerNode :=
  { id := 1, srcCode := .ret 10, irLoc := ⟨none, 3, 0⟩
    varMap := [(10, .reg 6), (7, .reg 1), (8, .reg 2)], jpMap := [], callDepth? := some 0
    rule := .ret, succs := [] }

def arithCtx (fn : Lean.Name) (target : Program) : LowerCtx :=
  { source := { entry := `entry, decls := [{ name := `entry, params := [0], body := .ret 0 }] }
    rodata := [], target := target, cert := { nodes := #[arithNode fn, arithSucc], entry := 0, helpers := #[] } }

def u64Div : Lean.Name := wn "UInt64" "div"
def u64Mod : Lean.Name := wn "UInt64" "mod"

/-- Positive witness 1: guarded `UInt64.div` is accepted and simulated. -/
theorem div_ok : checkArithmeticDiamond (arithCtx u64Div divTarget) (arithNode u64Div) = true := by
  decide

theorem div_simulation : NodeSimulation (arithCtx u64Div divTarget) (arithNode u64Div) :=
  checkArithmeticDiamond_sound _ _ div_ok

/-- Positive witness 2: guarded `UInt64.mod` is accepted and simulated. -/
theorem mod_ok : checkArithmeticDiamond (arithCtx u64Mod modTarget) (arithNode u64Mod) = true := by
  decide

theorem mod_simulation : NodeSimulation (arithCtx u64Mod modTarget) (arithNode u64Mod) :=
  checkArithmeticDiamond_sound _ _ mod_ok

/-- Rejection witness 1: division with no zero guard (the entry block jumps straight to `div64`). -/
def unguardedTarget : Program := diamondTarget #[{ id := 0, term := .jmp 2 #[] }, divZeroBlk,
  nzBlk .div64, joinBlk]

theorem unguarded_div_rejected :
    checkArithmeticDiamond (arithCtx u64Div unguardedTarget) (arithNode u64Div) = false := by
  decide

/-- Rejection witness 2: a modulo whose zero branch returns `0` instead of the numerator. -/
def badModTarget : Program := diamondTarget #[guardBlk, divZeroBlk, nzBlk .mod64, joinBlk]

theorem mod_zero_returns_zero_rejected :
    checkArithmeticDiamond (arithCtx u64Mod badModTarget) (arithNode u64Mod) = false := by
  decide

/-- Dual: a division whose zero branch passes the numerator is rejected. -/
theorem div_zero_returns_numerator_rejected :
    checkArithmeticDiamond (arithCtx u64Div modTarget) (arithNode u64Div) = false := by
  decide

/-- Mathematical `Nat.sub` (saturating on unbounded naturals) is never accepted as a machine word
    operation: its operands are `.nat` values that no register can hold. -/
theorem nat_sub_rejected :
    checkArithmeticDiamond (arithCtx (wn "Nat" "sub") divTarget) (arithNode (wn "Nat" "sub")) =
      false := by
  decide

/-- A narrow width needs the masking prefix: the full-width diamond is rejected for `UInt32.div`. -/
theorem narrow_unmasked_rejected :
    checkArithmeticDiamond (arithCtx (wn "UInt32" "div") divTarget)
      (arithNode (wn "UInt32" "div")) = false := by
  decide

/-- Narrow widths mask both operands first: `v11 = v1 & 0xFF`, `v12 = v2 & 0xFF`, guard on `v12`. -/
def u8GuardBlk : Block :=
  { id := 0, stmts := #[.constImm 9 0xFF, .binOp .and64 11 1 9, .binOp .and64 12 2 9]
    term := .brCmpImm .eq 12 0 1 #[] 2 #[] }

def u8DivTarget : Program := diamondTarget
  #[u8GuardBlk, divZeroBlk, { nzBlk .div64 with stmts := #[.binOp .div64 4 11 12] }, joinBlk]

/-- Positive witness (narrow): `UInt8.div` through the masking prefix. -/
theorem u8_div_ok : checkArithmeticDiamond (arithCtx (wn "UInt8" "div") u8DivTarget)
    (arithNode (wn "UInt8" "div")) = true := by
  decide

theorem u8_div_simulation : NodeSimulation (arithCtx (wn "UInt8" "div") u8DivTarget)
    (arithNode (wn "UInt8" "div")) :=
  checkArithmeticDiamond_sound _ _ u8_div_ok

/-- A masked prefix that divides by the unmasked denominator is rejected. -/
def u8BadTarget : Program := diamondTarget
  #[u8GuardBlk, divZeroBlk, { nzBlk .div64 with stmts := #[.binOp .div64 4 11 2] }, joinBlk]

theorem u8_unmasked_denominator_rejected :
    checkArithmeticDiamond (arithCtx (wn "UInt8" "div") u8BadTarget)
      (arithNode (wn "UInt8" "div")) = false := by
  decide

/-! ### Execution on the very same validated CFGs -/

def divPlan : Plan :=
  { isDiv := true, mask := 0xFFFFFFFFFFFFFFFF, rNum := 1, rDen := 2, eN := 1, eD := 2, rM := 0,
    rZ := 5, rRes := 4, rOut := 6, bZ := 1, bN := 2, bJ := 3, swapped := false }

def modPlan : Plan := { divPlan with isDiv := false, rZ := 4 }

/-- Entry cursor of `T` with `v1 = a`, `v2 = b`. -/
def startAt (T : Program) (a b : UInt64) : IRCursor :=
  let c := initCursor T LowerObservation.witnessInput guardBlk
  { c with st := (c.st.setVReg 1 a).setVReg 2 b }

/-- Reaching the join block (block `3`, entered from block `0`) with the computed result in `v6`. -/
def ReachesJoin (T : Program) (a b res : UInt64) : Prop :=
  ∃ c : IRCursor, IRSegs T (startAt T a b) c ∧ c.bid = 3 ∧ c.stmts = joinBlk.stmts.toList ∧
    c.st.vregs 6 = res

theorem div_exec (a b : UInt64) : ReachesJoin divTarget a b (opFn 0xFFFFFFFFFFFFFFFF true a b) := by
  obtain ⟨c, hs, _, hb, hst, _, _, hv⟩ := diamond_run divPlan divTarget (startAt divTarget a b)
    guardBlk divZeroBlk (nzBlk .div64) joinBlk rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by decide) (a := a) (b := b) rfl rfl
  exact ⟨c, hs, hb, hst, hv⟩

theorem mod_exec (a b : UInt64) : ReachesJoin modTarget a b (opFn 0xFFFFFFFFFFFFFFFF false a b) := by
  obtain ⟨c, hs, _, hb, hst, _, _, hv⟩ := diamond_run modPlan modTarget (startAt modTarget a b)
    guardBlk modZeroBlk (nzBlk .mod64) joinBlk rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by decide) (a := a) (b := b) rfl rfl
  exact ⟨c, hs, hb, hst, hv⟩

/-- The start cursor is in block `0`, so reaching block `3` really traverses the diamond. -/
theorem start_in_entry (T : Program) (a b : UInt64) : (startAt T a b).bid = 0 := rfl

/-- `7 / 0 = 0` and `7 / 2 = 3` through the same validated diamond. -/
theorem div_witness : ReachesJoin divTarget 7 0 0 ∧ ReachesJoin divTarget 7 2 3 := by
  refine ⟨?_, ?_⟩
  · have h : opFn 0xFFFFFFFFFFFFFFFF true 7 0 = 0 := by decide
    exact h ▸ div_exec 7 0
  · have h : opFn 0xFFFFFFFFFFFFFFFF true 7 2 = 3 := by decide
    exact h ▸ div_exec 7 2

/-- `7 % 0 = 7` and `7 % 2 = 1` through the same validated diamond. -/
theorem mod_witness : ReachesJoin modTarget 7 0 7 ∧ ReachesJoin modTarget 7 2 1 := by
  refine ⟨?_, ?_⟩
  · have h : opFn 0xFFFFFFFFFFFFFFFF false 7 0 = 7 := by decide
    exact h ▸ mod_exec 7 0
  · have h : opFn 0xFFFFFFFFFFFFFFFF false 7 2 = 1 := by decide
    exact h ▸ mod_exec 7 2

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerArithmetic."

end LeanSVM.Compiler.LowerArithmetic
