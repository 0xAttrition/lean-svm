import LeanSVM.Compiler.LowerCertificate
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler.LowerRegFacts

open LeanSVM SBPF Compiler Proofs LowerProofs LowerIRBridge LowerCertificate

/-- Finite, register-only assertions. No memory or caller assertions enter a callee. -/
inductive RegFact where
  | eqImm (r : VReg) (w : UInt64)
  | isBit (r : VReg)
  | masked (r : VReg) (mask : UInt64)
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

def RegFact.reg : RegFact → VReg
  | .eqImm r _ | .isBit r | .masked r _ => r

def RegFact.atReg : RegFact → VReg → RegFact
  | .eqImm _ w, r => .eqImm r w
  | .isBit _, r => .isBit r
  | .masked _ m, r => .masked r m

def RegFact.Holds (f : RegFact) (st : IRState) : Prop :=
  match f with
  | .eqImm r w => st.vregs r = w
  | .isBit r => st.vregs r = 0 ∨ st.vregs r = 1
  | .masked r m => st.vregs r &&& m = st.vregs r

def FactsHold (fs : List RegFact) (st : IRState) : Prop :=
  ∀ f ∈ fs, f.Holds st

def kill (d : Option VReg) (fs : List RegFact) : List RegFact :=
  fs.filter (fun f => d != some f.reg)

def known (r : VReg) (w : UInt64) : List RegFact :=
  .eqImm r w :: if w == 0 || w == 1 then [.isBit r] else []

def copyFacts (fs : List RegFact) (d s : VReg) : List RegFact :=
  (fs.filter (fun f => f.reg == s)).map (fun f => f.atReg d)

/-- Widen checked masks, also reusing the existing constant and bit assertions. -/
def hasMask (fs : List RegFact) (r : VReg) (m : UInt64) : Bool :=
  fs.any fun
    | .masked r' m' => r' == r && (m' &&& m == m')
    | .eqImm r' w => r' == r && (w &&& m == w)
    | .isBit r' => r' == r && (1 &&& m == 1)

theorem mask_widen {v small big : UInt64} (hv : v &&& small = v)
    (hm : small &&& big = small) : v &&& big = v := by
  calc
    v &&& big = (v &&& small) &&& big := by rw [hv]
    _ = v := by rw [UInt64.and_assoc, hm, hv]

theorem hasMask_sound {fs r m st} (hf : FactsHold fs st)
    (hm : hasMask fs r m = true) : st.vregs r &&& m = st.vregs r := by
  obtain ⟨f, hmem, hm⟩ := List.any_eq_true.mp hm
  have hh := hf f hmem
  cases f with
  | masked a w =>
    obtain ⟨rfl, hw⟩ : a = r ∧ w &&& m = w := by simpa [hasMask] using hm
    exact mask_widen hh hw
  | eqImm a w =>
    obtain ⟨rfl, hw⟩ : a = r ∧ w &&& m = w := by simpa using hm
    change st.vregs a = w at hh
    simpa [hh] using hw
  | isBit a =>
    obtain ⟨rfl, hw⟩ : a = r ∧ (1 : UInt64) &&& m = 1 := by simpa using hm
    rcases hh with hh | hh
    · simp [hh]
    · simpa [hh] using hw

/-- Only one, strongest canonical mask is emitted for an AND result. -/
def andFacts (d : VReg) (p : UInt64 → Bool) : List RegFact :=
  (([1, 0xff, 0xffff, 0xffffffff] : List UInt64).find? p).toList.map (.masked d)

def loadMask : MemSize → Option UInt64
  | .b1 => some 0xff
  | .b2 => some 0xffff
  | .b4 => some 0xffffffff
  | .b8 => none

theorem load_mask {sz m} (hm : loadMask sz = some m) (mem : UInt64 → UInt8) (addr : UInt64) :
    loadBytes mem addr sz &&& m = loadBytes mem addr sz := by
  have hb := (VRange.forMemSize_sound mem addr sz).2
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and]
  cases sz with
  | b1 =>
    cases hm
    change (loadBytes mem addr .b1).toNat &&& (2 ^ 8 - 1) = _
    apply Nat.and_two_pow_sub_one_of_lt_two_pow
    change (loadBytes mem addr .b1).toNat ≤ 255 at hb
    omega
  | b2 =>
    cases hm
    change (loadBytes mem addr .b2).toNat &&& (2 ^ 16 - 1) = _
    apply Nat.and_two_pow_sub_one_of_lt_two_pow
    change (loadBytes mem addr .b2).toNat ≤ 65535 at hb
    omega
  | b4 =>
    cases hm
    change (loadBytes mem addr .b4).toNat &&& (2 ^ 32 - 1) = _
    apply Nat.and_two_pow_sub_one_of_lt_two_pow
    change (loadBytes mem addr .b4).toNat ≤ 4294967295 at hb
    omega
  | b8 => cases hm

theorem andFacts_sound {d p st} (h : ∀ m, p m = true → st.vregs d &&& m = st.vregs d) :
    FactsHold (andFacts d p) st := by
  intro f hf
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hf
  exact h m (List.find?_some (Option.mem_toList.mp hm))

private theorem u32_mask (x : UInt32) : x.toUInt64 &&& 0xffffffff = x.toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and]
  have h : x.toNat < 2 ^ 32 := by
    have := x.toNat_lt
    omega
  have h2 : UInt64.toNat (0xffffffff : UInt64) = 2 ^ 32 - 1 := rfl
  rw [h2]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow h

theorem evalAlu32_masked (op : AluOp) (a b : UInt64) :
    evalAlu32 op a b &&& 0xffffffff = evalAlu32 op a b := by
  unfold evalAlu32
  dsimp only
  cases op with
  | add => exact u32_mask _
  | sub => exact u32_mask _
  | mul => exact u32_mask _
  | div =>
    by_cases h : b.toUInt32 = 0
    · simp [h]
    · exact u32_mask _
  | or => exact u32_mask _
  | and => exact u32_mask _
  | lsh => exact u32_mask _
  | rsh => exact u32_mask _
  | mod =>
    by_cases h : b.toUInt32 = 0
    · simp [h]
    · exact u32_mask _
  | xor => exact u32_mask _
  | mov => exact u32_mask _
  | arsh => exact u32_mask _

theorem masked_or {a b m : UInt64} (ha : a &&& m = a) (hb : b &&& m = b) :
    (a ||| b) &&& m = a ||| b := by
  apply UInt64.eq_of_toBitVec_eq
  have ha' := congrArg UInt64.toBitVec ha
  have hb' := congrArg UInt64.toBitVec hb
  rw [UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.and_or_distrib_right]
  rw [← UInt64.toBitVec_and, ha', ← UInt64.toBitVec_and, hb']

theorem masked_xor {a b m : UInt64} (ha : a &&& m = a) (hb : b &&& m = b) :
    (a ^^^ b) &&& m = a ^^^ b := by
  apply UInt64.eq_of_toBitVec_eq
  ext i
  have ha' := congrArg (fun x => x.toBitVec.getLsbD i) ha
  have hb' := congrArg (fun x => x.toBitVec.getLsbD i) hb
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_xor, BitVec.getLsbD_and] at ha' hb' ⊢
  cases hm : m.toBitVec.getLsbD i
  all_goals simp_all

def transferStmt (fs : List RegFact) (s : Stmt) : List RegFact :=
  let kept := kill s.defReg? fs
  match s with
  | .constImm d w => kept ++ known d w
  | .mov d r => kept ++ copyFacts fs d r
  | .cmp _ d _ _ => kept ++ [.isBit d]
  | .load sz d _ _ | .loadStack sz d _ => kept ++ (loadMask sz).toList.map (.masked d)
  | .binImm .and64 d _ imm => kept ++ andFacts d (fun m => signExt32 imm == m)
  | .binImm op d _ _ => if op.is32 then kept ++ [.masked d 0xffffffff] else kept
  | .binOp .and64 d l r => kept ++ andFacts d (fun m => hasMask fs l m || hasMask fs r m)
  | .binOp .or64 d l r => kept ++ andFacts d (fun m => hasMask fs l m && hasMask fs r m)
  | .binOp .xor64 d l r => kept ++ andFacts d (fun m => hasMask fs l m && hasMask fs r m)
  | .binOp op d _ _ => if op.is32 then kept ++ [.masked d 0xffffffff] else kept
  | _ => kept

def transferBlock (fs : List RegFact) (ss : List Stmt) : List RegFact :=
  ss.foldl transferStmt fs

theorem holds_congr {f : RegFact} {a b : IRState} (he : a.vregs f.reg = b.vregs f.reg) :
    f.Holds a ↔ f.Holds b := by
  cases f
  all_goals simp_all [RegFact.Holds, RegFact.reg]

theorem kill_sound {fs : List RegFact} {a b : IRState} {d : Option VReg}
    (h : FactsHold fs a) (he : ∀ r, d ≠ some r → b.vregs r = a.vregs r) :
    FactsHold (kill d fs) b := by
  intro f hf
  obtain ⟨hf, hd⟩ := List.mem_filter.mp hf
  exact (holds_congr (he f.reg (by simpa using hd))).mpr (h f hf)

theorem known_sound {r w st} (h : st.vregs r = w) : FactsHold (known r w) st := by
  intro f hf
  simp only [known, List.mem_cons] at hf
  rcases hf with rfl | hf
  · exact h
  · split at hf
    next hw =>
      simp only [List.mem_singleton] at hf
      subst f
      have hw : w = 0 ∨ w = 1 := by simpa using hw
      simpa [RegFact.Holds, h] using hw
    next => simp at hf

theorem copy_sound {fs : List RegFact} {a b : IRState} {d s : VReg}
    (h : FactsHold fs a) (he : b.vregs d = a.vregs s) : FactsHold (copyFacts fs d s) b := by
  intro f hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
  obtain ⟨hg, hs⟩ := List.mem_filter.mp hg
  have hs : g.reg = s := by simpa using hs
  have hv := h g hg
  cases g
  all_goals simp_all [RegFact.Holds, RegFact.reg, RegFact.atReg]

theorem append_sound {xs ys : List RegFact} {st : IRState}
    (hx : FactsHold xs st) (hy : FactsHold ys st) : FactsHold (xs ++ ys) st := by
  intro f hf
  exact (List.mem_append.mp hf).elim (hx f) (hy f)

theorem transfer_sound {fs : List RegFact} {s : Stmt} {st st' : IRState}
    (h : FactsHold fs st) (he : evalIRStmt s st = some st') :
    FactsHold (transferStmt fs s) st' := by
  have hk := kill_sound h (fun r hn => evalIRStmt_vreg_of_defReg_ne s st st' r hn he)
  cases s with
  | constImm d w =>
    cases he
    exact append_sound hk (known_sound (IRState.setVReg_same ..))
  | mov d r =>
    cases he
    exact append_sound hk (copy_sound h (IRState.setVReg_same ..))
  | cmp op d l r =>
    cases he
    apply append_sound hk
    intro f hf
    have hf : f = .isBit d := List.mem_singleton.mp hf
    subst f
    simp only [RegFact.Holds, IRState.setVReg_same]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  | load sz d base off | loadStack sz d off =>
    cases he
    apply append_sound hk
    intro f hf
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hf
    simpa only [RegFact.Holds, IRState.setVReg_same] using
      load_mask (Option.mem_toList.mp hm) _ _
  | binImm op d a imm =>
    cases op
    all_goals first
      | (cases he
         apply append_sound hk
         apply andFacts_sound
         intro m hm
         have hm : signExt32 imm = m := by simpa using hm
         simp [IRState.setVReg_same, evalBinImm, BinOp.is32, BinOp.toAluOp,
           evalAlu64, hm, UInt64.and_assoc])
      | (cases he
         apply append_sound hk
         intro f hf
         have hf : f = .masked d 0xffffffff := by simpa using hf
         subst hf
         simpa only [RegFact.Holds, IRState.setVReg_same, evalBinImm, BinOp.is32, ↓reduceIte] using
           evalAlu32_masked _ _ _)
      | (simp only [evalIRStmt] at he
         split at he
         · cases he
         · split at he
           · cases he
           · cases he
             apply append_sound hk
             intro f hf
             have hf : f = .masked d 0xffffffff := by simpa using hf
             subst hf
             simpa only [RegFact.Holds, IRState.setVReg_same, evalBinImm, BinOp.is32, ↓reduceIte] using
               evalAlu32_masked _ _ _)
      | exact hk
  | binOp op d l r =>
    cases op
    all_goals first
      | (cases he
         apply append_sound hk
         apply andFacts_sound
         intro m hm
         simp only [IRState.setVReg_same]
         change (st.vregs l &&& st.vregs r) &&& m = st.vregs l &&& st.vregs r
         rcases Bool.or_eq_true_iff.mp hm with hl | hr
         · rw [UInt64.and_comm (st.vregs l), UInt64.and_assoc, hasMask_sound h hl]
         · rw [UInt64.and_assoc, hasMask_sound h hr])
      | (cases he
         apply append_sound hk
         apply andFacts_sound
         intro m hm
         simp only [IRState.setVReg_same]
         change (st.vregs l ||| st.vregs r) &&& m = st.vregs l ||| st.vregs r
         rcases Bool.and_eq_true_iff.mp hm with ⟨hl, hr⟩
         exact masked_or (hasMask_sound h hl) (hasMask_sound h hr))
      | (cases he
         apply append_sound hk
         apply andFacts_sound
         intro m hm
         simp only [IRState.setVReg_same]
         change (st.vregs l ^^^ st.vregs r) &&& m = st.vregs l ^^^ st.vregs r
         rcases Bool.and_eq_true_iff.mp hm with ⟨hl, hr⟩
         exact masked_xor (hasMask_sound h hl) (hasMask_sound h hr))
      | (cases he
         apply append_sound hk
         intro f hf
         have hf : f = .masked d 0xffffffff := by simpa using hf
         subst hf
         simpa only [RegFact.Holds, IRState.setVReg_same, evalBinOp, BinOp.is32, ↓reduceIte] using
           evalAlu32_masked _ _ _)
      | (simp only [evalIRStmt] at he
         split at he
         · cases he
         · split at he
           · cases he
           · cases he
             apply append_sound hk
             intro f hf
             have hf : f = .masked d 0xffffffff := by simpa using hf
             subst hf
             simpa only [RegFact.Holds, IRState.setVReg_same, evalBinOp, BinOp.is32, ↓reduceIte] using
               evalAlu32_masked _ _ _)
      | exact hk
  | _ => exact hk

theorem host_sound {fs : List RegFact} {st : IRState} {d rv mem}
    (h : FactsHold fs st) : FactsHold (kill d fs) (hostResult st d rv mem) := by
  apply kill_sound h
  intro r hn
  cases d with
  | none => rfl
  | some d =>
    have hd : r ≠ d := by simpa [eq_comm] using hn
    simp [hostResult, IRState.setVReg, hd, IRState.setMem]

/-- Read all source facts before applying any destination write. Repeated destinations
are handled in the same order as `bindParallelVals`. -/
def bindFacts (original : List RegFact) (fs : List RegFact) : List (VReg × VReg) → List RegFact
  | [] => fs
  | (d, s) :: rest => bindFacts original (kill (some d) fs ++ copyFacts original d s) rest

def paramFacts (fs : List RegFact) (ps args : Array VReg) : List RegFact :=
  bindFacts fs fs (ps.toList.zip args.toList)

theorem bindFacts_sound {original fs : List RegFact} {st a : IRState}
    (ho : FactsHold original st) (h : FactsHold fs a) (bs : List (VReg × VReg)) :
    FactsHold (bindFacts original fs bs)
      (bindParallelVals a (bs.map (fun (d, s) => (d, st.vregs s)))) := by
  induction bs generalizing fs a with
  | nil => exact h
  | cons b bs ih =>
    obtain ⟨d, s⟩ := b
    apply ih
    apply append_sound
    · apply kill_sound h
      intro r hn
      have hd : r ≠ d := by simpa [eq_comm] using hn
      simp [IRState.setVReg, hd]
    · exact copy_sound ho (IRState.setVReg_same ..)

theorem param_sound {fs : List RegFact} {st : IRState} (h : FactsHold fs st) (ps args : Array VReg) :
    FactsHold (paramFacts fs ps args) (bindBlockParams ps args st) := by
  have he : (ps.toList.zip args.toList).map (fun (d, s) => (d, st.vregs s)) =
      ps.toList.zip (args.toList.map st.vregs) := by
    induction ps.toList generalizing args with
    | nil => simp
    | cons p ps ih =>
      cases ha : args.toList with
      | nil => simp
      | cons a rest =>
        simp only [List.zip_cons_cons, List.map_cons]
        congr 1
        exact ih rest.toArray
  simpa [paramFacts, LowerProofs.bindBlockParams, he] using bindFacts_sound h h (ps.toList.zip args.toList)

structure Edge where
  target : BlockId
  args : Array VReg
  extra : List RegFact := []
  deriving Repr

def edges : Term → List Edge
  | .jmp b a => [⟨b, a, []⟩]
  | .br _ t ta e ea | .brCmp _ _ _ t ta e ea => [⟨t, ta, []⟩, ⟨e, ea, []⟩]
  | .brCmpImm op r k t ta e ea =>
    [⟨t, ta, if op = .eq then known r (signExt32 k) else []⟩,
     ⟨e, ea, if op = .ne then known r (signExt32 k) else []⟩]
  | _ => []

theorem edge_sound {t : Term} {st : IRState} {b args}
    (h : evalIRTerm t st = .jump b args) :
    ∃ edge ∈ edges t, edge.target = b ∧ edge.args = args ∧ FactsHold edge.extra st := by
  have hn : FactsHold [] st := by simp [FactsHold]
  cases t with
  | jmp b a => cases h
               exact ⟨⟨b, args, []⟩, by simp [edges], rfl, rfl, hn⟩
  | br r t ta e ea | brCmp op l r t ta e ea =>
    simp only [evalIRTerm] at h
    split at h
    all_goals cases h
    all_goals first
      | exact ⟨_, List.mem_cons_self, rfl, rfl, hn⟩
      | exact ⟨⟨b, args, []⟩, by simp [edges], rfl, rfl, hn⟩
  | brCmpImm op r k t ta e ea =>
    simp only [evalIRTerm] at h
    split at h
    next hc =>
      cases h
      refine ⟨_, List.mem_cons_self, rfl, rfl, ?_⟩
      dsimp only
      split
      next hop =>
        have hop : op = .eq := by simpa using hop
        subst op
        exact known_sound (by simpa [CmpOp.evalU64] using hc)
      next => exact hn
    next hc =>
      cases h
      refine ⟨⟨b, args, if op = .ne then known r (signExt32 k) else []⟩,
        by simp [edges], rfl, rfl, ?_⟩
      dsimp only
      split
      next hop =>
        have hop : op = .ne := by simpa using hop
        subst op
        exact known_sound (by simpa [CmpOp.evalU64] using hc)
      next => exact hn
  | ret r => cases h
  | unreach => cases h

/-- Only block-entry facts are stored. Statement facts are deterministic folds of final IR. -/
abbrev RegFactsCert := List ((String × BlockId) × List RegFact)

def entryFacts (cert : RegFactsCert) (f : Func) (bid : BlockId) : List RegFact :=
  (cert.lookup (f.name, bid)).getD []

def atLoc (p : Program) (cert : RegFactsCert) (loc : IRLoc) : List RegFact :=
  match loc.func? p with
  | none => []
  | some f =>
    match findBlock? f.blocks.toList loc.blockId with
    | none => []
    | some b => transferBlock (entryFacts cert f loc.blockId) (b.stmts.toList.take loc.stmtIdx)

def checkFunc (cert : RegFactsCert) (f : Func) : Bool :=
  (entryFacts cert f 0).isEmpty && f.blocks.toList.all (fun b =>
    (edges b.term).all (fun e =>
      match findBlock? f.blocks.toList e.target with
      | none => true
      | some tb =>
        let out := paramFacts (transferBlock (entryFacts cert f b.id) b.stmts.toList ++ e.extra)
          tb.params e.args
        (entryFacts cert f e.target).all (fun fact => decide (fact ∈ out))))

def checkRegFacts (p : Program) (cert : RegFactsCert) : Bool :=
  checkFunc cert p.entry && p.helpers.toList.all (checkFunc cert)

private def incoming (cert : RegFactsCert) (f : Func) (b : Block) : List (List RegFact) :=
  f.blocks.toList.flatMap (fun pred => (edges pred.term).filterMap (fun e =>
    if e.target = b.id then
      some (paramFacts (transferBlock (entryFacts cert f pred.id) pred.stmts.toList ++ e.extra)
        b.params e.args)
    else none))

private def intersect : List (List RegFact) → List RegFact
  | [] => []
  | fs :: rest => fs.filter (fun f => rest.all (fun xs => decide (f ∈ xs)))

private def sweep (optimistic : Bool) (p : Program) (cert : RegFactsCert) : RegFactsCert :=
  (p.entry :: p.helpers.toList).flatMap (fun f => f.blocks.toList.map (fun b =>
    let ins := incoming cert f b
    ((f.name, b.id), if b.id = 0 then [] else
      (if optimistic then ins.flatten else intersect ins).eraseDups)))

private def inferFacts (optimistic : Bool) (p : Program) : Nat → RegFactsCert → RegFactsCert
  | 0, cert => cert
  | n + 1, cert =>
    let next := sweep optimistic p cert
    if next == cert then cert else inferFacts optimistic p n next

/-- Bounded inference is untrusted. Independent validation checks its post-fixpoint.
If the bound is insufficient, the empty entry table remains a conservative certificate. -/
def computeRegFacts (p : Program) : RegFactsCert :=
  let fuel := (p.entry :: p.helpers.toList).foldl (fun n f => n + f.blocks.size) 1
  let candidates := inferFacts true p fuel []
  let proposed := inferFacts false p fuel candidates
  if checkRegFacts p proposed then proposed else []

theorem findBlock_mem {bs : List Block} {bid b} (h : findBlock? bs bid = some b) :
    b ∈ bs ∧ b.id = bid := by
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem findHelper_mem {fs : List Func} {lbl f}
    (h : ProgramRefinement.findHelper? fs lbl = some f) : f ∈ fs := by
  exact List.mem_of_find?_eq_some h

/-- Cursor facts include a checked function and the exact final-IR statement prefix. -/
def CursorFactsOk (cert : RegFactsCert) (c : IRCursor) : Prop :=
  checkFunc cert c.func = true ∧ ∃ b i,
    findBlock? c.func.blocks.toList c.bid = some b ∧
    c.stmts = b.stmts.toList.drop i ∧ i ≤ b.stmts.size ∧
    FactsHold (transferBlock (entryFacts cert c.func c.bid) (b.stmts.toList.take i)) c.st

def StackFactsOk (_p : Program) (cert : RegFactsCert) (cs : List IRCursor) : Prop :=
  ∀ c ∈ cs, CursorFactsOk cert c

theorem cursor_atLoc {p cert loc c} (h : CursorFactsOk cert c)
    (hf : loc.func? p = some c.func) (hb : c.bid = loc.blockId)
    {blk : Block} (hblk : findBlock? c.func.blocks.toList c.bid = some blk)
    (hs : c.stmts = blk.stmts.toList.drop loc.stmtIdx) : FactsHold (atLoc p cert loc) c.st := by
  obtain ⟨_, b, i, hfind, hdrop, hi, hh⟩ := h
  have he : b = blk := Option.some.inj (hfind.symm.trans hblk)
  subst b
  have hd := List.drop_eq_drop_iff.mp (hdrop.symm.trans hs)
  have ht : blk.stmts.toList.take i = blk.stmts.toList.take loc.stmtIdx := List.take_eq_take_iff.mpr hd
  simpa [atLoc, hf, ← hb, hblk, ht] using hh

theorem prefix_step {xs : List Stmt} {i : Nat} {s rest} (h : xs.drop i = s :: rest)
    (fs : List RegFact) :
    transferBlock fs (xs.take (i + 1)) = transferStmt (transferBlock fs (xs.take i)) s := by
  simp [List.take_add, h, transferBlock, List.foldl_append]

theorem cursor_stmt {cert c s rest st'} (h : CursorFactsOk cert c)
    (hs : c.stmts = s :: rest)
    (htransfer : ∀ fs, FactsHold fs c.st → FactsHold (transferStmt fs s) st') :
    CursorFactsOk cert { c with stmts := rest, st := st' } := by
  obtain ⟨hc, b, i, hb, hdrop, hi, hh⟩ := h
  have hd : b.stmts.toList.drop i = s :: rest := hdrop.symm.trans hs
  have hlen := congrArg List.length hd
  simp only [List.length_drop, Array.length_toList, List.length_cons] at hlen
  refine ⟨hc, b, i + 1, hb, ?_, by omega, ?_⟩
  · simp [List.drop_add_one_eq_tail_drop, hd]
  · rw [prefix_step hd]
    exact htransfer _ hh

theorem cursor_jump {cert c blk tb tgt args} (h : CursorFactsOk cert c)
    (hs : c.stmts = []) (hb : findBlock? c.func.blocks.toList c.bid = some blk)
    (he : evalIRTerm blk.term c.st = .jump tgt args)
    (ht : findBlock? c.func.blocks.toList tgt = some tb) :
    CursorFactsOk cert { c with
      bid := tgt
      stmts := tb.stmts.toList
      st := LowerProofs.bindBlockParams tb.params args c.st } := by
  obtain ⟨hc, b, i, hf, hd, hi, hh⟩ := h
  have hbb : b = blk := Option.some.inj (hf.symm.trans hb)
  subst b
  have hlen : blk.stmts.toList.length ≤ i := List.drop_eq_nil_iff.mp (hd.symm.trans hs)
  rw [List.take_of_length_le hlen] at hh
  obtain ⟨edge, hedge, htarget, hargs, hextra⟩ := edge_sound he
  obtain ⟨hmem, hid⟩ := findBlock_mem hb
  have hv := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).2 blk hmem
  have hv := List.all_eq_true.mp hv edge hedge
  rw [htarget, hargs, ht] at hv
  dsimp only at hv
  have hout := param_sound (append_sound hh hextra) tb.params args
  refine ⟨hc, tb, 0, ht, rfl, Nat.zero_le _, ?_⟩
  intro fact hfact
  apply hout fact
  have hsub := List.all_eq_true.mp hv fact hfact
  simpa [hid] using of_decide_eq_true hsub

theorem IRStep_preserves_facts {p cert c c'} (step : IRStep p c c')
    (h : CursorFactsOk cert c) : CursorFactsOk cert c' := by
  cases step with
  | plain hs _ he => exact cursor_stmt h hs (fun _ hh => transfer_sound hh he)
  | syscall hs _ =>
    exact cursor_stmt h hs (fun _ hh => host_sound hh)
  | call hs _ _ _ _ _ =>
    exact cursor_stmt h hs (fun _ hh => host_sound hh)
  | jump hs hb he ht _ => exact cursor_jump h hs hb he ht

theorem cursor_entry {cert f blk st env} (hc : checkFunc cert f = true)
    (hb : findBlock? f.blocks.toList 0 = some blk) :
    CursorFactsOk cert ⟨f, 0, blk.stmts.toList, st, env⟩ := by
  refine ⟨hc, blk, 0, hb, rfl, Nat.zero_le _, ?_⟩
  have he : entryFacts cert f 0 = [] := by
    simpa using (Bool.and_eq_true_iff.mp hc).1
  simp [transferBlock, he, FactsHold]

theorem StackStep_preserves_facts {p cert a b} (hc : checkRegFacts p cert = true)
    (step : StackStep p a b) (h : StackFactsOk p cert a) : StackFactsOk p cert b := by
  cases step with
  | «local» step =>
    intro c hc'
    rcases List.mem_cons.mp hc' with rfl | hm
    · exact IRStep_preserves_facts step (h _ List.mem_cons_self)
    · exact h _ (List.mem_cons_of_mem _ hm)
  | push hs hf hsize hb =>
    intro c hc'
    rcases List.mem_cons.mp hc' with rfl | hm
    · have hfunc := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).2 _ (findHelper_mem hf)
      exact cursor_entry hfunc hb
    · exact h _ hm
  | pop hs hret =>
    intro c hc'
    rcases List.mem_cons.mp hc' with rfl | hm
    · exact cursor_stmt (h _ (List.mem_cons_of_mem _ List.mem_cons_self)) hs
        (fun _ hh => host_sound hh)
    · exact h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))

theorem StackSegs_preserves_facts {p cert a b} (hc : checkRegFacts p cert = true)
    (steps : StackSegs p a b) (h : StackFactsOk p cert a) : StackFactsOk p cert b := by
  induction steps with
  | refl => exact h
  | step hs _ ih => exact ih (StackStep_preserves_facts hc hs h)

theorem empty_checked (p : Program) : checkRegFacts p [] = true := by
  have hf : ∀ f, checkFunc [] f = true := by
    intro f
    simp only [checkFunc, entryFacts, List.lookup_nil, Option.getD_none, List.isEmpty_nil,
      Bool.true_and, List.all_eq_true]
    intro b _ e _
    split
    · rfl
    · simp
  simp [checkRegFacts, hf]

theorem compute_checked (p : Program) : checkRegFacts p (computeRegFacts p) = true := by
  unfold computeRegFacts
  dsimp only
  split
  next h => exact h
  next => exact empty_checked p

/-- Add reachable stack facts to any existing continuation protocol. -/
def withFacts (K : KontSpec) : KontSpec := fun ctx n x ic k ks cs =>
  K ctx n x ic k ks cs ∧ StackFactsOk ctx.target (computeRegFacts ctx.target) (ic :: cs)

theorem withFacts_rel {K ctx n ks x ms ic cs} :
    StateRelWith (withFacts K) ctx n ks x ms ic cs ↔
      StateRelWith K ctx n ks x ms ic cs ∧
        StackFactsOk ctx.target (computeRegFacts ctx.target) (ic :: cs) := by
  constructor
  · rintro ⟨code, env, k, mc, hm, hc, ⟨hk, hf⟩, rest⟩
    exact ⟨⟨code, env, k, mc, hm, hc, hk, rest⟩, hf⟩
  · rintro ⟨⟨code, env, k, mc, hm, hc, hk, rest⟩, hf⟩
    exact ⟨code, env, k, mc, hm, hc, ⟨hk, hf⟩, rest⟩

theorem withFacts_empty {K} (h : EmptyOK K) : EmptyOK (withFacts K) := by
  intro ctx n x ic ks cs hk
  exact h hk.1

theorem lift_simulation {K P ctx n}
    (hc : checkRegFacts ctx.target (computeRegFacts ctx.target) = true)
    (h : NodeSimulationWith K P ctx n) : NodeSimulationWith (withFacts K) P ctx n := by
  intro ks x ms ic cs hr hp
  obtain ⟨hr, hf⟩ := withFacts_rel.mp hr
  obtain ⟨ht, hn⟩ := h ks x ms ic cs hr hp
  refine ⟨ht, ?_⟩
  intro code env k mc hs
  obtain ⟨j, hj, n', ks', ic', cs', hnode, hseg, hr'⟩ := hn code env k mc hs
  exact ⟨j, hj, n', ks', ic', cs', hnode, hseg,
    withFacts_rel.mpr ⟨hr', StackSegs_preserves_facts hc hseg hf⟩⟩

theorem lift_entry {K ctx} (hc : checkRegFacts ctx.target (computeRegFacts ctx.target) = true)
    (h : EntryRelWith K ctx) : EntryRelWith (withFacts K) ctx := by
  intro x code env k mc hm
  obtain ⟨blk, hb, n, hn, hr⟩ := h x code env k mc hm
  refine ⟨blk, hb, n, hn, withFacts_rel.mpr ⟨hr, ?_⟩⟩
  intro c hm
  have he : c = initCursor ctx.target x blk := List.mem_singleton.mp hm
  subst c
  exact cursor_entry (Bool.and_eq_true_iff.mp hc).1 hb

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerRegFacts."

end LeanSVM.Compiler.LowerRegFacts

#print axioms LeanSVM.Compiler.LowerRegFacts.transfer_sound
#print axioms LeanSVM.Compiler.LowerRegFacts.edge_sound
#print axioms LeanSVM.Compiler.LowerRegFacts.IRStep_preserves_facts
#print axioms LeanSVM.Compiler.LowerRegFacts.StackSegs_preserves_facts

#print axioms LeanSVM.Compiler.LowerRegFacts.hasMask_sound
