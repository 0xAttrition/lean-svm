import LeanSVM.Compiler.LowerMemory
import LeanSVM.Compiler.LowerEffects
import LeanSVM.Compiler.LowerScratchCore
import LeanSVM.Verify.Memory
import LeanSVM.Compiler.LowerSyscallFraming

/-!
Steps 70–72: local static allocation correspondence and clock-buffer framing.

Production `allocStack` emits `stackAddr`, whose semantics is r10 plus a signed offset.
The source uses a dynamic bump, so correspondence requires the source allocation frontier
to select that same address. This is a local rule, not an unconditional whole-program
validator: repeated sites and escaping pointers still require a frontier/lifetime invariant.

`ObsEqOutside` compares the entire host, including its implementation stack pointer.
We therefore apply it to outputs with only that internal field canonicalized. Logs, CPI,
clock, PDA-related host state and every other host field remain exact. No syscall is
assumed to respect this policy merely because its destination is private.
`UserObsEq` is a terminal observation policy, not an unrestricted intermediate-state
simulation invariant: a later `sysLog64` can observe the allocation cursor `stackSp`.
-/

namespace LeanSVM.Compiler.LowerStackAlloc

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Verify
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerHelperABI LeanSVM.Compiler.LowerScratchObs
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.LowerIRBridge
open LeanSVM.Compiler.LowerSource

/-- Mathematical alignment used by production `allocStack`. -/
def align8 (n : Nat) : Nat := ((n + 7) / 8) * 8

/-- Word alignment used by source `evalMemPrim`, including its modular behavior. -/
def sourceAlign8 (n : UInt64) : UInt64 := (n + 7) &&& 0xFFFFFFFFFFFFFFF8

theorem alignment_exact (n : Nat) (hn : n ≤ 4096) :
    (sourceAlign8 (UInt64.ofNat n)).toNat = align8 n := by
  have hd := Nat.and_div_two_pow (a := n + 7) (b := 18446744073709551608) (n := 3)
  change ((n + 7) &&& 18446744073709551608) / 8 = (n + 7) / 8 &&& (2 ^ 61 - 1) at hd
  rw [Nat.and_two_pow_sub_one_eq_mod] at hd
  have hm := Nat.and_mod_two_pow (a := n + 7) (b := 18446744073709551608) (n := 3)
  change ((n + 7) &&& 18446744073709551608) % 8 = (n + 7) % 8 &&& 0 at hm
  rw [Nat.and_zero] at hm
  simp only [sourceAlign8, UInt64.toNat_and, UInt64.toNat_add, UInt64.toNat_ofNat',
    UInt64.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
  rw [Nat.mod_eq_of_lt (show n + 7 < 2 ^ 64 by omega)]
  change ((n + 7) &&& 18446744073709551608) = align8 n
  unfold align8
  omega

theorem alignment_word (n : Nat) (hn : n ≤ 4096) :
    sourceAlign8 (UInt64.ofNat n) = UInt64.ofNat (align8 n) := by
  apply UInt64.toNat_inj.mp
  rw [alignment_exact n hn, UInt64.toNat_ofNat']
  unfold align8
  omega

/-- A static allocation site, with separately supplied machine-spill and ABI reservations. -/
structure Site where
  bytes : Nat
  off : Int16
  dst : VReg
  spills : List Int16
  abi : List Int16

/-- Reserve every possible word start in an address-taken buffer up to r10.
Without helper signatures in `Func`, this deliberately overapproximates packed arguments
and both helper result words. The selected allocation instruction is the only exemption. -/
def stmtReservations (s : Site) : Stmt → List Int16
  | .loadStack _ _ off => [off]
  | .storeStack _ off _ => [off]
  | .storeStackImm _ off _ => [off]
  | .stackAddr d off =>
    if d = s.dst ∧ off = s.off then []
    else off :: (List.range (-off.toInt).toNat).map (fun (i : Nat) => Int16.ofInt (off.toInt + (i : Int)))
  | _ => []

/-- Reservations are read from every block, independently of caller declarations.
Repeated identical allocation syntax reserves its own address, so at most one instruction
can be exempted from the scan. -/
def irReservations (f : Func) (s : Site) : List Int16 :=
  let stmts := f.blocks.toList.flatMap (fun b => b.stmts.toList)
  let selected := stmts.filter (fun stmt => match stmt with
    | .stackAddr d off => d == s.dst && off == s.off
    | _ => false)
  stmts.flatMap (stmtReservations s) ++ if selected.length ≤ 1 then [] else [s.off]

def reservations (f : Func) (s : Site) : List Int16 :=
  s.spills ++ s.abi ++ irReservations f s

/-- Backend spill slots are supplied by the backend, which is not represented by `Func`.
Consumers claiming machine-spill preservation must establish this coverage premise. -/
def SpillCover (s : Site) (spillSlots : List Int16) : Prop :=
  ∀ r ∈ spillSlots, r ∈ s.spills

/-- Actual IR reservations are automatic. Only backend slots require external coverage. -/
def ReservationsComplete (f : Func) (s : Site) (spillSlots : List Int16) (r : Int16) : Prop :=
  r ∈ irReservations f s ∨ r ∈ spillSlots ∨ r ∈ s.abi

theorem complete_reserved {f : Func} {s : Site} {spillSlots : List Int16} {r : Int16}
    (hc : SpillCover s spillSlots) (hr : ReservationsComplete f s spillSlots r) :
    r ∈ reservations f s := by
  rcases hr with hi | hs | ha
  · simp only [reservations, List.mem_append]
    exact Or.inr hi
  · simp only [reservations, List.mem_append]
    exact Or.inl (Or.inl (hc r hs))
  · simp only [reservations, List.mem_append]
    exact Or.inl (Or.inr ha)

/-- Every stack load/store word and every non-allocation address buffer is scanned. -/
theorem ir_reservation_of_stmt {f : Func} {s : Site} {b : Block} {stmt : Stmt} {r : Int16}
    (hb : b ∈ f.blocks.toList) (ht : stmt ∈ b.stmts.toList)
    (hr : r ∈ stmtReservations s stmt) : r ∈ irReservations f s := by
  apply List.mem_append_left
  exact List.mem_flatMap.mpr ⟨stmt, List.mem_flatMap.mpr ⟨b, hb, ht⟩, hr⟩

/-- Loads and stores cannot disappear when both declaration lists are empty. -/
theorem stack_word_reserved {f : Func} {s : Site} {b : Block} {off : Int16}
    (hb : b ∈ f.blocks.toList)
    (ht : (∃ w d, Stmt.loadStack w d off ∈ b.stmts.toList) ∨
      (∃ w v, Stmt.storeStack w off v ∈ b.stmts.toList) ∨
      (∃ w v, Stmt.storeStackImm w off v ∈ b.stmts.toList)) : off ∈ irReservations f s := by
  rcases ht with ⟨w, d, ht⟩ | ⟨w, v, ht⟩ | ⟨w, v, ht⟩
  · exact ir_reservation_of_stmt hb ht (by simp [stmtReservations])
  · exact ir_reservation_of_stmt hb ht (by simp [stmtReservations])
  · exact ir_reservation_of_stmt hb ht (by simp [stmtReservations])

/-- Every in-frame word at or above a non-allocation address is reserved, including
both helper result offsets `base + 8 * extra` and `base + 8 * extra + 8`. -/
theorem address_buffer_reserved {f : Func} {s : Site} {b : Block} {d : VReg} {base r : Int16}
    (hb : b ∈ f.blocks.toList) (ht : Stmt.stackAddr d base ∈ b.stmts.toList)
    (hne : ¬ (d = s.dst ∧ base = s.off)) (hlo : base.toInt ≤ r.toInt) (hhi : r.toInt < 0) :
    r ∈ irReservations f s := by
  apply ir_reservation_of_stmt hb ht
  simp only [stmtReservations, ite_eq_right hne, List.mem_cons, List.mem_map]
  right
  refine ⟨(r.toInt - base.toInt).toNat, List.mem_range.mpr (by omega), ?_⟩
  have he : base.toInt + ((r.toInt - base.toInt).toNat : Int) = r.toInt := by omega
  rw [he]
  simp

/-- Geometry before address conversion. Reservations describe eight-byte words.
The whole aligned allocation, rather than just its first word, must fit and be separate. -/
def Layout (f : Func) (s : Site) : Prop :=
  0 < s.bytes ∧ s.bytes ≤ align8 s.bytes ∧
  slotInFrame f s.off ∧ s.off.toInt + (align8 s.bytes : Int) ≤ 0 ∧
  ∀ r ∈ reservations f s,
    s.off.toInt + (align8 s.bytes : Int) ≤ r.toInt ∨ r.toInt + 8 ≤ s.off.toInt

instance (f : Func) (s : Site) : Decidable (Layout f s) := by
  unfold Layout
  letI : Decidable (∀ r ∈ reservations f s,
      s.off.toInt + (align8 s.bytes : Int) ≤ r.toInt ∨ r.toInt + 8 ≤ s.off.toInt) :=
    List.decidableBAll _ _
  infer_instance

/-- Checks the actual IR instruction, including destination and signed displacement. -/
def checkStackAlloc (f : Func) (s : Site) (stmt : Stmt) : Bool :=
  decide (Layout f s) && match stmt with
  | .stackAddr d off => d == s.dst && off == s.off
  | _ => false

theorem checkStackAlloc_sound {f : Func} {s : Site} {stmt : Stmt}
    (h : checkStackAlloc f s stmt = true) : Layout f s ∧ stmt = .stackAddr s.dst s.off := by
  simp only [checkStackAlloc, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hl, hi⟩ := h
  cases stmt
  all_goals try contradiction
  next d off =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    rcases hi with ⟨rfl, rfl⟩
    exact ⟨hl, rfl⟩

theorem Layout.size_bound {f : Func} {s : Site} (h : Layout f s) : s.bytes ≤ 4096 := by
  have hlo := h.2.2.1.2.2.1
  have hhi := h.2.2.2.1
  have hn := h.2.1
  omega

/-- This is the source bump, not an abstract substitute for `evalMemPrim`. -/
theorem source_allocation (ro : MonoRodata) (n : UInt64) (mc : MonoMach) :
    evalMemPrim ro `LeanSVM.rawStackAlloc [.scalar n, .erased] mc =
      .val (okVal (.scalar (mc.sp - sourceAlign8 n)))
        { mc with
          sp := mc.sp - sourceAlign8 n
          host := { mc.host with stackSp := mc.sp - sourceAlign8 n } } := by
  rfl

/-- Frontier equality is necessary: a static site cannot simulate arbitrary dynamic bumps. -/
def Frontier (s : Site) (mc : MonoMach) (st : IRState) : Prop :=
  mc.sp = st.stackPtr + signExt16 s.off + UInt64.ofNat (align8 s.bytes)

theorem frontier_result {f : Func} {s : Site} {mc : MonoMach} {st : IRState}
    (hl : Layout f s) (hf : Frontier s mc st) :
    mc.sp - sourceAlign8 (UInt64.ofNat s.bytes) = st.stackPtr + signExt16 s.off := by
  rw [hf, alignment_word s.bytes hl.size_bound, UInt64.add_sub_cancel]

/-- Accepted instructions compute exactly the source result at a matching frontier.
No claim that the source's internal bump equals the IR's unchanged r10 is made. -/
theorem allocation_correspondence {f : Func} {s : Site} {stmt : Stmt}
    (h : checkStackAlloc f s stmt = true) (ro : MonoRodata) (mc : MonoMach) (st : IRState)
    (hf : Frontier s mc st) :
    evalIRStmt stmt st = some (st.setVReg s.dst (mc.sp - sourceAlign8 (UInt64.ofNat s.bytes))) ∧
    evalMemPrim ro `LeanSVM.rawStackAlloc [.scalar (UInt64.ofNat s.bytes), .erased] mc =
      .val (okVal (.scalar (st.stackPtr + signExt16 s.off)))
        { mc with
          sp := st.stackPtr + signExt16 s.off
          host := { mc.host with stackSp := st.stackPtr + signExt16 s.off } } := by
  rw [(checkStackAlloc_sound h).2]
  have hp := frontier_result (checkStackAlloc_sound h).1 hf
  constructor
  · change some (st.setVReg s.dst _) = _
    rw [hp]
  · rw [source_allocation, hp]

/-! Checked certificate syntax and explicit allocation cursors. -/

open LeanSVM.Compiler.LowerCertificate LeanSVM.Compiler.LowerValue

attribute [local instance] instDecidableEqVarRep instDecidableEqMonoCode

open LeanSVM.Compiler.LowerRegFacts

/-- Resolve an allocation size from a literal, static value, or certified register fact. -/
def allocSize? (fs : List RegFact) (m : VarMap) : MonoAtom → Option UInt64
  | .lit (.uint64 bytes) => some bytes
  | .var v =>
    match m.lookup? v with
    | some (.constScalar bytes) => some bytes
    | some (.reg r) => fs.findSome? (fun
      | .eqImm r' w => if r' == r then some w else none
      | _ => none)
    | _ => none
  | _ => none

/-- Recognize the erased source state argument, including its variable representation. -/
def allocErased (m : VarMap) : MonoAtom → Bool
  | .erased => true
  | .var v => m.lookup? v == some .erased
  | _ => false

theorem allocSize?_sound {fs m a bytes env st}
    (hs : allocSize? fs m a = some bytes) (hf : FactsHold fs st)
    (hv : ∀ p ∈ m, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v) :
    evalAtom env a = some (.scalar bytes) := by
  cases a with
  | lit l =>
    cases l
    all_goals simp_all [allocSize?, evalAtom, litVal]
  | erased => simp [allocSize?] at hs
  | var x =>
    simp only [allocSize?] at hs
    split at hs
    next w hl =>
      cases hs
      obtain ⟨v, he, hm⟩ := hv _ (LowerControl.lookup_mem hl)
      cases v
      all_goals simp_all [VarRep.Matches, evalAtom]
    next r hl =>
      obtain ⟨fact, hmem, heq⟩ := List.exists_of_findSome?_eq_some hs
      cases fact with
      | isBit r => contradiction
      | masked r m => contradiction
      | eqImm r' w =>
        dsimp only at heq
        split at heq
        next hr =>
          have hr' : r' = r := by simpa using hr
          subst r'
          cases heq
          have hreg := hf _ hmem
          obtain ⟨v, he, hm⟩ := hv _ (LowerControl.lookup_mem hl)
          cases v
          all_goals simp_all [VarRep.Matches, RegFact.Holds, evalAtom]
        next => contradiction
    next => contradiction

theorem allocErased_sound {m a env st}
    (hs : allocErased m a = true)
    (hv : ∀ p ∈ m, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v) :
    evalAtom env a = some .erased := by
  cases a with
  | erased => rfl
  | lit l => simp [allocErased] at hs
  | var x =>
    have hl : m.lookup? x = some .erased := by simpa [allocErased] using hs
    obtain ⟨v, he, hm⟩ := hv _ (LowerControl.lookup_mem hl)
    cases v
    all_goals simp_all [VarRep.Matches, evalAtom]

theorem allocArgs_evalAtoms {fs m sizeAtom stateAtom bytes env st}
    (hs : allocSize? fs m sizeAtom = some bytes) (he : allocErased m stateAtom = true)
    (hf : FactsHold fs st)
    (hv : ∀ p ∈ m, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v) :
    evalAtoms env [sizeAtom, stateAtom] = some [.scalar bytes, .erased] := by
  simp [evalAtoms, allocSize?_sound hs hf hv, allocErased_sound he hv]

/-- The first supported allocation reserves its entire aligned buffer below r10.
The source frontier remains a separate dynamic obligation. -/
def nodeSiteWithFacts? (fs : List RegFact) (ctx : LowerCtx) (n : LowerNode) : Option Site := do
  let .letBind _ (.app fn [sizeAtom, stateAtom]) _ := n.srcCode | none
  if fn != `LeanSVM.rawStackAlloc then none else do
    if !allocErased n.varMap stateAtom then none else do
      let bytes ← allocSize? fs n.varMap sizeAtom
      let f ← n.irLoc.func? ctx.target
      let b ← findBlock? f.blocks.toList n.irLoc.blockId
      let .stackAddr dst off :: _ := b.stmts.toList.drop n.irLoc.stmtIdx | none
      some ⟨bytes.toNat, off, dst, [], []⟩

def nodeSite? (ctx : LowerCtx) (n : LowerNode) : Option Site :=
  nodeSiteWithFacts? (atLoc ctx.target (computeRegFacts ctx.target) n.irLoc) ctx n

/-- Live representations, captured join environments and hidden helper result pointers
must survive the one register written by `stackAddr`. -/
def NodePreserves (ctx : LowerCtx) (n s : LowerNode) (dst : MonoVar) (site : Site) : Prop :=
  s.irLoc = { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 1 } ∧ Flow n s ∧
  (∀ q ∈ s.jpMap, q ∈ n.jpMap) ∧ jpProtected ctx site.dst s.jpMap ∧
  (match modeOf ctx n.irLoc.helperLabel? with
    | none => True
    | some sg => sg.out ≠ site.dst) ∧
  (dst, .ctorTag 0 [.reg site.dst, .erased]) ∈ s.varMap ∧
  ∀ p ∈ s.varMap, if p.1 = dst then p.2 = .ctorTag 0 [.reg site.dst, .erased]
    else p ∈ n.varMap ∧ avoids site.dst p.2 = true

instance (ctx : LowerCtx) (n s : LowerNode) (dst : MonoVar) (site : Site) :
    Decidable (NodePreserves ctx n s dst site) := by
  unfold NodePreserves
  split
  all_goals infer_instance

/-- Byte width of a memory access size. -/
def memSizeBytes : MemSize → Nat
  | .b1 => 1
  | .b2 => 2
  | .b4 => 4
  | .b8 => 8

/-- A helper's packed-pointer parameter `ptr` never escapes and only loads/stores
    within `[0, bound)` bytes relative to `ptr`. -/
def helperPtrUsesBounded (hf : Func) (ptr : VReg) (bound : Int) : Bool :=
  hf.blocks.toList.all fun b =>
    !b.params.toList.contains ptr &&
    !b.term.directUses.contains ptr &&
    b.term.edges.all (fun e => !e.2.toList.contains ptr) &&
    b.stmts.toList.all fun stmt =>
      stmt.defReg? != some ptr &&
      if !stmt.usedRegs.toList.contains ptr then true
      else match stmt with
        | .load w dst base off =>
          base == ptr && dst != ptr && decide (0 ≤ off.toInt ∧ off.toInt + (memSizeBytes w : Int) ≤ bound)
        | .store w base off val =>
          base == ptr && val != ptr && decide (0 ≤ off.toInt ∧ off.toInt + (memSizeBytes w : Int) ≤ bound)
        | _ => false

/-- Check that `d` is defined once, used once, and never appears in params, terminators, or edges. -/
def vregSinglePackDefUse (f : Func) (d : VReg) : Bool :=
  !f.params.toList.contains d &&
  let bs := f.blocks.toList
  let allStmts := bs.flatMap (fun b => b.stmts.toList)
  let defs := (allStmts.filter (fun st => st.defReg? == some d)).length
  let uses := (allStmts.filter (fun st => st.usedRegs.toList.contains d)).length
  let noTerm := bs.all fun b =>
    !b.params.toList.contains d &&
    !b.term.directUses.contains d &&
    b.term.edges.all (fun e => !e.2.toList.contains d)
  defs == 1 && uses == 1 && noTerm

/-- Consume consecutive 8-byte `storeStack` writes starting at `off + 8 * k`. -/
def matchConsecutiveStores (off : Int16) : Nat → List Stmt → Nat × List Stmt
  | k, .storeStack .b8 o v :: rest =>
    if o.toInt == off.toInt + (8 * k : Int) then matchConsecutiveStores off (k + 1) rest
    else (k, .storeStack .b8 o v :: rest)
  | k, rest => (k, rest)

/-- Program-aware block reservation scan: single-use packed helper calls whose callee
    accesses `[0, 8 * (k + 2))` reserve exactly their `k + 2` 8-byte words. Every other
    address-taken `stackAddr` falls back to full `[off, 0)` reservation up to r10. -/
def blockReservationsProg (p : Program) (f : Func) (s : Site) : Nat → List Stmt → List Int16
  | 0, stmts => stmts.flatMap (stmtReservations s)
  | _ + 1, [] => []
  | fuel + 1, .stackAddr d off :: rest =>
    if d = s.dst ∧ off = s.off then
      blockReservationsProg p f s fuel rest
    else
      match matchConsecutiveStores off 0 rest with
      | (k, .call _ lbl args :: tail) =>
        let packedOk :=
          args.toList.getLast? == some d &&
          args.toList.count d == 1 &&
          vregSinglePackDefUse f d &&
          decide (off.toInt + (8 * (k + 2) : Int) ≤ 0) &&
          match findHelper? p.helpers.toList lbl with
          | some hf =>
            args.size == hf.params.size &&
            match hf.params.back? with
            | some ptr => helperPtrUsesBounded hf ptr (8 * (k + 2) : Int)
            | none => false
          | none => false
        if packedOk then
          (List.range (k + 2)).map (fun (i : Nat) => Int16.ofInt (off.toInt + (8 * i : Int))) ++
            blockReservationsProg p f s fuel tail
        else
          stmtReservations s (.stackAddr d off) ++ blockReservationsProg p f s fuel rest
      | _ => stmtReservations s (.stackAddr d off) ++ blockReservationsProg p f s fuel rest
  | fuel + 1, stmt :: rest => stmtReservations s stmt ++ blockReservationsProg p f s fuel rest

/-- Program-aware IR reservation scan preserving the single-exemption guarantee. -/
def irReservationsProg (p : Program) (f : Func) (s : Site) : List Int16 :=
  let stmts := f.blocks.toList.flatMap (fun b => b.stmts.toList)
  let selected := stmts.filter (fun stmt => match stmt with
    | .stackAddr d off => d == s.dst && off == s.off
    | _ => false)
  f.blocks.toList.flatMap (fun b => blockReservationsProg p f s b.stmts.size b.stmts.toList) ++
    if selected.length ≤ 1 then [] else [s.off]

def reservationsProg (p : Program) (f : Func) (s : Site) : List Int16 :=
  s.spills ++ s.abi ++ irReservationsProg p f s

/-- Program-aware frame layout predicate using bounded packed-call reservations. -/
def LayoutProg (p : Program) (f : Func) (s : Site) : Prop :=
  0 < s.bytes ∧ s.bytes ≤ align8 s.bytes ∧
  slotInFrame f s.off ∧ s.off.toInt + (align8 s.bytes : Int) ≤ 0 ∧
  ∀ r ∈ reservationsProg p f s,
    s.off.toInt + (align8 s.bytes : Int) ≤ r.toInt ∨ r.toInt + 8 ≤ s.off.toInt

instance (p : Program) (f : Func) (s : Site) : Decidable (LayoutProg p f s) := by
  unfold LayoutProg
  letI : Decidable (∀ r ∈ reservationsProg p f s,
      s.off.toInt + (align8 s.bytes : Int) ≤ r.toInt ∨ r.toInt + 8 ≤ s.off.toInt) :=
    List.decidableBAll _ _
  infer_instance

def checkStackAllocProg (p : Program) (f : Func) (s : Site) (stmt : Stmt) : Bool :=
  decide (LayoutProg p f s) && match stmt with
  | .stackAddr d off => d == s.dst && off == s.off
  | _ => false

theorem checkStackAllocProg_sound {p : Program} {f : Func} {s : Site} {stmt : Stmt}
    (h : checkStackAllocProg p f s stmt = true) : LayoutProg p f s ∧ stmt = .stackAddr s.dst s.off := by
  simp only [checkStackAllocProg, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hl, hi⟩ := h
  cases stmt
  all_goals try contradiction
  next d off =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    rcases hi with ⟨rfl, rfl⟩
    exact ⟨hl, rfl⟩

theorem LayoutProg.size_bound {p : Program} {f : Func} {s : Site} (h : LayoutProg p f s) :
    s.bytes ≤ 4096 := by
  have hlo := h.2.2.1.2.2.1
  have hhi := h.2.2.2.1
  have hn := h.2.1
  omega

theorem frontier_result_prog {p : Program} {f : Func} {s : Site} {mc : MonoMach} {st : IRState}
    (hl : LayoutProg p f s) (hf : Frontier s mc st) :
    mc.sp - sourceAlign8 (UInt64.ofNat s.bytes) = st.stackPtr + signExt16 s.off := by
  rw [hf, alignment_word s.bytes hl.size_bound, UInt64.add_sub_cancel]

theorem allocation_correspondence_prog {p : Program} {f : Func} {s : Site} {stmt : Stmt}
    (h : checkStackAllocProg p f s stmt = true) (ro : MonoRodata) (mc : MonoMach) (st : IRState)
    (hf : Frontier s mc st) :
    evalIRStmt stmt st = some (st.setVReg s.dst (mc.sp - sourceAlign8 (UInt64.ofNat s.bytes))) ∧
    evalMemPrim ro `LeanSVM.rawStackAlloc [.scalar (UInt64.ofNat s.bytes), .erased] mc =
      .val (okVal (.scalar (st.stackPtr + signExt16 s.off)))
        { mc with
          sp := st.stackPtr + signExt16 s.off
          host := { mc.host with stackSp := st.stackPtr + signExt16 s.off } } := by
  rw [(checkStackAllocProg_sound h).2]
  have hp := frontier_result_prog (checkStackAllocProg_sound h).1 hf
  constructor
  · change some (st.setVReg s.dst _) = _
    rw [hp]
  · rw [source_allocation, hp]

/-- Syntax evidence is independent of the operational frontier hypothesis. Reservations
are scanned from the actual function, including zero stores and bounded packed-call ABI slots. -/
def checkStackAllocNodeWithFacts (fs : List RegFact) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match n.srcCode, n.succs, nodeSiteWithFacts? fs ctx n, n.irLoc.func? ctx.target with
  | .letBind dst (.app fn _) body, [j], some site, some f =>
    match ctx.cert.nodes[j]? with
    | none => false
    | some s => checkStackAllocProg ctx.target f site (.stackAddr site.dst site.off) &&
        decide (fn = `LeanSVM.rawStackAlloc ∧ findDecl ctx.source fn = none ∧
          site.off.toInt = -(align8 site.bytes : Int) ∧ s.srcCode = body ∧
          NodePreserves ctx n s dst site)
  | _, _, _, _ => false

def checkStackAllocNode (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkStackAllocNodeWithFacts (atLoc ctx.target (computeRegFacts ctx.target) n.irLoc) ctx n

/-- Acceptance exposes both checked frame geometry and register-preservation evidence.
It deliberately does not infer a dynamic frontier from syntax alone. -/
theorem checkStackAllocNode_sound {ctx : LowerCtx} {n : LowerNode}
    (h : checkStackAllocNode ctx n = true) :
    ∃ dst fn args body j site f s,
      n.srcCode = .letBind dst (.app fn args) body ∧ n.succs = [j] ∧
      nodeSite? ctx n = some site ∧ n.irLoc.func? ctx.target = some f ∧
      ctx.cert.nodes[j]? = some s ∧ LayoutProg ctx.target f site ∧
      fn = `LeanSVM.rawStackAlloc ∧ findDecl ctx.source fn = none ∧
      site.off.toInt = -(align8 site.bytes : Int) ∧ s.srcCode = body ∧
      NodePreserves ctx n s dst site := by
  unfold checkStackAllocNode checkStackAllocNodeWithFacts at h
  split at h
  next dst fn args body j site f hc hs hsite hf =>
    split at h
    next => contradiction
    next s hn =>
      obtain ⟨hl, hp⟩ := Bool.and_eq_true_iff.mp h
      exact ⟨dst, fn, args, body, j, site, f, s, hc, hs, hsite, hf, hn,
        (checkStackAllocProg_sound hl).1, of_decide_eq_true hp⟩
  next => contradiction

/-- Allocation writes only its destination register, including for nested live values. -/
theorem stackAlloc_preserves_live_values {f : Func} {site : Site} {stmt : Stmt}
    (h : checkStackAlloc f site stmt = true) (st : IRState) (rep : VarRep) (v : MonoVal)
    (ha : avoids site.dst rep = true) (hv : rep.Matches st v) :
    ∃ st', evalIRStmt stmt st = some st' ∧ rep.Matches st' v := by
  rw [(checkStackAlloc_sound h).2]
  exact ⟨st.setVReg site.dst (st.stackPtr + signExt16 site.off), rfl,
    matches_write _ _ _ _ v ha hv⟩

/-- Unlike `StateRelWith`, this relation records both host cursors without identifying them.
A consumer must prove a cursor-aware syscall rule before using it for composition. -/
def StateRelABI (site : Site) (cursor : AllocationCursor) (mc : MonoMach) (ic : IRCursor) : Prop :=
  cursor.Rel mc ic ∧ Frontier site mc ic.st

/-- Local operational simulation: the host cursor stays fixed on the IR side, and all
source cursor changes are explicitly recorded. No reachable-frontier premise is hidden. -/
theorem stackAlloc_simulationABI {f : Func} {site : Site} {stmt : Stmt}
    (h : checkStackAlloc f site stmt = true) (ro : MonoRodata)
    (cursor : AllocationCursor) (mc : MonoMach) (ic : IRCursor)
    (hr : StateRelABI site cursor mc ic) :
    let ptr := ic.st.stackPtr + signExt16 site.off
    let mc' : MonoMach := { mc with sp := ptr, host := { mc.host with stackSp := ptr } }
    let ic' := { ic with st := ic.st.setVReg site.dst ptr }
    evalIRStmt stmt ic.st = some ic'.st ∧
    evalMemPrim ro `LeanSVM.rawStackAlloc [.scalar (UInt64.ofNat site.bytes), .erased] mc =
      .val (okVal (.scalar ptr)) mc' ∧
    (AllocationCursor.mk ptr ptr cursor.hostCursor).Rel mc' ic' := by
  dsimp only
  have hc := allocation_correspondence h ro mc ic.st hr.2
  have hf := frontier_result (checkStackAlloc_sound h).1 hr.2
  rw [hf] at hc
  refine ⟨hc.1, hc.2, rfl, rfl, hr.1.2.2.1, ?_⟩
  simpa only using hr.1.2.2.2

theorem stackAlloc_simulationABI_prog {p : Program} {f : Func} {site : Site} {stmt : Stmt}
    (h : checkStackAllocProg p f site stmt = true) (ro : MonoRodata)
    (cursor : AllocationCursor) (mc : MonoMach) (ic : IRCursor)
    (hr : StateRelABI site cursor mc ic) :
    let ptr := ic.st.stackPtr + signExt16 site.off
    let mc' : MonoMach := { mc with sp := ptr, host := { mc.host with stackSp := ptr } }
    let ic' := { ic with st := ic.st.setVReg site.dst ptr }
    evalIRStmt stmt ic.st = some ic'.st ∧
    evalMemPrim ro `LeanSVM.rawStackAlloc [.scalar (UInt64.ofNat site.bytes), .erased] mc =
      .val (okVal (.scalar ptr)) mc' ∧
    (AllocationCursor.mk ptr ptr cursor.hostCursor).Rel mc' ic' := by
  dsimp only
  have hc := allocation_correspondence_prog h ro mc ic.st hr.2
  have hf := frontier_result_prog (checkStackAllocProg_sound h).1 hr.2
  rw [hf] at hc
  refine ⟨hc.1, hc.2, rfl, rfl, hr.1.2.2.1, ?_⟩
  simpa only using hr.1.2.2.2

/-- An exact-host intermediate relation cannot simulate allocation when the cursors differ.
This obstruction is independent of frame geometry and memory privacy. -/
theorem allocation_requires_cursor_relation (host : SvmMeta) (ptr : UInt64)
    (hne : ptr ≠ host.stackSp) : { host with stackSp := ptr } ≠ host := by
  intro he
  exact hne (congrArg SvmMeta.stackSp he)

/-- Nonwrapping frame geometry. The caller's entire frame lies below account memory. -/
structure Frame (f : Func) (r10 : Ptr) : Prop where
  below : r10.toNat ≤ ACC_MEM_LO.toNat
  fits : f.stackAllocBytes ≤ r10.toNat

def scratch (f : Func) (r10 : Ptr) (_ : Input) (a : Ptr) : Prop :=
  r10.toNat - f.stackAllocBytes ≤ a.toNat ∧ a.toNat < r10.toNat

/-- Canonicalize only the internal allocation cursor, retaining every other host field. -/
def observe (o : Output) : Output :=
  LowerObservation.observe o

def UserObsEq (f : Func) (r10 : Ptr) (x : Input) (a b : Output) : Prop :=
  ObsEqOutside (scratch f r10) x (observe a) (observe b)

theorem userObsEq_of_equal (f : Func) (r10 : Ptr) (x : Input) (rc : UInt64)
    (m₁ m₂ : Ptr → UInt8) (h₁ h₂ : SvmMeta)
    (hh : { h₁ with stackSp := 0 } = { h₂ with stackSp := 0 }) (hm : m₁ = m₂) :
    UserObsEq f r10 x ⟨rc, m₁, h₁⟩ ⟨rc, m₂, h₂⟩ :=
  ⟨rfl, hh, fun a _ => congrFun hm a⟩

theorem account_memory_exact {f : Func} {r10 : Ptr} (hf : Frame f r10)
    {x : Input} {a b : Output} (h : UserObsEq f r10 x a b) (p : Ptr)
    (hp : ACC_MEM_LO.toNat ≤ p.toNat) : a.finalMem p = b.finalMem p := by
  apply h.2.2 p
  unfold scratch
  have hb := hf.below
  omega

theorem host_observations_exact {f : Func} {r10 : Ptr} {x : Input} {a b : Output}
    (h : UserObsEq f r10 x a b) :
    a.retCode = b.retCode ∧
    { a.finalHost with stackSp := 0 } = { b.finalHost with stackSp := 0 } :=
  ⟨h.1, h.2.1⟩

/-- Dynamic bumps preserve all user observations, for arbitrary memory and host effects. -/
theorem bump_observations (f : Func) (r10 : Ptr) (x : Input)
    (mem : Ptr → UInt8) (host : SvmMeta) (rc sp₁ sp₂ : UInt64) :
    UserObsEq f r10 x ⟨rc, mem, { host with stackSp := sp₁ }⟩
      ⟨rc, mem, { host with stackSp := sp₂ }⟩ :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

theorem UserObsEq.trans {f : Func} {r10 : Ptr} {x : Input} {a b c : Output}
    (hab : UserObsEq f r10 x a b) (hbc : UserObsEq f r10 x b c) : UserObsEq f r10 x a c :=
  ObsEqOutside.trans hab hbc

/-- Allocation changes no memory, return code, or host effect in an already related run. -/
theorem allocation_preserves_observations {f : Func} {r10 : Ptr} {x : Input} {a b : Output}
    (h : UserObsEq f r10 x a b) (sp : UInt64) :
    UserObsEq f r10 x { a with finalHost := { a.finalHost with stackSp := sp } } b :=
  h

/-- A checked site selects a nonwrapping byte interval strictly below r10. -/
theorem buffer_bounds {f : Func} {s : Site} {r10 : Ptr}
    (hf : Frame f r10) (hl : Layout f s) :
    (r10 + signExt16 s.off).toNat = ((r10.toNat : Int) + s.off.toInt).toNat ∧
    r10.toNat - f.stackAllocBytes ≤ (r10 + signExt16 s.off).toNat ∧
    (r10 + signExt16 s.off).toNat + s.bytes ≤ r10.toNat := by
  obtain ⟨_, hn, ⟨_, hlo, _, _⟩, hhi, _⟩ := hl
  have hfit := hf.fits
  have hr := r10.toNat_lt
  rw [Int.ofNat_eq_natCast] at hlo
  rw [signExt16_ofInt]
  simp only [UInt64.toNat_add, UInt64.ofInt, UInt64.toNat_ofNat']
  omega

theorem buffer_private {f : Func} {s : Site} {r10 : Ptr} (hf : Frame f r10)
    (hl : Layout f s) (x : Input) (a : Ptr)
    (ha : inSpan (r10 + signExt16 s.off) (UInt64.ofNat s.bytes) a)
    (hn : s.bytes < 2 ^ 64) : scratch f r10 x a := by
  have hb := buffer_bounds hf hl
  unfold inSpan at ha
  simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn] at ha
  unfold scratch
  omega

/-- Signed buffer bytes cannot intersect any spill or ABI word accepted by the checker. -/
theorem reserved_disjoint {f : Func} {s : Site} (hl : Layout f s)
    (r : Int16) (hr : r ∈ reservations f s) (i j : Nat) (hi : i < s.bytes) (hj : j < 8) :
    s.off.toInt + (i : Int) ≠ r.toInt + (j : Int) := by
  have hsep := hl.2.2.2.2 r hr
  have hn := hl.2.1
  omega

/-- The actual reservation scan separates every buffer byte from existing frame words. -/
theorem stackAlloc_preserves_frame_separation {f : Func} {site : Site} {stmt : Stmt}
    (h : checkStackAlloc f site stmt = true) (r : Int16) (hr : r ∈ reservations f site)
    (i j : Nat) (hi : i < site.bytes) (hj : j < 8) :
    site.off.toInt + (i : Int) ≠ r.toInt + (j : Int) :=
  reserved_disjoint (checkStackAlloc_sound h).1 r hr i j hi hj

/-- Separation survives modular pointer arithmetic, even for a wrapped reserved address. -/
theorem reserved_addresses_disjoint {f : Func} {s : Site} (hl : Layout f s)
    (r10 : Ptr) (r : Int16) (hr : r ∈ reservations f s)
    (i j : Nat) (hi : i < s.bytes) (hj : j < 8) :
    r10 + signExt16 s.off + UInt64.ofNat i ≠ r10 + signExt16 r + UInt64.ofNat j := by
  have hslo := s.off.le_toInt
  have hshi := s.off.toInt_lt
  have hrlo := r.le_toInt
  have hrhi := r.toInt_lt
  have hn := hl.size_bound
  have hsep := reserved_disjoint hl r hr i j hi hj
  intro he
  have he' := congrArg UInt64.toNat he
  simp only [UInt64.toNat_add, signExt16_ofInt, UInt64.ofInt, UInt64.toNat_ofNat'] at he'
  omega

/-- Every actual scanned IR reservation and covered backend slot has disjoint addresses. -/
theorem actual_reserved_addresses_disjoint {f : Func} {s : Site} {spillSlots : List Int16}
    (hl : Layout f s) (hc : SpillCover s spillSlots) (r10 : Ptr) (r : Int16)
    (hr : ReservationsComplete f s spillSlots r) (i j : Nat) (hi : i < s.bytes) (hj : j < 8) :
    r10 + signExt16 s.off + UInt64.ofNat i ≠ r10 + signExt16 r + UInt64.ofNat j :=
  reserved_addresses_disjoint hl r10 r (complete_reserved hc hr) i j hi hj

/-- Registers checked by the allocation certificate, including terminators and edge arguments. -/
def CertifiedReg (f : Func) (alloc : AllocResult) (v : VReg) : Prop :=
  v ∈ f.params.toList ∨ ∃ b ∈ alloc.orderedBlocks.toList,
    v ∈ b.params.toList ∨ v ∈ b.term.directUses ∨
    (∃ edge ∈ b.term.edges, v ∈ edge.2.toList) ∨
    ∃ stmt ∈ b.stmts.toList, stmt.defReg? = some v ∨ v ∈ stmt.usedRegs.toList

private theorem certified_spill_bound {f : Func} {alloc : AllocResult}
    {inCert outCert : List (BlockId × List VReg)}
    (hc : checkAllocCert f alloc inCert outCert = true) {v : VReg} (hv : CertifiedReg f alloc v)
    {r : Int16} (hr : getLoc alloc v = .stack r) :
    r.toInt ≤ -(alignedBaseStack f.stackAllocBytes : Int) - 8 := by
  have hcert := hc
  unfold checkAllocCert at hcert
  dsimp only at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcert
  have valid (h : vregLocValid (alignedBaseStack f.stackAllocBytes) alloc.totalStackBytes alloc v = true) :
      r.toInt ≤ -(alignedBaseStack f.stackAllocBytes : Int) - 8 := by
    have hw := (vregLocValid_sound _ _ _ _ h).1
    rw [hr] at hw
    exact ((locWellFormed_sound _ _).2.1 r hw).1
  rcases hv with hp | ⟨b, hb, hp | ht | he | hs⟩
  · exact valid (hcert.1.1.2 v hp).1
  · exact valid (((hcert.2 b hb).1.1.1.1.1 v hp).1.1)
  · exact valid ((hcert.2 b hb).1.1.2 v ht)
  · obtain ⟨⟨tgt, args⟩, hedge, ha⟩ := he
    have hok := (hcert.2 b hb).1.1.1.2 (tgt, args) hedge
    cases hfind : findBlock? alloc.orderedBlocks.toList tgt with
    | none => simp [hfind] at hok
    | some tb =>
      simp only [hfind, Bool.and_eq_true, List.all_eq_true] at hok
      exact valid ((hok.1.2 v ha).2)
  · obtain ⟨stmt, ht, hv⟩ := hs
    exact ((checkAllocCert_stack_frame_sound f alloc inCert outCert hc).2.2 b hb stmt ht v hv r hr).1

/-- Validated backend spill slots are disjoint without caller-supplied spill declarations. -/
theorem backend_spill_addresses_disjoint {f : Func} {site : Site} {alloc : AllocResult}
    {inCert outCert : List (BlockId × List VReg)}
    (hc : checkAllocCert f alloc inCert outCert = true) (hl : Layout f site)
    {v : VReg} (hv : CertifiedReg f alloc v)
    {r : Int16} (hr : getLoc alloc v = .stack r) (r10 : Ptr)
    (i j : Nat) (hi : i < site.bytes) (hj : j < 8) :
    r10 + signExt16 site.off + UInt64.ofNat i ≠ r10 + signExt16 r + UInt64.ofNat j := by
  have hs := certified_spill_bound hc hv hr
  have hbase : f.stackAllocBytes ≤ alignedBaseStack f.stackAllocBytes := by
    unfold alignedBaseStack
    omega
  have hlo := hl.2.2.1.2.1
  rw [Int.ofNat_eq_natCast] at hlo
  have hsep : site.off.toInt + (i : Int) ≠ r.toInt + (j : Int) := by omega
  have hslo := site.off.le_toInt
  have hshi := site.off.toInt_lt
  have hrlo := r.le_toInt
  have hrhi := r.toInt_lt
  have hn := hl.size_bound
  intro he
  have he' := congrArg UInt64.toNat he
  simp only [UInt64.toNat_add, signExt16_ofInt, UInt64.ofInt, UInt64.toNat_ofNat'] at he'
  omega

/-- The exact five stores performed by the host clock syscall. -/
def clockWrite (p : Ptr) (s : SvmState) : SvmState :=
  ((((s.writeU64 p s.slot).writeU64 (p + 8) s.epochStartTimestamp).writeU64
    (p + 16) s.epoch).writeU64 (p + 24) s.leaderScheduleEpoch).writeU64
      (p + 32) s.unixTimestamp

theorem clock_runs (p : Ptr) (s : SvmState) (hne : p ≠ 0)
    (hb : p.toNat < ACC_MEM_LO.toNat) (ha : p.toNat % 8 = 0) :
    sysGetClock p s = .ok 0 (clockWrite p s) := by
  simp [sysGetClock, hne, Nat.not_le.mpr hb, ha, clockWrite]

theorem clock_reads (p : Ptr) (s : SvmState) (hne : p ≠ 0)
    (hb : p.toNat < ACC_MEM_LO.toNat) (ha : p.toNat % 8 = 0) :
    rawLoadU64 p (clockWrite p s) = .ok s.slot (clockWrite p s) ∧
    rawLoadU64 (p + 32) (clockWrite p s) = .ok s.unixTimestamp (clockWrite p s) := by
  obtain ⟨t, ht, hslot, _, _, _, htime⟩ := (sysGetClock_spec p s).2 hne hb ha
  rw [clock_runs p s hne hb ha] at ht
  cases ht
  exact ⟨congrArg (fun v => SvmStep.ok v (clockWrite p s)) hslot,
    congrArg (fun v => SvmStep.ok v (clockWrite p s)) htime⟩

/-- Each of the five eight-byte writes is a subspan of the 40-byte buffer. -/
theorem clock_word_within (p c a : Ptr) (hc : c.toNat ≤ 32)
    (hb : p.toNat + 40 ≤ 2 ^ 64) (ha : inSpan (p + c) 8 a) : inSpan p 40 a := by
  have he : (p + c).toNat = p.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
  unfold inSpan at ha ⊢
  rw [he] at ha
  change p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + 40
  change p.toNat + c.toNat ≤ a.toNat ∧ a.toNat < p.toNat + c.toNat + 8 at ha
  omega

private theorem clock_word_outside (s : SvmState) (p c a v : Ptr) (hc : c.toNat ≤ 32)
    (hb : p.toNat + 40 ≤ 2 ^ 64) (ha : ¬ inSpan p 40 a) :
    (s.writeU64 (p + c) v).mem a = s.mem a := by
  have he : (p + c).toNat = p.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
  apply mem_writeU64_outside_span
  · rw [he]
    omega
  · exact fun hw => ha (clock_word_within p c a hc hb hw)

theorem clock_frame (p : Ptr) (s : SvmState) (hb : p.toNat + 40 ≤ 2 ^ 64) :
    (∀ a, ¬ inSpan p 40 a → (clockWrite p s).mem a = s.mem a) ∧
    (clockWrite p s).toMeta = s.toMeta := by
  constructor
  · intro a ha
    unfold clockWrite
    rw [clock_word_outside _ p 32 a _ (by decide) hb ha,
      clock_word_outside _ p 24 a _ (by decide) hb ha,
      clock_word_outside _ p 16 a _ (by decide) hb ha,
      clock_word_outside _ p 8 a _ (by decide) hb ha]
    simpa only [UInt64.add_zero] using clock_word_outside s p 0 a s.slot (by decide) hb ha
  · rfl

/-- A nonzero aligned frame pointer makes the checked clock buffer syscall-admissible. -/
theorem clock_admissible {f : Func} {s : Site} {r10 : Ptr} (hf : Frame f r10)
    (hl : Layout f s) (hn : s.bytes = 40) (halign : r10.toNat % 8 = 0)
    (hpos : f.stackAllocBytes < r10.toNat) :
    let p := r10 + signExt16 s.off
    p ≠ 0 ∧ p.toNat < ACC_MEM_LO.toNat ∧ p.toNat % 8 = 0 ∧ p.toNat + 40 ≤ 2 ^ 64 := by
  dsimp only
  have hb := buffer_bounds hf hl
  have hmod := hl.2.2.1.1
  have hhi := hf.below
  have hr := r10.toNat_lt
  rw [hn] at hb
  constructor
  · intro hz
    rw [hz] at hb
    change _ ∧ _ ≤ 0 ∧ _ at hb
    omega
  · refine ⟨by omega, ?_, by omega⟩
    omega

/-- Deterministic, successful host call, exact field loads, and a precise memory frame. -/
theorem static_clock {f : Func} {site : Site} {stmt : Stmt} {r10 : Ptr}
    (hc : checkStackAlloc f site stmt = true) (hf : Frame f r10)
    (hn : site.bytes = 40) (halign : r10.toNat % 8 = 0)
    (hpos : f.stackAllocBytes < r10.toNat) (s : SvmState) :
    let p := r10 + signExt16 site.off
    sysGetClock p s = .ok 0 (clockWrite p s) ∧
    rawLoadU64 p (clockWrite p s) = .ok s.slot (clockWrite p s) ∧
    rawLoadU64 (p + 32) (clockWrite p s) = .ok s.unixTimestamp (clockWrite p s) ∧
    (∀ a, ¬ inSpan p 40 a → (clockWrite p s).mem a = s.mem a) ∧
    (clockWrite p s).toMeta = s.toMeta := by
  obtain ⟨hne, hb, ha, hw⟩ := clock_admissible hf (checkStackAlloc_sound hc).1 hn halign hpos
  exact ⟨clock_runs _ s hne hb ha, (clock_reads _ s hne hb ha).1,
    (clock_reads _ s hne hb ha).2, clock_frame _ s hw⟩

theorem clock_reserved_outside {f : Func} {site : Site} (hl : Layout f site)
    (hn : site.bytes = 40) (r10 : Ptr) (r : Int16) (hr : r ∈ reservations f site)
    (j : Nat) (hj : j < 8) :
    ¬ inSpan (r10 + signExt16 site.off) 40 (r10 + signExt16 r + UInt64.ofNat j) := by
  intro ha
  let p := r10 + signExt16 site.off
  let addr := r10 + signExt16 r + UInt64.ofNat j
  let i := addr.toNat - p.toNat
  change p.toNat ≤ addr.toNat ∧ addr.toNat < p.toNat + 40 at ha
  have hi : i < site.bytes := by
    dsimp only [i]
    omega
  have he : p + UInt64.ofNat i = addr := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
    have hb := addr.toNat_lt
    dsimp only [i]
    omega
  exact reserved_addresses_disjoint hl r10 r hr i j hi hj he

/-- The host clock cannot overwrite any declared machine spill or ABI result byte. -/
theorem clock_reserved_unchanged {f : Func} {site : Site} {r10 : Ptr}
    (hf : Frame f r10) (hl : Layout f site) (hn : site.bytes = 40)
    (s : SvmState) (r : Int16) (hr : r ∈ reservations f site) (j : Nat) (hj : j < 8) :
    (clockWrite (r10 + signExt16 site.off) s).mem (r10 + signExt16 r + UInt64.ofNat j) =
      s.mem (r10 + signExt16 r + UInt64.ofNat j) := by
  have hb := buffer_bounds hf hl
  have hr10 := r10.toNat_lt
  have hw : (r10 + signExt16 site.off).toNat + 40 ≤ 2 ^ 64 := by omega
  exact (clock_frame _ s hw).1 _ (clock_reserved_outside hl hn r10 r hr j hj)

/-- Preservation covers automatically scanned IR ABI words and every covered backend spill. -/
theorem clock_actual_reserved_unchanged {f : Func} {site : Site} {r10 : Ptr}
    {spillSlots : List Int16} (hc : SpillCover site spillSlots)
    (hf : Frame f r10) (hl : Layout f site) (hn : site.bytes = 40)
    (s : SvmState) (r : Int16) (hr : ReservationsComplete f site spillSlots r)
    (j : Nat) (hj : j < 8) :
    (clockWrite (r10 + signExt16 site.off) s).mem (r10 + signExt16 r + UInt64.ofNat j) =
      s.mem (r10 + signExt16 r + UInt64.ofNat j) :=
  clock_reserved_unchanged hf hl hn s r (complete_reserved hc hr) j hj

/-- The actual certified backend spills retain every byte after the host clock writes. -/
theorem clock_backend_spill_unchanged {f : Func} {site : Site} {alloc : AllocResult} {r10 : Ptr}
    {inCert outCert : List (BlockId × List VReg)}
    (hc : checkAllocCert f alloc inCert outCert = true) (hf : Frame f r10)
    (hl : Layout f site) (hn : site.bytes = 40)
    {v : VReg} (hv : CertifiedReg f alloc v)
    {r : Int16} (hr : getLoc alloc v = .stack r) (s : SvmState) (j : Nat) (hj : j < 8) :
    (clockWrite (r10 + signExt16 site.off) s).mem (r10 + signExt16 r + UInt64.ofNat j) =
      s.mem (r10 + signExt16 r + UInt64.ofNat j) := by
  have hbounds := buffer_bounds hf hl
  have hr10 := r10.toNat_lt
  have hw : (r10 + signExt16 site.off).toNat + 40 ≤ 2 ^ 64 := by omega
  apply (clock_frame _ s hw).1
  intro ha
  let p := r10 + signExt16 site.off
  let addr := r10 + signExt16 r + UInt64.ofNat j
  let i := addr.toNat - p.toNat
  change p.toNat ≤ addr.toNat ∧ addr.toNat < p.toNat + 40 at ha
  have hi : i < site.bytes := by
    dsimp only [i]
    omega
  have he : p + UInt64.ofNat i = addr := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
    have hb := addr.toNat_lt
    dsimp only [i]
    omega
  exact backend_spill_addresses_disjoint hc hl hv hr r10 i j hi hj he

/-- Clock writes preserve this policy on initially related outputs. The proof uses
the actual host stores and exact host metadata, not a general syscall assumption. -/
theorem clock_preserves_observations {f : Func} {site : Site} {r10 : Ptr}
    (hf : Frame f r10) (hl : Layout f site) (hn : site.bytes = 40)
    (x : Input) (a b : SvmState) (rc : UInt64)
    (h : UserObsEq f r10 x ⟨rc, a.mem, a.toMeta⟩ ⟨rc, b.mem, b.toMeta⟩) :
    let p := r10 + signExt16 site.off
    UserObsEq f r10 x ⟨rc, (clockWrite p a).mem, (clockWrite p a).toMeta⟩
      ⟨rc, (clockWrite p b).mem, (clockWrite p b).toMeta⟩ := by
  dsimp only
  have hb := buffer_bounds hf hl
  have hr := r10.toNat_lt
  have hw : (r10 + signExt16 site.off).toNat + 40 ≤ 2 ^ 64 := by omega
  refine ⟨rfl, ?_, ?_⟩
  · change { (clockWrite _ a).toMeta with stackSp := 0 } =
      { (clockWrite _ b).toMeta with stackSp := 0 }
    rw [(clock_frame _ a hw).2, (clock_frame _ b hw).2]
    exact h.2.1
  · intro addr hout
    have ha : ¬ inSpan (r10 + signExt16 site.off) 40 addr := by
      intro hin
      apply hout
      apply buffer_private hf hl x addr
      · have h40 : UInt64.ofNat 40 = 40 := by decide
        simpa only [hn, h40] using hin
      · omega
    change (clockWrite _ a).mem addr = (clockWrite _ b).mem addr
    rw [(clock_frame _ a hw).1 addr ha, (clock_frame _ b hw).1 addr ha]
    exact h.2.2 addr hout

/-! Concrete kernel witnesses use arbitrary memory and host clock values. -/

def witnessFunc : Func :=
  { name := "clock", params := #[], stackAllocBytes := 64
    blocks := #[{
      id := 0
      stmts := #[.stackAddr 1 (-40), .syscall (some 2) "sol_get_clock_sysvar" #[1],
        .load .b8 3 1 0, .load .b8 4 1 32]
      term := .ret 4 }] }

def clockSite : Site := ⟨40, -40, 1, [-72], [-48, -56]⟩

def framePointer : Ptr := 0x200001000

def clockPointer : Ptr := framePointer + signExt16 clockSite.off

theorem return_only_spilled_parameter :
    let f : Func := { witnessFunc with params := #[5], blocks := #[{ id := 0, stmts := #[], term := .ret 5 }] }
    let a : AllocResult := ⟨(∅ : Std.HashMap VReg Loc).insert 5 (.stack (-72)), f.blocks, 72, 1, false⟩
    checkAllocCert f a [] [] = true ∧ getLoc a 5 = .stack (-72) := by
  simp +decide [checkAllocCert, vregLocValid, getLoc, Term.edges, Term.directUses]

theorem clock_accepted : checkStackAlloc witnessFunc clockSite (.stackAddr 1 (-40)) = true := by
  decide

theorem unaligned_rejected :
    checkStackAlloc witnessFunc { clockSite with off := -41 } (.stackAddr 1 (-41)) = false := by
  decide

theorem out_of_frame_rejected :
    checkStackAlloc witnessFunc { clockSite with off := -80 } (.stackAddr 1 (-80)) = false := by
  decide

theorem overrun_rejected :
    checkStackAlloc witnessFunc { clockSite with off := -32 } (.stackAddr 1 (-32)) = false := by
  decide

theorem spill_overlap_rejected :
    checkStackAlloc witnessFunc { clockSite with spills := [-32] } (.stackAddr 1 (-40)) = false := by
  decide

theorem abi_overlap_rejected :
    checkStackAlloc witnessFunc { clockSite with abi := [-8] } (.stackAddr 1 (-40)) = false := by
  decide

/-- Empty ABI declarations cannot hide a real IR ABI store or reload. -/
def overlappingABIFunc : Func :=
  { witnessFunc with blocks := #[{
      id := 0
      stmts := #[.stackAddr 1 (-40), .storeStack .b8 (-8) 2, .loadStack .b8 3 (-8)]
      term := .ret 3 }] }

theorem empty_abi_actual_overlap_rejected :
    checkStackAlloc overlappingABIFunc { clockSite with abi := [] }
      (.stackAddr 1 (-40)) = false := by
  decide

theorem empty_abi_storeStackImm_overlap_rejected :
    checkStackAlloc
      { witnessFunc with blocks := #[{
          id := 0
          stmts := #[.stackAddr 1 (-40), .storeStackImm .b8 (-8) 0]
          term := .ret 4 }] }
      { clockSite with spills := [], abi := [] } (.stackAddr 1 (-40)) = false := by
  decide

/-- An address-taken ABI result buffer is protected even without explicit ABI declarations. -/
theorem empty_abi_address_buffer_overlap_rejected :
    checkStackAlloc
      { witnessFunc with blocks := #[{
          id := 0
          stmts := #[.stackAddr 1 (-40), .stackAddr 5 (-48)]
          term := .ret 4 }] }
      { clockSite with abi := [] } (.stackAddr 1 (-40)) = false := by
  decide

theorem wrong_instruction_rejected :
    checkStackAlloc witnessFunc clockSite (.stackAddr 1 (-48)) = false := by
  decide

theorem witness_frame : Frame witnessFunc framePointer := ⟨by decide, by decide⟩

theorem witness_source_allocation (ro : MonoRodata) (mem : Ptr → UInt8) (host : SvmMeta) :
    evalMemPrim ro `LeanSVM.rawStackAlloc [.scalar 40, .erased] ⟨mem, host, framePointer⟩ =
      .val (okVal (.scalar clockPointer)) ⟨mem, { host with stackSp := clockPointer }, clockPointer⟩ := by
  rw [source_allocation]
  have hp : framePointer - sourceAlign8 40 = clockPointer := by decide
  change RhsOut.val (okVal (.scalar (framePointer - sourceAlign8 40)))
    ⟨mem, { host with stackSp := framePointer - sourceAlign8 40 }, framePointer - sourceAlign8 40⟩ = _
  rw [hp]

theorem witness_clock (s : SvmState) :
    sysGetClock clockPointer s = .ok 0 (clockWrite clockPointer s) ∧
    rawLoadU64 clockPointer (clockWrite clockPointer s) = .ok s.slot (clockWrite clockPointer s) ∧
    rawLoadU64 (clockPointer + 32) (clockWrite clockPointer s) =
      .ok s.unixTimestamp (clockWrite clockPointer s) ∧
    (∀ a, ¬ inSpan clockPointer 40 a → (clockWrite clockPointer s).mem a = s.mem a) ∧
    (clockWrite clockPointer s).toMeta = s.toMeta :=
  static_clock clock_accepted witness_frame rfl (by decide) (by decide) s

theorem witness_account_memory (s : SvmState) (a : Ptr) (ha : ACC_MEM_LO.toNat ≤ a.toNat) :
    (clockWrite clockPointer s).mem a = s.mem a := by
  apply (witness_clock s).2.2.2.1 a
  unfold inSpan
  change ¬ (0x200000fd8 ≤ a.toNat ∧ a.toNat < 0x200001000)
  change 0x400000000 ≤ a.toNat at ha
  omega

theorem witness_reserved_bytes (i j : Nat) (hi : i < 40) (hj : j < 8)
    (r : Int16) (hr : r ∈ clockSite.spills ++ clockSite.abi) :
    clockSite.off.toInt + (i : Int) ≠ r.toInt + (j : Int) :=
  reserved_disjoint (checkStackAlloc_sound clock_accepted).1 r
    (by simpa [reservations, irReservations, stmtReservations, witnessFunc, clockSite] using hr) i j hi hj

/-- The real host interpreter implements the same clock write, including all metadata. -/
theorem clock_host_call (s : SvmState) :
    solanaSyscallSem.call "sol_get_clock_sysvar" (clockPointer, 0, 0, 0, 0) s.mem s.toMeta =
      some (0, (clockWrite clockPointer s).mem, (clockWrite clockPointer s).toMeta) := by
  change (match sysGetClock clockPointer s with
    | .ok rc t => some (rc, t.mem, t.toMeta)
    | .err _ _ => none) = _
  rw [(witness_clock s).1]

def witnessState (s : SvmState) : IRState :=
  { vregs := fun _ => 0, mem := s.mem, stackPtr := framePointer,
    rodataBase := 0, rodataBytes := ByteArray.empty }

def witnessStart (s : SvmState) : IRCursor :=
  ⟨witnessFunc, 0, [.stackAddr 1 (-40), .syscall (some 2) "sol_get_clock_sysvar" #[1],
    .load .b8 3 1 0, .load .b8 4 1 32], witnessState s, s.toMeta⟩

def witnessEndState (s : SvmState) : IRState :=
  (((hostResult ((witnessState s).setVReg 1 clockPointer) (some 2) 0
    (clockWrite clockPointer s).mem).setVReg 3 s.slot).setVReg 4 s.unixTimestamp)

def witnessEnd (s : SvmState) : IRCursor :=
  ⟨witnessFunc, 0, [], witnessEndState s, (clockWrite clockPointer s).toMeta⟩

private theorem load_of_read (st : IRState) (s : SvmState) (base d : VReg) (off : Int16)
    (addr v : UInt64) (hm : st.mem = s.mem) (hp : st.vregs base + signExt16 off = addr)
    (hv : s.readU64 addr = v) :
    evalIRStmt (.load .b8 d base off) st = some (st.setVReg d v) := by
  simp only [evalIRStmt, hm, hp]
  rw [← svmState_readU64_eq_loadBytes, hv]

/-- Kernel execution witness: allocation, actual host syscall, slot load, timestamp load.
The initial memory and all clock values remain arbitrary. -/
theorem witness_ir_segments (p : Program) (s : SvmState) :
    IRSegs p (witnessStart s) (witnessEnd s) := by
  have ha : evalIRStmt (.stackAddr 1 (-40)) (witnessState s) =
      some ((witnessState s).setVReg 1 clockPointer) := by rfl
  refine .step (.plain rfl rfl ha) ?_
  refine .step (.syscall (rv := 0) (mem' := (clockWrite clockPointer s).mem)
    (env' := (clockWrite clockPointer s).toMeta) rfl ?_) ?_
  · simpa [witnessStart, witnessState, evalCallArgs, IRState.setVReg] using clock_host_call s
  · have hs := (witness_clock s).2.1
    have ht := (witness_clock s).2.2.1
    change SvmStep.ok ((clockWrite clockPointer s).readU64 clockPointer) _ = _ at hs
    change SvmStep.ok ((clockWrite clockPointer s).readU64 (clockPointer + 32)) _ = _ at ht
    have hs' := SvmStep.ok.inj hs
    have ht' := SvmStep.ok.inj ht
    refine .step (.plain (st1 := (hostResult ((witnessState s).setVReg 1 clockPointer)
      (some 2) 0 (clockWrite clockPointer s).mem).setVReg 3 s.slot) rfl rfl ?_) ?_
    · apply load_of_read _ (clockWrite clockPointer s) 1 3 0 clockPointer s.slot rfl ?_ hs'.1
      simp [hostResult, IRState.setVReg, IRState.setMem, show signExt16 0 = 0 from rfl]
    · refine .step (.plain (st1 := witnessEndState s) rfl rfl ?_) (.refl _)
      apply load_of_read _ (clockWrite clockPointer s) 1 4 32 (clockPointer + 32) s.unixTimestamp
        rfl ?_ ht'.1
      simp [hostResult, IRState.setVReg, IRState.setMem, show signExt16 32 = 32 from rfl]

theorem witness_ir_results (s : SvmState) :
    (witnessEndState s).vregs 3 = s.slot ∧ (witnessEndState s).vregs 4 = s.unixTimestamp ∧
    (witnessEndState s).mem = (clockWrite clockPointer s).mem := by
  simp [witnessEndState, hostResult, IRState.setVReg, IRState.setMem]

def witnessProgram : Program := { entry := witnessFunc, rodata := ByteArray.empty }

def witnessInput (s : SvmState) : Input :=
  { ptr := ACC_MEM_LO, initMem := s.mem, initStackSp := framePointer, hostState := s.toMeta }

theorem witness_ir_return (s : SvmState) :
    (witnessEnd s).Ret s.unixTimestamp (clockWrite clockPointer s).mem
      (clockWrite clockPointer s).toMeta := by
  refine ⟨rfl, witnessFunc.blocks[0]!, rfl, ?_, (witness_ir_results s).2.2, rfl⟩
  change evalIRTerm (.ret 4) (witnessEndState s) = _
  simp only [evalIRTerm, (witness_ir_results s).2.1]

/-- A complete fuel-free execution also reaches a real return block. -/
theorem witness_ir_execution (s : SvmState) :
    IRHalts witnessProgram (witnessInput s)
      ⟨s.unixTimestamp, (clockWrite clockPointer s).mem, (clockWrite clockPointer s).toMeta⟩ := by
  apply irRun_to_halts
  refine ⟨witnessFunc.blocks[0]!, rfl, witnessEnd s, ?_, witness_ir_return s⟩
  exact witness_ir_segments witnessProgram s

/-- The corresponding real source primitive sequence returns both clock fields. -/
def sourceClockProgram : SolanaM (UInt64 × UInt64) := do
  let p ← rawStackAlloc 40
  let _ ← sysGetClock p
  let slot ← rawLoadU64 p
  let timestamp ← rawLoadU64 (p + 32)
  pure (slot, timestamp)

theorem runtime_allocation (s : SvmState) :
    rawStackAlloc 40 { s with stackSp := framePointer } =
      .ok clockPointer { s with stackSp := clockPointer } := by
  have hp : framePointer - sourceAlign8 40 = clockPointer := by decide
  change SvmStep.ok (framePointer - sourceAlign8 40)
    { s with stackSp := framePointer - sourceAlign8 40 } = _
  rw [hp]

private theorem source_sequence_of_steps (s a t : SvmState) (p slot timestamp : UInt64)
    (ha : rawStackAlloc 40 s = .ok p a) (hc : sysGetClock p a = .ok 0 t)
    (hs : rawLoadU64 p t = .ok slot t) (ht : rawLoadU64 (p + 32) t = .ok timestamp t) :
    sourceClockProgram s = .ok (slot, timestamp) t := by
  unfold sourceClockProgram
  simp only [Bind.bind, Pure.pure, SolanaM.bind, ha, hc, hs, ht, SolanaM.pure]

theorem witness_source_sequence (s : SvmState) :
    sourceClockProgram { s with stackSp := framePointer } =
      .ok (s.slot, s.unixTimestamp) (clockWrite clockPointer { s with stackSp := clockPointer }) := by
  exact source_sequence_of_steps _ _ _ _ _ _ (runtime_allocation s)
    (witness_clock _).1 (witness_clock _).2.1 (witness_clock _).2.2.1

theorem clock_memory (p : Ptr) (s : SvmState) :
    (clockWrite p s).mem =
      storeBytes (storeBytes (storeBytes (storeBytes (storeBytes s.mem p .b8 s.slot)
        (p + 8) .b8 s.epochStartTimestamp) (p + 16) .b8 s.epoch)
          (p + 24) .b8 s.leaderScheduleEpoch) (p + 32) .b8 s.unixTimestamp := by
  unfold clockWrite
  rw [svmState_writeU64_eq_storeBytes, svmState_writeU64_eq_storeBytes,
    svmState_writeU64_eq_storeBytes, svmState_writeU64_eq_storeBytes, svmState_writeU64_eq_storeBytes]

theorem clock_memory_bump (p sp : UInt64) (s : SvmState) :
    (clockWrite p { s with stackSp := sp }).mem = (clockWrite p s).mem := by
  rw [clock_memory, clock_memory]

theorem clock_host_bump (p sp : UInt64) (s : SvmState) (hb : p.toNat + 40 ≤ 2 ^ 64) :
    { (clockWrite p { s with stackSp := sp }).toMeta with stackSp := 0 } =
      { (clockWrite p s).toMeta with stackSp := 0 } := by
  rw [(clock_frame p _ hb).2, (clock_frame p _ hb).2]
  rfl

/-- The extracted source sequence, including explicit unwrapping of primitive results. -/
def witnessMonoBody : MonoCode :=
  .letBind 1 (.app `LeanSVM.rawStackAlloc [.lit (.uint64 40), .erased])
    (.letBind 2 (.proj 0 1)
      (.letBind 3 (.externCall "sol_get_clock_sysvar" [.var 2])
        (.letBind 4 (.app `LeanSVM.rawLoadU64 [.var 2, .erased])
          (.letBind 5 (.proj 0 4)
            (.letBind 6 (.app `UInt64.add [.var 2, .lit (.uint64 32)])
              (.letBind 7 (.app `LeanSVM.rawLoadU64 [.var 6, .erased])
                (.letBind 8 (.proj 0 7) (.ret 8))))))))

def witnessMonoProgram : MonoProgram := ⟨`clock, [⟨`clock, [0], witnessMonoBody⟩]⟩

def witnessRodata : MonoRodata := []

/-- Symbolic execution of the real Mono program on the same input as the IR run. -/
theorem witness_mono_halts (s : SvmState) :
    ∃ srcOut, MonoHalts witnessMonoProgram witnessRodata (witnessInput s) srcOut ∧
      srcOut.retCode = s.unixTimestamp ∧ srcOut.finalMem = (clockWrite clockPointer s).mem ∧
      { srcOut.finalHost with stackSp := 0 } =
        { (clockWrite clockPointer s).toMeta with stackSp := 0 } := by
  have hc := clock_host_call { s with stackSp := clockPointer }
  change solanaSyscallSem.call "sol_get_clock_sysvar" (clockPointer, 0, 0, 0, 0)
    s.mem { s.toMeta with stackSp := clockPointer } = some (0,
      (clockWrite clockPointer { s with stackSp := clockPointer }).mem,
      (clockWrite clockPointer { s with stackSp := clockPointer }).toMeta) at hc
  have hs := (witness_clock { s with stackSp := clockPointer }).2.1
  have ht := (witness_clock { s with stackSp := clockPointer }).2.2.1
  change SvmStep.ok ((clockWrite clockPointer _).readU64 clockPointer) _ = _ at hs
  change SvmStep.ok ((clockWrite clockPointer _).readU64 (clockPointer + 32)) _ = _ at ht
  have hslot := (SvmStep.ok.inj hs).1
  have htime := (SvmStep.ok.inj ht).1
  have hp : framePointer - sourceAlign8 40 = clockPointer := by decide
  have run : MonoHalts witnessMonoProgram witnessRodata (witnessInput s)
      ⟨s.unixTimestamp, (clockWrite clockPointer { s with stackSp := clockPointer }).mem,
        (clockWrite clockPointer { s with stackSp := clockPointer }).toMeta⟩ := by
    refine .step (.letVal (x := okVal (.scalar clockPointer))
      (mc' := ⟨s.mem, { s.toMeta with stackSp := clockPointer }, clockPointer⟩) ?_) ?_
    · change evalMemPrim witnessRodata `LeanSVM.rawStackAlloc
        [.scalar 40, .erased] ⟨s.mem, s.toMeta, framePointer⟩ = _
      rw [source_allocation, hp]
    refine .step (.letVal rfl) ?_
    refine .step (.letVal (x := .scalar 0)
      (mc' := ⟨(clockWrite clockPointer { s with stackSp := clockPointer }).mem,
        (clockWrite clockPointer { s with stackSp := clockPointer }).toMeta, clockPointer⟩) ?_) ?_
    · change (match solanaSyscallSem.call "sol_get_clock_sysvar" (clockPointer, 0, 0, 0, 0)
          s.mem { s.toMeta with stackSp := clockPointer } with
        | some (r, mem, host) => RhsOut.val (.scalar r) ⟨mem, host, clockPointer⟩
        | none => RhsOut.trap) = _
      rw [hc]
    refine .step (.letVal (x := okVal (.scalar s.slot))
      (mc' := ⟨(clockWrite clockPointer { s with stackSp := clockPointer }).mem,
        (clockWrite clockPointer { s with stackSp := clockPointer }).toMeta, clockPointer⟩) ?_) ?_
    · change RhsOut.val (okVal (.scalar (loadBytes _ clockPointer .b8))) _ = _
      rw [← svmState_readU64_eq_loadBytes, hslot]
    refine .step (.letVal rfl) ?_
    refine .step (.letVal rfl) ?_
    refine .step (.letVal (x := okVal (.scalar s.unixTimestamp))
      (mc' := ⟨(clockWrite clockPointer { s with stackSp := clockPointer }).mem,
        (clockWrite clockPointer { s with stackSp := clockPointer }).toMeta, clockPointer⟩) ?_) ?_
    · change RhsOut.val (okVal (.scalar (loadBytes _ (clockPointer + 32) .b8))) _ = _
      rw [← svmState_readU64_eq_loadBytes, htime]
    refine .step (.letVal rfl) ?_
    exact .step (.retTop rfl) (.refl _)
  exact ⟨_, run, rfl, clock_memory_bump _ _ s, clock_host_bump _ _ s (by decide)⟩

/-- The output is the endpoint of the complete IR execution, including its return step. -/
theorem witness_ir_halts (s : SvmState) :
    ∃ irOut, IRHalts witnessProgram (witnessInput s) irOut ∧
      irOut.retCode = s.unixTimestamp ∧ irOut.finalMem = (clockWrite clockPointer s).mem ∧
      irOut.finalHost = (clockWrite clockPointer s).toMeta :=
  ⟨_, witness_ir_execution s, rfl, rfl, rfl⟩

/-- Both outputs are obtained from actual halting executions on precisely the same input. -/
theorem witness_source_ir_correspondence (s : SvmState) :
    ∃ srcOut irOut,
      MonoHalts witnessMonoProgram witnessRodata (witnessInput s) srcOut ∧
      IRHalts witnessProgram (witnessInput s) irOut ∧
      UserObsEq witnessFunc framePointer (witnessInput s) srcOut irOut ∧
      srcOut.retCode = s.unixTimestamp ∧ irOut.retCode = s.unixTimestamp := by
  obtain ⟨srcOut, hs, hrs, hms, hhs⟩ := witness_mono_halts s
  obtain ⟨irOut, hi, hri, hmi, hhi⟩ := witness_ir_halts s
  refine ⟨srcOut, irOut, hs, hi, ?_, hrs, hri⟩
  refine ⟨hrs.trans hri.symm, ?_, ?_⟩
  · change { srcOut.finalHost with stackSp := 0 } = { irOut.finalHost with stackSp := 0 }
    rw [hhi]
    exact hhs
  · intro addr _
    change srcOut.finalMem addr = irOut.finalMem addr
    rw [hms, hmi]

/-- Both halting executions and their terminal observation equivalence. -/
theorem witness_source_ir_observations (s : SvmState) :
    ∃ srcOut irOut,
      MonoHalts witnessMonoProgram witnessRodata (witnessInput s) srcOut ∧
      IRHalts witnessProgram (witnessInput s) irOut ∧
      UserObsEq witnessFunc framePointer (witnessInput s) srcOut irOut ∧
      srcOut.retCode = s.unixTimestamp ∧ irOut.retCode = s.unixTimestamp :=
  witness_source_ir_correspondence s

/-- The existing clock executions cannot satisfy the legacy exact-host observation.
Changing memory privacy cannot repair the differing operational host cursors. -/
theorem witness_clock_exact_host_obstruction (s : SvmState) (hsp : s.stackSp = framePointer)
    (priv : Input → Ptr → Prop) :
    ¬ ObsEqOutside priv (witnessInput s)
      ⟨s.unixTimestamp, (clockWrite clockPointer { s with stackSp := clockPointer }).mem,
        (clockWrite clockPointer { s with stackSp := clockPointer }).toMeta⟩
      ⟨s.unixTimestamp, (clockWrite clockPointer s).mem, (clockWrite clockPointer s).toMeta⟩ := by
  intro ho
  have hh := ho.2.1
  rw [(clock_frame clockPointer _ (by decide)).2,
    (clock_frame clockPointer _ (by decide)).2] at hh
  have hc := congrArg SvmMeta.stackSp hh
  change clockPointer = s.stackSp at hc
  rw [hsp] at hc
  exact (by decide : clockPointer ≠ framePointer) hc

/-- The certificate uses the existing clock example and its actual result representation. -/
def clockAllocNode : LowerNode :=
  ⟨0, witnessMonoBody, ⟨none, 0, 0⟩, [(0, .reg 0)], [], some 0, .mem, [1], .direct none⟩

def clockAllocNext : LowerNode :=
  { clockAllocNode with
    id := 1, irLoc := ⟨none, 0, 1⟩, succs := [],
    srcCode := (match witnessMonoBody with
      | .letBind _ _ body => body
      | _ => .unreach),
    varMap := [(1, .ctorTag 0 [.reg 1, .erased]), (0, .reg 0)] }

def clockAllocCtx : LowerCtx :=
  ⟨witnessMonoProgram, witnessRodata, witnessProgram, ⟨#[clockAllocNode, clockAllocNext], 0, #[]⟩⟩

theorem clock_node_accepted : checkStackAllocNode clockAllocCtx clockAllocNode = true := by
  decide

theorem clock_node_wrong_size_rejected :
    checkStackAllocNode clockAllocCtx
      { clockAllocNode with srcCode := match witnessMonoBody with
        | .letBind dst _ body =>
          .letBind dst (.app `LeanSVM.rawStackAlloc [.lit (.uint64 32), .erased]) body
        | code => code } = false := by
  decide

/-- Mutate the actual IR, rather than a caller's claimed reservation list. -/
def clockAllocMutate (stmts : Array Stmt) : LowerCtx :=
  { clockAllocCtx with target := { witnessProgram with entry := { witnessFunc with
      blocks := #[{ id := 0, stmts := stmts, term := .ret 4 }] } } }

theorem clock_node_wrong_address_rejected :
    checkStackAllocNode (clockAllocMutate #[.stackAddr 1 (-48)]) clockAllocNode = false := by
  decide

theorem clock_node_overlap_rejected :
    checkStackAllocNode (clockAllocMutate #[.stackAddr 1 (-40), .storeStackImm .b8 (-8) 0])
      clockAllocNode = false := by
  decide

theorem clock_node_repeated_rejected :
    checkStackAllocNode (clockAllocMutate #[.stackAddr 1 (-40), .stackAddr 1 (-40)])
      clockAllocNode = false := by
  decide

theorem clock_node_clobber_rejected :
    checkStackAllocNode (clockAllocMutate #[.stackAddr 0 (-40)]) clockAllocNode = false := by
  decide

namespace Cursor
open LeanSVM LeanSVM.Compiler LowerSource LowerSemantics LowerObservation LowerCertificate
open CompileProofs LowerIRBridge

def rebaseMach (sp : UInt64) (mc : MonoMach) : MonoMach :=
  { mc with host := { mc.host with stackSp := sp } }

def rebaseRhs (sp : UInt64) : RhsOut → RhsOut
  | .val v mc => .val v (rebaseMach sp mc)
  | .call b e => .call b e
  | .trap => .trap

theorem mem_rebase (ro : MonoRodata) (fn : Lean.Name) (vs : List MonoVal) (mc : MonoMach)
    (sp : UInt64) (hne : fn ≠ `LeanSVM.rawStackAlloc) :
    evalMemPrim ro fn vs (rebaseMach sp mc) = rebaseRhs sp (evalMemPrim ro fn vs mc) := by
  unfold evalMemPrim
  split
  · split
    all_goals rfl
  · split
    · split
      all_goals rfl
    · split
      · split
        · split
          all_goals rfl
        · rfl
      · simp only [beq_false_of_ne hne, Bool.false_eq_true, ite_false, rebaseRhs]

theorem prim_rebase (ro : MonoRodata) (fn : Lean.Name) (vs : List MonoVal) (mc : MonoMach)
    (sp : UInt64) (hne : fn ≠ `LeanSVM.rawStackAlloc) :
    evalPrim ro fn vs (rebaseMach sp mc) = rebaseRhs sp (evalPrim ro fn vs mc) := by
  unfold evalPrim
  split
  all_goals first
    | (split
       all_goals first
         | rfl
         | exact mem_rebase ro fn _ mc sp hne
         | (split
            all_goals first
              | rfl
              | exact mem_rebase ro fn _ mc sp hne))
    | exact mem_rebase ro fn _ mc sp hne

def rebaseCall (sp : UInt64) (r : Option (UInt64 × (UInt64 → UInt8) × SvmMeta)) :=
  r.map fun (v, mem, host) => (v, mem, { host with stackSp := sp })

def SafeSyscall (sym : String) : Prop :=
  sym = "sol_log_64_" ∨ sym = "sol_get_clock_sysvar"

theorem clock_meta (p : UInt64) (s : SvmState) : (clockWrite p s).toMeta = s.toMeta := rfl

theorem clock_call (args : UInt64 × UInt64 × UInt64 × UInt64 × UInt64)
    (mem : UInt64 → UInt8) (host : SvmMeta) :
    solanaSyscallSem.call "sol_get_clock_sysvar" args mem host =
      if args.1 == 0 then some (1, mem, host)
      else if args.1.toNat ≥ ACC_MEM_LO.toNat || args.1.toNat % 8 != 0 then none
      else some (0, (clockWrite args.1 (SvmState.ofMemMeta mem host)).mem, host) := by
  unfold solanaSyscallSem sysGetClock
  by_cases hz : (args.1 == 0) = true
  · simp only [hz, ite_true]
    rfl
  · simp only [hz, Bool.false_eq_true, ite_false]
    by_cases hg : (decide (args.1.toNat ≥ ACC_MEM_LO.toNat) || args.1.toNat % 8 != 0) = true
    · simp only [hg, ite_true]
    · simp only [hg, Bool.false_eq_true, ite_false]
      change some (0, (clockWrite args.1 (SvmState.ofMemMeta mem host)).mem,
        (clockWrite args.1 (SvmState.ofMemMeta mem host)).toMeta) = _
      rw [clock_meta, SvmState.toMeta_ofMemMeta]

theorem syscall_rebase (sym : String) (args : UInt64 × UInt64 × UInt64 × UInt64 × UInt64)
    (mem : UInt64 → UInt8) (host : SvmMeta) (sp : UInt64) (hs : SafeSyscall sym) :
    solanaSyscallSem.call sym args mem { host with stackSp := sp } =
      rebaseCall sp (solanaSyscallSem.call sym args mem host) := by
  rcases hs with rfl | rfl
  · rw [LowerSyscallFraming.log64_exact, LowerSyscallFraming.log64_exact]
    rfl
  · rw [clock_call, clock_call]
    split
    · rfl
    · split
      · rfl
      · change some (0, (clockWrite args.1
          { SvmState.ofMemMeta mem host with stackSp := sp }).mem, _) = _
        rw [clock_memory_bump]
        rfl

def SafeRhs : MonoRhs → Prop
  | .app fn _ => fn ≠ `LeanSVM.rawStackAlloc
  | .externCall sym _ => SafeSyscall sym
  | _ => True

instance (rhs : MonoRhs) : Decidable (SafeRhs rhs) := by
  cases rhs
  all_goals simp only [SafeRhs, SafeSyscall]
  all_goals infer_instance

def SafeCode : MonoCode → Prop
  | .letBind _ rhs _ => SafeRhs rhs
  | _ => True

instance (code : MonoCode) : Decidable (SafeCode code) := by
  cases code
  all_goals simp only [SafeCode]
  all_goals infer_instance

theorem rhs_rebase (m : MonoProgram) (ro : MonoRodata) (env : MonoEnv) (mc : MonoMach)
    (sp : UInt64) (rhs : MonoRhs) (hs : SafeRhs rhs) :
    evalRhs m ro env (rebaseMach sp mc) rhs = rebaseRhs sp (evalRhs m ro env mc rhs) := by
  cases rhs with
  | atom a =>
    simp only [evalRhs]
    split
    all_goals rfl
  | ctor tag args =>
    simp only [evalRhs]
    split
    all_goals rfl
  | proj idx src =>
    simp only [evalRhs]
    split
    · split
      all_goals rfl
    · rfl
  | app fn args =>
    simp only [evalRhs]
    split
    · rfl
    · split
      · split
        all_goals rfl
      · exact prim_rebase ro fn _ mc sp hs
  | externCall sym args =>
    simp only [evalRhs]
    split
    · rfl
    · split
      · rfl
      · rw [show (rebaseMach sp mc).mem = mc.mem from rfl,
          show (rebaseMach sp mc).host = { mc.host with stackSp := sp } from rfl,
          syscall_rebase sym _ mc.mem mc.host sp hs]
        cases hc : solanaSyscallSem.call sym _ mc.mem mc.host with
        | none => rfl
        | some result =>
          rcases result with ⟨rv, mem, host⟩
          rfl

def rebaseOutput (sp : UInt64) (o : Output) : Output :=
  { o with finalHost := { o.finalHost with stackSp := sp } }

def rebaseState (sp : UInt64) : MonoState → MonoState
  | .running code env k mc => .running code env k (rebaseMach sp mc)
  | .halted o => .halted (rebaseOutput sp o)
  | .trapped => .trapped

theorem step_rebase {m : MonoProgram} {ro : MonoRodata} {code : MonoCode}
    {env : MonoEnv} {k : MonoKont} {mc : MonoMach} {t : MonoState}
    (sp : UInt64) (hs : SafeCode code)
    (h : MonoStep m ro (.running code env k mc) t) :
    MonoStep m ro (.running code env k (rebaseMach sp mc)) (rebaseState sp t) := by
  cases h with
  | letVal he =>
    apply MonoStep.letVal
    rw [rhs_rebase _ _ _ _ _ _ hs, he]
    rfl
  | letCall he =>
    apply MonoStep.letCall
    rw [rhs_rebase _ _ _ _ _ _ hs, he]
    rfl
  | letTrap he =>
    apply MonoStep.letTrap
    rw [rhs_rebase _ _ _ _ _ _ hs, he]
    rfl
  | jpDef => exact .jpDef
  | jmp he => exact .jmp he
  | jmpTrap he => exact .jmpTrap he
  | casesTake he => exact .casesTake he
  | casesTrap he => exact .casesTrap he
  | retTop he => exact .retTop he
  | retTopBad he => exact .retTopBad he
  | retFrame he => exact .retFrame he
  | retFrameBad he => exact .retFrameBad he
  | unreach => exact .unreach

end Cursor

#print axioms checkStackAllocNode_sound
#print axioms stackAlloc_preserves_live_values
#print axioms stackAlloc_preserves_frame_separation
#print axioms stackAlloc_simulationABI

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerStackAlloc."

end LeanSVM.Compiler.LowerStackAlloc

#print axioms LeanSVM.Compiler.LowerStackAlloc.allocSize?_sound
#print axioms LeanSVM.Compiler.LowerStackAlloc.allocErased_sound
#print axioms LeanSVM.Compiler.LowerStackAlloc.allocArgs_evalAtoms
