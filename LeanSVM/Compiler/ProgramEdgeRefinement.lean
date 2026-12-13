import LeanSVM.Compiler.ProgramMachine
import LeanSVM.Compiler.ProgramRefinement
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler.ProgramEdgeRefinement

open LeanSVM.SBPF LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramMachine

/-- The data component observed by the existing spill-aware refinement relation. -/
def dataState (s : MachineState) : MachState := ⟨s.regs, s.mem, s.rodataBase⟩

/-- Only nontrapping data instructions emitted by parallel moves and operand loads. -/
def moveInsn : Insn → Bool
  | .alu64Reg .mov _ _ | .alu64Imm .mov _ _ | .alu32Imm .mov _ _ => true
  | .lddw _ _ | .ldx _ _ _ _ | .stx _ _ _ _ | .stImm _ _ _ _ => true
  | _ => false

/-- Execute a straight path with the real checked machine instruction dispatcher. -/
def runMoves (code : List Insn) (s : MachineState) : MachineState :=
  code.foldl (stepAt #[]) s

private theorem move_step (i : Insn) (h : moveInsn i = true) (s : MachineState) :
    stepAt #[] s i =
      { s with
        regs := (execInsn i (dataState s)).regs
        mem := (execInsn i (dataState s)).mem
        pc := s.pc + 1
        status := .running } := by
  cases i
  all_goals simp only [moveInsn] at h
  all_goals try contradiction
  all_goals try split at h
  all_goals try contradiction
  all_goals simp_all only [Insn.alu64Reg.injEq, Insn.alu64Imm.injEq, Insn.alu32Imm.injEq]
  all_goals subst_vars
  all_goals simp only [stepAt]
  all_goals exact applyStraight_ok_eq_execInsn s _ _ (by rfl)

private theorem execInsn_rodata (i : Insn) (m : MachState) :
    (execInsn i m).rodataBase = m.rodataBase := by
  cases i
  all_goals rfl

/-- Checked execution of a move path agrees with the total parallel-move semantics. -/
theorem runMoves_data (code : List Insn) (s : MachineState)
    (h : code.all moveInsn = true) :
    dataState (runMoves code s) = execStraight code (dataState s) := by
  induction code generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [runMoves, List.foldl_cons]
    rw [move_step i h.1]
    rw [show execStraight (i :: rest) (dataState s) =
      execStraight rest (execInsn i (dataState s)) from rfl]
    change dataState (runMoves rest _) = _
    rw [ih _ h.2]
    congr 1
    change MachState.mk _ _ s.rodataBase = _
    have hr := execInsn_rodata i (dataState s)
    change (execInsn i (dataState s)).rodataBase = s.rodataBase at hr
    rw [← hr]

/-- Same label convention as the function emitter. -/
def blockLabel (f : Func) (bid : BlockId) : String :=
  if bid == 0 then if f.isEntry then "entrypoint" else f.labelPrefix
  else s!"{f.labelPrefix}bb{bid}"

def edgeCode (fc : FuncCert) (params args : Array VReg) : List Insn :=
  (emitParallelLocMoves (edgeMoveArray fc.alloc params.toList args.toList) .r0 .r5 #[]).toList

private instance : DecidableEq Loc := instDecidableEqOfLawfulBEq

abbrev Refines (fc : FuncCert) (outer : UInt64 → Prop) (live : List VReg) :=
  IRRefinesMachSpill fc.alloc (alignedBaseStack fc.func.stackAllocBytes)
    fc.alloc.totalStackBytes outer live

/-- The validator includes operands used only by the terminator. -/
def liveAtTerm (fc : FuncCert) (b : Block) : List VReg :=
  lookupLive fc.outCert b.id ++ b.term.usedRegs.toList

/-- Finite structural obligations for a single successor, including live-through interference. -/
def TargetChecks (fc : FuncCert) (b tb : Block) (args : Array VReg) : Prop :=
  let alloc := fc.alloc
  let base := alignedBaseStack fc.func.stackAllocBytes
  let total := alloc.totalStackBytes
  let bOut := liveAtTerm fc b
  let tIn := lookupLive fc.inCert tb.id ++ tb.params.toList
  tb.params.size = args.size ∧
  listNoDup tb.params.toList = true ∧
  (∀ p ∈ tb.params.toList, vregLocValid base total alloc p = true ∧
    (match getLoc alloc p with | .imm _ => false | _ => true) = true) ∧
  pairwiseDisjointLocs alloc tb.params.toList = true ∧
  (∀ p ∈ tb.params.toList, ∀ v ∈ tIn, v ∉ tb.params.toList →
    locsConflict (getLoc alloc p) (getLoc alloc v) = false) ∧
  (∀ v ∈ tIn, v ∉ tb.params.toList → v ∈ bOut) ∧
  (∀ a ∈ args.toList, a ∈ bOut ∧ vregLocValid base total alloc a = true) ∧
  ((tb.params.toList.zip args.toList).any (fun (p, a) =>
    moveUsesMemTmpR5 (getLoc alloc p) (getLoc alloc a)) = true →
    (∀ v ∈ bOut, getLoc alloc v ≠ .reg .r5) ∧
    (∀ p ∈ tb.params.toList, getLoc alloc p ≠ .reg .r5)) ∧
  (∀ v ∈ tIn, vregLocValid base total alloc v = true) ∧
  (edgeCode fc tb.params args).all moveInsn = true

/-- Evaluate finite target obligations as list traversals before deciding their scalar predicates. -/
def targetChecksBool (fc : FuncCert) (b tb : Block) (args : Array VReg) : Bool :=
  let alloc := fc.alloc
  let base := alignedBaseStack fc.func.stackAllocBytes
  let total := alloc.totalStackBytes
  let bOut := liveAtTerm fc b
  let tIn := lookupLive fc.inCert tb.id ++ tb.params.toList
  decide (tb.params.size = args.size) &&
  listNoDup tb.params.toList &&
  tb.params.toList.all (fun p => decide (vregLocValid base total alloc p = true ∧
    (match getLoc alloc p with | .imm _ => false | _ => true) = true)) &&
  pairwiseDisjointLocs alloc tb.params.toList &&
  tb.params.toList.all (fun p => tIn.all (fun v => decide (v ∉ tb.params.toList →
    locsConflict (getLoc alloc p) (getLoc alloc v) = false))) &&
  tIn.all (fun v => decide (v ∉ tb.params.toList → v ∈ bOut)) &&
  args.toList.all (fun a => decide (a ∈ bOut ∧ vregLocValid base total alloc a = true)) &&
  (if (tb.params.toList.zip args.toList).any (fun (p, a) =>
      moveUsesMemTmpR5 (getLoc alloc p) (getLoc alloc a)) then
    bOut.all (fun v => decide (getLoc alloc v ≠ .reg .r5)) &&
      tb.params.toList.all (fun p => decide (getLoc alloc p ≠ .reg .r5))
    else true) &&
  tIn.all (fun v => vregLocValid base total alloc v) &&
  (edgeCode fc tb.params args).all moveInsn

/-- The finite Boolean evaluator retains every target, interference, and scratch obligation. -/
theorem targetChecksBool_iff (fc : FuncCert) (b tb : Block) (args : Array VReg) :
    targetChecksBool fc b tb args = true ↔ TargetChecks fc b tb args := by
  simp only [targetChecksBool, TargetChecks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  split
  · rename_i h
    simp only [h, true_implies, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc]
  · rename_i h
    simp only [h, Bool.false_eq_true, false_implies, and_true, and_assoc, true_and]

instance (fc : FuncCert) (b tb : Block) (args : Array VReg) :
    Decidable (TargetChecks fc b tb args) :=
  decidable_of_iff (targetChecksBool fc b tb args = true) (targetChecksBool_iff fc b tb args)

/-- Resolve targets in the IR and in the actual generated symbolic program. -/
def checkTarget (fc : FuncCert) (b : Block) (edge : BlockId × Array VReg) : Bool :=
  match findBlock? fc.func.blocks.toList edge.1 with
  | none => false
  | some tb => decide (TargetChecks fc b tb edge.2) &&
    (findLabelIdx (generateFuncCodeWithAlloc fc.func fc.alloc) (blockLabel fc.func edge.1)).isSome

/-- Exact operand-load prefix used by terminator emission. -/
def operandCode (alloc : AllocResult) : Term → List Insn
  | .br c _ _ _ _ | .brCmpImm _ c _ _ _ _ _ => (loadVReg alloc c .r0 #[]).2.toList
  | .brCmp _ l r _ _ _ _ =>
    (loadVReg alloc r .r5 (loadVReg alloc l .r0 #[]).2).2.toList
  | .ret v =>
    let (vr, code) := loadVReg alloc v .r0 #[]
    (if vr == Reg.r0 then code else code.push (.alu64Reg .mov .r0 vr)).toList
  | _ => []

/-- Observe a real conditional machine step in a two-way local label layout. -/
def branchTaken (s : MachineState) (i : Insn) : Bool :=
  (stepAt #[.label "$edge"] { s with pc := 1 } i).pc == 0

private theorem taken_reg (s : MachineState) (op : JmpCond) (l r : Reg) :
    branchTaken s (.jccReg op l r "$edge") = evalJmpCond op (s.regs l) (s.regs r) := by
  simp only [branchTaken, stepAt]
  split
  all_goals simp_all [jumpTo, findLabelIdx, findLabelList]

private theorem taken_imm (s : MachineState) (op : JmpCond) (l : Reg) (imm : Int32) :
    branchTaken s (.jccImm op l imm "$edge") = evalJmpCond op (s.regs l) (signExt32 imm) := by
  simp only [branchTaken, stepAt]
  split
  all_goals simp_all [jumpTo, findLabelIdx, findLabelList]

/-- A data-level comparison oracle used to justify checks of fetched conditionals. -/
def observeTerm (alloc : AllocResult) (t : Term) (s : MachineState) : IRTermResult :=
  let s1 := runMoves (operandCode alloc t) s
  match t with
  | .jmp tgt args => .jump tgt args
  | .br c tb ta eb ea =>
    if branchTaken s1 (.jccImm .ne (loadVReg alloc c .r0 #[]).1 0 "$edge")
    then .jump tb ta else .jump eb ea
  | .brCmp op l r tb ta eb ea =>
    let (lr, code) := loadVReg alloc l .r0 #[]
    let rr := (loadVReg alloc r .r5 code).1
    if branchTaken s1 (.jccReg op.toJmpCond lr rr "$edge") then .jump tb ta else .jump eb ea
  | .brCmpImm op l imm tb ta eb ea =>
    if branchTaken s1 (.jccImm op.toJmpCond (loadVReg alloc l .r0 #[]).1 imm "$edge")
    then .jump tb ta else .jump eb ea
  | .ret _ => .ret ((stepAt #[] s1 .exit).regs .r0)
  | .unreach => .trap

/-- Checks operands, successor arities, destinations, scratch safety, and symbolic labels. -/
def checkDataRefinement (fc : FuncCert) (b : Block) : Bool :=
  let live := liveAtTerm fc b
  live.all (vregLocValid (alignedBaseStack fc.func.stackAllocBytes) fc.alloc.totalStackBytes fc.alloc) &&
  b.term.usedRegs.toList.all (fun v => live.contains v) &&
  b.term.edges.all (checkTarget fc b) &&
  (operandCode fc.alloc b.term).all moveInsn &&
  (match b.term with
   | .brCmp _ _ r _ _ _ _ =>
     if isNonRegLoc fc.alloc r then live.all (fun v => getLoc fc.alloc v != .reg .r5) else true
   | _ => true)

private theorem selected_mem (t : Term) (irst : IRState) (tgt : BlockId) (args : Array VReg)
    (h : evalIRTerm t irst = .jump tgt args) : (tgt, args) ∈ t.edges := by
  cases t
  all_goals simp only [evalIRTerm] at h
  all_goals try split at h
  all_goals simp_all [Term.edges]

/-- The finite checker supplies all premises of the cycle-safe parallel-move theorem. -/
private theorem checked_moves (fc : FuncCert) (b : Block)
    (h : checkDataRefinement fc b = true) (irst : IRState) (m : MachState)
    (outer : UInt64 → Prop) (hRef : Refines fc outer (liveAtTerm fc b) irst m)
    (tgt : BlockId) (args : Array VReg) (hTerm : evalIRTerm b.term irst = .jump tgt args) :
    ∃ tb pc, findBlock? fc.func.blocks.toList tgt = some tb ∧
      findLabelIdx (generateFuncCodeWithAlloc fc.func fc.alloc) (blockLabel fc.func tgt) = some pc ∧
      Refines fc outer (lookupLive fc.inCert tb.id ++ tb.params.toList)
        (bindBlockParams tb.params args irst) (execStraight (edgeCode fc tb.params args) m) := by
  simp only [checkDataRefinement, Bool.and_eq_true] at h
  have hEdges := h.1.1.2
  have hT := List.all_eq_true.mp hEdges (tgt, args) (selected_mem b.term irst tgt args hTerm)
  unfold checkTarget at hT
  cases ht : findBlock? fc.func.blocks.toList tgt with
  | none => simp [ht] at hT
  | some tb =>
    rw [ht] at hT
    have hC := of_decide_eq_true (Bool.and_eq_true_iff.mp hT).1
    obtain ⟨pc, hpc⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp hT).2
    rcases hC with ⟨hLen, hND, hPV, hPD, hPassD, hPass, hArgs, hTmp, hIn, _⟩
    refine ⟨tb, pc, rfl, hpc, ?_⟩
    exact emitParallelLocMoves_refines_bindBlockParams fc.alloc
      (alignedBaseStack fc.func.stackAllocBytes) fc.alloc.totalStackBytes outer
      (liveAtTerm fc b) (lookupLive fc.inCert tb.id ++ tb.params.toList) tb.params args irst
      m hRef hLen hND (by
        intro p hp
        refine ⟨(hPV p hp).1, ?_⟩
        intro v hv
        have hh := (hPV p hp).2
        rw [hv] at hh
        contradiction) hPD hPassD hPass hArgs hTmp hIn

private theorem exit_r0 (s : MachineState) : (stepAt #[] s .exit).regs .r0 = s.regs .r0 := by
  cases hf : s.frames with
  | nil => simp [stepAt, hf]
  | cons fr rest =>
    simp [stepAt, hf, popFrame, Reg.r0, Reg.r6, Reg.r7, Reg.r8, Reg.r9, Reg.r10]

private theorem ret_value (alloc : AllocResult) (v : VReg) (m : MachState) :
    (execStraight (operandCode alloc (.ret v)) m).regs .r0 = readLoc m (getLoc alloc v) := by
  have h := loadVReg_sound alloc v .r0 m
  rcases he : loadVReg alloc v .r0 #[] with ⟨vr, code⟩
  simp only [he] at h
  simp only [operandCode, he]
  by_cases hr : vr = Reg.r0
  · subst vr
    simpa using h.1
  · simp only [beq_false_of_ne hr, Bool.false_eq_true, ↓reduceIte, Array.toList_push,
      execStraight_append, execStraight_cons, execStraight_nil, execInsn, evalAlu64, setReg_same]
    exact h.1

private theorem ret_mem (alloc : AllocResult) (v : VReg) (m : MachState) :
    (execStraight (operandCode alloc (.ret v)) m).mem = m.mem := by
  have h := loadVReg_sound alloc v .r0 m
  rcases he : loadVReg alloc v .r0 #[] with ⟨vr, code⟩
  simp only [he] at h
  simp only [operandCode, he]
  by_cases hr : vr = Reg.r0
  · subst vr
    simpa using h.2.2.1
  · simp only [beq_false_of_ne hr, Bool.false_eq_true, ↓reduceIte, Array.toList_push,
      execStraight_append, execStraight_cons, execStraight_nil, execInsn, setReg_mem]
    exact h.2.2.1

private theorem checked_control (fc : FuncCert) (b : Block)
    (h : checkDataRefinement fc b = true) (irst : IRState) (s : MachineState)
    (outer : UInt64 → Prop)
    (hRef : Refines fc outer (liveAtTerm fc b) irst (dataState s)) :
    observeTerm fc.alloc b.term s = evalIRTerm b.term irst := by
  simp only [checkDataRefinement, Bool.and_eq_true, List.all_eq_true,
    List.contains_eq_mem, decide_eq_true_eq] at h
  have hVal (v : VReg) (hv : v ∈ b.term.usedRegs.toList) :
      readLoc (dataState s) (getLoc fc.alloc v) = irst.vregs v :=
    (hRef.live_eq v (h.1.1.1.2 v hv)).symm
  have hd := runMoves_data (operandCode fc.alloc b.term) s (List.all_eq_true.mpr h.1.2)
  cases ht : b.term with
  | jmp tgt args => rfl
  | unreach => rfl
  | ret v =>
    have hv := hVal v (by simp [ht, Term.usedRegs])
    simp only [observeTerm, exit_r0, evalIRTerm]
    change IRTermResult.ret ((dataState (runMoves _ s)).regs .r0) = _
    rw [ht] at hd
    rw [hd, ret_value, hv]
  | br c tb ta eb ea =>
    have hv := hVal c (by simp [ht, Term.usedRegs])
    have hl := (loadVReg_sound fc.alloc c .r0 (dataState s)).1
    change (execStraight (loadVReg fc.alloc c .r0 #[]).2.toList (dataState s)).regs
      (loadVReg fc.alloc c .r0 #[]).1 = _ at hl
    simp only [ht, operandCode] at hd
    rw [← hd] at hl
    simp only [observeTerm, taken_imm, evalIRTerm, evalJmpCond]
    change (if (dataState (runMoves _ s)).regs _ != 0 then _ else _) = _
    simp only [operandCode]
    simp only [hl, hv]
  | brCmpImm op l imm tb ta eb ea =>
    have hv := hVal l (by simp [ht, Term.usedRegs])
    have hl := (loadVReg_sound fc.alloc l .r0 (dataState s)).1
    change (execStraight (loadVReg fc.alloc l .r0 #[]).2.toList (dataState s)).regs
      (loadVReg fc.alloc l .r0 #[]).1 = _ at hl
    simp only [ht, operandCode] at hd
    rw [← hd] at hl
    simp only [observeTerm, taken_imm, CmpOp.toJmpCond_sound, evalIRTerm]
    change (if op.evalU64 ((dataState (runMoves _ s)).regs _) _ then _ else _) = _
    simp only [operandCode]
    simp only [hl, hv]
  | brCmp op l r tb ta eb ea =>
    have hl := hVal l (by simp [ht, Term.usedRegs])
    have hr := hVal r (by simp [ht, Term.usedRegs])
    have h0 : getLoc fc.alloc r ≠ .reg .r0 :=
      (vregLocValid_sound _ _ _ _ (h.1.1.1.1 r
        (h.1.1.1.2 r (by simp [ht, Term.usedRegs])))).2.1
    have hc : evalJmpCond op.toJmpCond
        ((execStraight (operandCode fc.alloc (.brCmp op l r tb ta eb ea)) (dataState s)).regs
          (loadVReg fc.alloc l .r0 #[]).1)
        ((execStraight (operandCode fc.alloc (.brCmp op l r tb ta eb ea)) (dataState s)).regs
          (loadVReg fc.alloc r .r5 (loadVReg fc.alloc l .r0 #[]).2).1) =
        op.evalU64 (readLoc (dataState s) (getLoc fc.alloc l))
          (readLoc (dataState s) (getLoc fc.alloc r)) := by
      by_cases hn : isNonRegLoc fc.alloc r = true
      · have h5 : getLoc fc.alloc l ≠ .reg .r5 := by
          have hh := h.2
          simp only [ht, hn, ↓reduceIte] at hh
          exact bne_iff_ne.mp (List.all_eq_true.mp hh l
            (h.1.1.1.2 l (by simp [ht, Term.usedRegs])))
        exact (codegen_ret_and_branch_sound fc.alloc l l r op 0 (dataState s) h5 h0).2.1.1
      · cases hrLoc : getLoc fc.alloc r with
        | stack _ | imm _ => simp [isNonRegLoc, hrLoc] at hn
        | reg rr =>
          have hrr : rr ≠ .r0 := fun he => h0 (hrLoc.trans (congrArg Loc.reg he))
          have hLoad := loadVReg_sound fc.alloc l .r0 (dataState s)
          have hR : loadVReg fc.alloc r .r5 (loadVReg fc.alloc l .r0 #[]).2 =
              (rr, (loadVReg fc.alloc l .r0 #[]).2) := by simp [loadVReg, hrLoc]
          simp only [operandCode, hR]
          rw [show (execStraight (loadVReg fc.alloc l .r0 #[]).2.toList (dataState s)).regs
            (loadVReg fc.alloc l .r0 #[]).1 = _ from hLoad.1]
          rw [show (execStraight (loadVReg fc.alloc l .r0 #[]).2.toList (dataState s)).regs rr =
            (dataState s).regs rr from hLoad.2.1 rr hrr]
          simp only [readLoc, CmpOp.toJmpCond_sound]
    rw [ht] at hd
    rw [← hd, hl, hr] at hc
    simp only [observeTerm, taken_reg, evalIRTerm]
    change (if evalJmpCond op.toJmpCond ((dataState (runMoves _ s)).regs _)
      ((dataState (runMoves _ s)).regs _) then _ else _) = _
    rw [hc]

private theorem load_keeps (alloc : AllocResult) (base total : Nat) (outer : UInt64 → Prop)
    (live : List VReg) (irst : IRState) (m : MachState) (v : VReg) (scratch : Reg)
    (hRef : IRRefinesMachSpill alloc base total outer live irst m)
    (h10 : Reg.r10 ≠ scratch) (hFree : ∀ u ∈ live, getLoc alloc u ≠ .reg scratch) :
    IRRefinesMachSpill alloc base total outer live irst
      (execStraight (loadVReg alloc v scratch #[]).2.toList m) := by
  have h := loadVReg_sound alloc v scratch m
  have hMem : (execStraight (loadVReg alloc v scratch #[]).2.toList m).mem = m.mem := h.2.2.1
  have hSp : (execStraight (loadVReg alloc v scratch #[]).2.toList m).regs .r10 = m.regs .r10 :=
    h.2.1 .r10 h10
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [hMem] using hRef.mem_agree
  · exact hRef.sp_eq.trans (h.2.1 .r10 h10).symm
  · exact hRef.rodata_eq.trans h.2.2.2.symm
  · intro u hu
    rw [hRef.live_eq u hu]
    cases hl : getLoc alloc u with
    | imm val => rfl
    | reg r =>
      exact (h.2.1 r (fun he => hFree u hu (hl.trans (congrArg Loc.reg he)))).symm
    | stack off => simp only [readLoc, hMem, hSp]

private theorem checked_prefix (fc : FuncCert) (b : Block)
    (h : checkDataRefinement fc b = true) (irst : IRState) (s : MachineState)
    (outer : UInt64 → Prop) (tgt : BlockId) (args : Array VReg)
    (hTerm : evalIRTerm b.term irst = .jump tgt args)
    (hRef : Refines fc outer (liveAtTerm fc b) irst (dataState s)) :
    Refines fc outer (liveAtTerm fc b) irst
      (dataState (runMoves (operandCode fc.alloc b.term) s)) := by
  simp only [checkDataRefinement, Bool.and_eq_true, List.all_eq_true] at h
  rw [runMoves_data _ _ (List.all_eq_true.mpr h.1.2)]
  have h0 (v : VReg) (hv : v ∈ liveAtTerm fc b) : getLoc fc.alloc v ≠ .reg .r0 :=
    (vregLocValid_sound _ _ _ _ (h.1.1.1.1 v hv)).2.1
  have hLoad (v : VReg) := load_keeps _ _ _ _ _ _ _ v .r0 hRef (by decide) h0
  cases ht : b.term with
  | jmp _ _ => exact hRef
  | ret v => simp [ht, evalIRTerm] at hTerm
  | unreach => simp [ht, evalIRTerm] at hTerm
  | br c _ _ _ _ => exact hLoad c
  | brCmpImm _ l _ _ _ _ _ => exact hLoad l
  | brCmp _ l r _ _ _ _ =>
    change IRRefinesMachSpill _ _ _ _ _ _ (execStraight
      (loadVReg fc.alloc r .r5 (loadVReg fc.alloc l .r0 #[]).2).2.toList _)
    have ha : (loadVReg fc.alloc r .r5 (loadVReg fc.alloc l .r0 #[]).2).2.toList =
        (loadVReg fc.alloc l .r0 #[]).2.toList ++ (loadVReg fc.alloc r .r5 #[]).2.toList :=
      (loadVReg_append fc.alloc r .r5 (loadVReg fc.alloc l .r0 #[]).2).2
    rw [ha, execStraight_append]
    by_cases hn : isNonRegLoc fc.alloc r = true
    · have h5 : ∀ v ∈ liveAtTerm fc b, getLoc fc.alloc v ≠ .reg .r5 := by
        intro v hv
        have hh := h.2
        simp only [ht, hn, ↓reduceIte] at hh
        exact bne_iff_ne.mp (List.all_eq_true.mp hh v hv)
      exact load_keeps _ _ _ _ _ _ _ r .r5 (hLoad l) (by decide) h5
    · cases hrLoc : getLoc fc.alloc r with
      | stack _ | imm _ => simp [isNonRegLoc, hrLoc] at hn
      | reg rr => simpa only [loadVReg, hrLoc, execStraight_nil] using hLoad l

deriving instance DecidableEq for Insn

/-- A bounded path check reads the generated array, including labels and jumps.
    It consumes exactly the requested data instructions and stops before the target label. -/
def checkPath (code : Array Insn) : Nat → Nat → List Insn → Nat → Bool
  | 0, _, _, _ => false
  | fuel + 1, pc, moves, target =>
    if pc == target && moves.isEmpty then true
    else
      match code[pc]? with
      | some (.label _) => checkPath code fuel (pc + 1) moves target
      | some (.ja label) =>
        match findLabelIdx code label with
        | some dst => checkPath code fuel dst moves target
        | none => false
      | some i =>
        match moves with
        | j :: rest => decide (i = j) && moveInsn i && checkPath code fuel (pc + 1) rest target
        | [] => false
      | none => false

private theorem machineRun_cons (code : Array Insn) (n : Nat) (s z : MachineState)
    (h : machineStep? code ByteArray.empty s = some z) :
    machineRun code ByteArray.empty (n + 1) s = machineRun code ByteArray.empty n z := by
  induction n with
  | zero => simp only [machineRun, h]
  | succ n ih =>
    change (match machineStep? code ByteArray.empty (machineRun code ByteArray.empty (n + 1) s) with
      | some z => z | none => _) = _
    rw [ih]
    rfl

private theorem fetched_step (code : Array Insn) (s : MachineState) (i : Insn)
    (hs : s.status = .running) (hi : code[s.pc]? = some i) :
    machineStep? code ByteArray.empty s = some (stepAt code s i) := by
  obtain ⟨hb, he⟩ := Array.getElem?_eq_some_iff.mp hi
  simp only [machineStep?, hs, hb, ↓reduceDIte, he]

private theorem move_step_code (code : Array Insn) (i : Insn) (h : moveInsn i = true)
    (s : MachineState) : stepAt code s i = stepAt #[] s i := by
  cases i
  all_goals simp only [moveInsn] at h
  all_goals try contradiction
  all_goals rfl

private theorem move_data (code : Array Insn) (i : Insn) (h : moveInsn i = true)
    (s : MachineState) : dataState (stepAt code s i) = execInsn i (dataState s) := by
  rw [move_step_code code i h, move_step i h]
  change MachState.mk _ _ s.rodataBase = _
  have hr := execInsn_rodata i (dataState s)
  change (execInsn i (dataState s)).rodataBase = s.rodataBase at hr
  rw [← hr]

/-- Successful paths execute the fetched instructions and preserve the machine control frame. -/
theorem checkPath_sound (code : Array Insn) (fuel pc : Nat) (moves : List Insn) (target : Nat)
    (h : checkPath code fuel pc moves target = true) (s : MachineState)
    (hp : s.pc = pc) (hs : s.status = .running) :
    ∃ n z, machineRun code ByteArray.empty n s = z ∧ z.pc = target ∧ z.status = .running ∧
      dataState z = execStraight moves (dataState s) ∧ z.frames = s.frames ∧ z.host = s.host := by
  induction fuel generalizing pc moves s with
  | zero => simp [checkPath] at h
  | succ fuel ih =>
    simp only [checkPath] at h
    split at h
    · rename_i hd
      have hd' := Bool.and_eq_true_iff.mp hd
      have ht := beq_iff_eq.mp hd'.1
      have hm := List.isEmpty_iff.mp hd'.2
      subst moves
      exact ⟨0, s, rfl, hp.trans ht, hs, rfl, rfl, rfl⟩
    · cases hi : code[pc]? with
      | none => simp [hi] at h
      | some i =>
        have hf := fetched_step code s i hs (by simpa [hp] using hi)
        cases i with
        | label name =>
          simp only [hi] at h
          have he : stepAt code s (.label name) = { s with pc := pc + 1 } := by
            simp [stepAt, applyStraight, execInsnChecked, execInsn, hp, hs]
          obtain ⟨n, z, hn, ht, hz, hd, hfr, hh⟩ := ih _ _ h (stepAt code s _) (by rw [he]) (by simpa [he] using hs)
          refine ⟨n + 1, z, (machineRun_cons code n s _ hf).trans hn, ht, hz, ?_, ?_, ?_⟩
          · simpa [he, dataState] using hd
          · simpa [he] using hfr
          · simpa [he] using hh
        | ja name =>
          simp only [hi] at h
          cases hj : findLabelIdx code name with
          | none => simp [hj] at h
          | some dst =>
            rw [hj] at h
            have he : stepAt code s (.ja name) = { s with pc := dst } := by
              simp [stepAt, jumpTo, hj]
            obtain ⟨n, z, hn, ht, hz, hd, hfr, hh⟩ :=
              ih _ _ h (stepAt code s _) (by rw [he]) (by simpa [he] using hs)
            refine ⟨n + 1, z, (machineRun_cons code n s _ hf).trans hn, ht, hz, ?_, ?_, ?_⟩
            · simpa [he, dataState] using hd
            · simpa [he] using hfr
            · simpa [he] using hh
        | _ =>
          all_goals
            cases moves with
            | nil => simp [hi] at h
            | cons j rest =>
              simp only [hi, Bool.and_eq_true, decide_eq_true_eq] at h
              obtain ⟨⟨rfl, hm⟩, hr⟩ := h
              have he := (move_step_code code _ hm s).trans (move_step _ hm s)
              obtain ⟨n, z, hn, ht, hz, hd, hfr, hh⟩ :=
                ih _ _ hr (stepAt code s _) (by rw [he, hp]) (by rw [he])
              refine ⟨n + 1, z, (machineRun_cons code n s _ hf).trans hn, ht, hz, ?_, ?_, ?_⟩
              · rw [hd]
                change execStraight rest _ = execStraight rest (execInsn _ (dataState s))
                rw [move_data code _ hm s]
              · simpa [he] using hfr
              · simpa [he] using hh

/-- A decoded emitter comparison. Its inverse has the proved Boolean complement. -/
inductive EdgeTest where
  | reg (op : CmpOp) (l r : Reg)
  | imm (op : CmpOp) (l : Reg) (value : Int32)

def EdgeTest.insn : EdgeTest → String → Insn
  | .reg op l r, label => .jccReg op.toJmpCond l r label
  | .imm op l value, label => .jccImm op.toJmpCond l value label

def EdgeTest.neg : EdgeTest → EdgeTest
  | .reg op l r => .reg op.invert l r
  | .imm op l value => .imm op.invert l value

def EdgeTest.eval : EdgeTest → MachineState → Bool
  | .reg op l r, s => op.evalU64 (s.regs l) (s.regs r)
  | .imm op l value, s => op.evalU64 (s.regs l) (signExt32 value)

private theorem test_neg (test : EdgeTest) (s : MachineState) :
    test.neg.eval s = !test.eval s := by
  cases test
  all_goals exact CmpOp.invert_sound _ _ _

def branchLabel : Insn → String
  | .jccReg _ _ _ label | .jccImm _ _ _ label => label
  | _ => ""

def choiceDest (code : Array Insn) (pc : Nat) (label : String) (choice : Bool) : Option Nat :=
  if choice then findLabelIdx code label else some (pc + 1)

private theorem choice_step (code : Array Insn) (s : MachineState) (test : EdgeTest)
    (label : String) (choice : Bool) (dst : Nat)
    (he : test.eval s = choice) (hd : choiceDest code s.pc label choice = some dst) :
    stepAt code s (test.insn label) = { s with pc := dst } := by
  cases test
  all_goals simp only [EdgeTest.insn, EdgeTest.eval, stepAt, CmpOp.toJmpCond_sound] at *
  all_goals rw [he]
  all_goals cases choice
  all_goals simp only [choiceDest, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hd
  all_goals try subst dst
  all_goals try rfl
  all_goals simp only [jumpTo, hd, ↓reduceIte]

/-- Validate either polarity of the actual emitted conditional, then its selected fetched path. -/
def checkChoice (code : Array Insn) (fuel pc : Nat) (test : EdgeTest) (choice : Bool)
    (moves : List Insn) (target : Nat) : Bool :=
  match code[pc]? with
  | none => false
  | some i =>
    let label := branchLabel i
    let polarity := if i = test.insn label then some choice
      else if i = test.neg.insn label then some (!choice) else none
    match polarity with
    | none => false
    | some taken =>
      match choiceDest code pc label taken with
      | none => false
      | some dst => checkPath code fuel dst moves target

private theorem checkChoice_sound (code : Array Insn) (fuel pc : Nat) (test : EdgeTest)
    (choice : Bool) (moves : List Insn) (target : Nat)
    (h : checkChoice code fuel pc test choice moves target = true) (s : MachineState)
    (hp : s.pc = pc) (hs : s.status = .running) (he : test.eval s = choice) :
    ∃ n z, machineRun code ByteArray.empty n s = z ∧ z.pc = target ∧ z.status = .running ∧
      dataState z = execStraight moves (dataState s) ∧ z.frames = s.frames ∧ z.host = s.host := by
  unfold checkChoice at h
  cases hi : code[pc]? with
  | none => simp [hi] at h
  | some i =>
    simp only [hi] at h
    have hf := fetched_step code s i hs (by simpa [hp] using hi)
    by_cases ht : i = test.insn (branchLabel i)
    · simp only [ite_eq_left ht] at h
      cases hd : choiceDest code pc (branchLabel i) choice with
      | none => simp [hd] at h
      | some dst =>
        simp only [hd] at h
        have hz := choice_step code s test (branchLabel i) choice dst he (by simpa [hp] using hd)
        rw [← ht] at hz
        obtain ⟨n, z, hn, htgt, hstatus, hdata, hframes, hhost⟩ :=
          checkPath_sound code fuel dst moves target h (stepAt code s i)
            (by rw [hz]) (by simpa [hz] using hs)
        exact ⟨n + 1, z, (machineRun_cons code n s _ hf).trans hn, htgt, hstatus,
          by simpa [hz, dataState] using hdata, by simpa [hz] using hframes, by simpa [hz] using hhost⟩
    · simp only [ite_eq_right ht] at h
      by_cases hiNeg : i = test.neg.insn (branchLabel i)
      · simp only [ite_eq_left hiNeg] at h
        cases hd : choiceDest code pc (branchLabel i) (!choice) with
        | none => simp [hd] at h
        | some dst =>
          simp only [hd] at h
          have hz := choice_step code s test.neg (branchLabel i) (!choice) dst
            (by rw [test_neg, he]) (by simpa [hp] using hd)
          rw [← hiNeg] at hz
          obtain ⟨n, z, hn, htgt, hstatus, hdata, hframes, hhost⟩ :=
            checkPath_sound code fuel dst moves target h (stepAt code s i)
              (by rw [hz]) (by simpa [hz] using hs)
          exact ⟨n + 1, z, (machineRun_cons code n s _ hf).trans hn, htgt, hstatus,
            by simpa [hz, dataState] using hdata, by simpa [hz] using hframes, by simpa [hz] using hhost⟩
      · simp only [ite_eq_right hiNeg] at h
        contradiction

private theorem machineRun_add (code : Array Insn) (n k : Nat) (s : MachineState) :
    machineRun code ByteArray.empty (n + k) s =
      machineRun code ByteArray.empty k (machineRun code ByteArray.empty n s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ, machineRun_succ, ih]
    rfl

/-- Run the real emitter with only this terminator replaced by its fixed two-instruction
    unreachable suffix. Keep the entire block map and all next-block contexts intact. -/
def markedCode (fc : FuncCert) (b : Block) : Array Insn :=
  generateFuncCodeWithAlloc fc.func { fc.alloc with
    orderedBlocks := fc.alloc.orderedBlocks.map (fun blk =>
      if blk.id == b.id then { blk with term := .unreach } else blk) }

/-- The PC before that fixed suffix, measured from the next emitted block label or the end.
    The checker also compares the marked prefix with the actual generated prefix. -/
def termPc (fc : FuncCert) (b : Block) : Nat :=
  let suffix := fc.alloc.orderedBlocks.toList.dropWhile (fun blk => blk.id != b.id)
  let code := markedCode fc b
  let ending := match suffix with
    | _ :: next :: _ => (findLabelIdx code (blockLabel fc.func next.id)).getD code.size
    | _ => code.size
  ending - 2

def dispatchPc (fc : FuncCert) (b : Block) : Nat :=
  termPc fc b + (operandCode fc.alloc b.term).length

def termTest (alloc : AllocResult) : Term → Option EdgeTest
  | .br c _ _ _ _ => some (.imm .ne (loadVReg alloc c .r0 #[]).1 0)
  | .brCmp op l r _ _ _ _ => some (.reg op (loadVReg alloc l .r0 #[]).1
      (loadVReg alloc r .r5 (loadVReg alloc l .r0 #[]).2).1)
  | .brCmpImm op l imm _ _ _ _ => some (.imm op (loadVReg alloc l .r0 #[]).1 imm)
  | _ => none

def termArms : Term → List (Bool × BlockId × Array VReg)
  | .jmp tgt args => [(true, tgt, args)]
  | .br _ tb ta eb ea | .brCmp _ _ _ tb ta eb ea | .brCmpImm _ _ _ tb ta eb ea =>
    [(true, tb, ta), (false, eb, ea)]
  | _ => []

/-- Check each possible IR outcome against the instructions fetched from the actual program. -/
def checkArm (fc : FuncCert) (b : Block) (arm : Bool × BlockId × Array VReg) : Bool :=
  let code := generateFuncCodeWithAlloc fc.func fc.alloc
  match findBlock? fc.func.blocks.toList arm.2.1,
      findLabelIdx code (blockLabel fc.func arm.2.1) with
  | some tb, some target =>
    match termTest fc.alloc b.term with
    | none => checkPath code (code.size + 1) (dispatchPc fc b) (edgeCode fc tb.params arm.2.2) target
    | some test => checkChoice code (code.size + 1) (dispatchPc fc b) test arm.1
        (edgeCode fc tb.params arm.2.2) target
  | _, _ => false

/-- Structural block correspondence and actual emitted-path validation are decidable. -/
def EmittedChecks (fc : FuncCert) (b : Block) : Prop :=
  let code := generateFuncCodeWithAlloc fc.func fc.alloc
  blocksLookupEquiv fc.func.blocks.toList fc.alloc.orderedBlocks.toList = true ∧
  listNoDup (fc.alloc.orderedBlocks.toList.map (·.id)) = true ∧
  (findBlock? fc.func.blocks.toList b.id == some b) = true ∧
  checkPath code (code.size + 1) (termPc fc b) (operandCode fc.alloc b.term) (dispatchPc fc b) = true ∧
  (termArms b.term).all (checkArm fc b) = true ∧
  (match b.term with
   | .ret _ => decide (code[dispatchPc fc b]? = some .exit)
   | .unreach => false
   | _ => true) = true ∧
  code.toList.take (termPc fc b) = (markedCode fc b).toList.take (termPc fc b)

instance (fc : FuncCert) (b : Block) : Decidable (EmittedChecks fc b) := by
  unfold EmittedChecks
  infer_instance

/-- Validate source operands, successor parameters, allocation order, and every emitted path. -/
def checkEdgeRefinement (fc : FuncCert) (b : Block) : Bool :=
  checkDataRefinement fc b && decide (EmittedChecks fc b)

private theorem selected_choice (alloc : AllocResult) (t : Term) (s : MachineState)
    (tgt : BlockId) (args : Array VReg) (ho : observeTerm alloc t s = .jump tgt args) :
    ∃ choice, (choice, tgt, args) ∈ termArms t ∧
      ∀ test, termTest alloc t = some test → test.eval (runMoves (operandCode alloc t) s) = choice := by
  cases t
  all_goals simp only [observeTerm, taken_reg, taken_imm, CmpOp.toJmpCond_sound] at ho
  case jmp bid actual =>
    cases ho
    exact ⟨true, by simp [termArms], by simp [termTest]⟩
  case ret v => contradiction
  case unreach => contradiction
  all_goals
    split at ho
    · rename_i he
      cases ho
      refine ⟨true, by simp [termArms], ?_⟩
      intro test ht
      simp only [termTest, Option.some.injEq] at ht
      subst test
      simpa only [EdgeTest.eval, CmpOp.evalU64, evalJmpCond] using he
    · rename_i he
      cases ho
      refine ⟨false, by simp [termArms], ?_⟩
      intro test ht
      simp only [termTest, Option.some.injEq] at ht
      subst test
      simpa only [EdgeTest.eval, CmpOp.evalU64, evalJmpCond] using Bool.eq_false_iff.mpr he

private theorem test_eval_congr (test : EdgeTest) (s z : MachineState)
    (h : dataState s = dataState z) : test.eval s = test.eval z := by
  have hr := congrArg MachState.regs h
  change s.regs = z.regs at hr
  cases test
  all_goals simp only [EdgeTest.eval, hr]

private theorem checked_arm_run (fc : FuncCert) (b tb : Block) (choice : Bool)
    (tgt : BlockId) (args : Array VReg) (target : Nat)
    (h : checkArm fc b (choice, tgt, args) = true)
    (htb : findBlock? fc.func.blocks.toList tgt = some tb)
    (htarget : findLabelIdx (generateFuncCodeWithAlloc fc.func fc.alloc)
      (blockLabel fc.func tgt) = some target)
    (s : MachineState) (hp : s.pc = dispatchPc fc b) (hs : s.status = .running)
    (he : ∀ test, termTest fc.alloc b.term = some test → test.eval s = choice) :
    ∃ n z, machineRun (generateFuncCodeWithAlloc fc.func fc.alloc) ByteArray.empty n s = z ∧
      z.pc = target ∧ z.status = .running ∧
      dataState z = execStraight (edgeCode fc tb.params args) (dataState s) ∧
      z.frames = s.frames ∧ z.host = s.host := by
  unfold checkArm at h
  simp only [htb, htarget] at h
  cases ht : termTest fc.alloc b.term with
  | none =>
    rw [ht] at h
    exact checkPath_sound _ _ _ _ _ h s hp hs
  | some test =>
    rw [ht] at h
    exact checkChoice_sound _ _ _ _ _ _ _ h s hp hs (he test ht)

/-- Execution always fetches from the function's actual generated array. -/
def runEdge (fc : FuncCert) (fuel : Nat) (s : MachineState) : MachineState :=
  machineRun (generateFuncCodeWithAlloc fc.func fc.alloc) ByteArray.empty fuel s

/-- From the emitted terminator PC, reach the successor's emitted label and refine both
    live-ins and block parameters. Returns execute the fetched exit, including caller restoration. -/
def EdgeSimulation (fc : FuncCert) (b : Block) : Prop :=
  ∀ (irst : IRState) (s : MachineState) (outer : UInt64 → Prop),
    s.status = .running → s.pc = termPc fc b →
    Refines fc outer (liveAtTerm fc b) irst (dataState s) →
    (∀ tgt args, evalIRTerm b.term irst = .jump tgt args →
      ∃ tb targetPc fuel z, findBlock? fc.func.blocks.toList tgt = some tb ∧
        findLabelIdx (generateFuncCodeWithAlloc fc.func fc.alloc) (blockLabel fc.func tgt) = some targetPc ∧
        runEdge fc fuel s = z ∧ z.pc = targetPc ∧ z.status = .running ∧
        z.frames = s.frames ∧ z.host = s.host ∧
        Refines fc outer (lookupLive fc.inCert tb.id ++ tb.params.toList)
          (bindBlockParams tb.params args irst) (dataState z)) ∧
    (∀ v, b.term = .ret v →
      ∃ fuel pre z, runEdge fc fuel s = pre ∧ pre.status = .running ∧
        (generateFuncCodeWithAlloc fc.func fc.alloc)[pre.pc]? = some .exit ∧
        pre.frames = s.frames ∧ pre.host = s.host ∧ pre.regs .r0 = irst.vregs v ∧
        runEdge fc (fuel + 1) s = z ∧ z = stepAt (generateFuncCodeWithAlloc fc.func fc.alloc) pre .exit ∧
        z.regs .r0 = irst.vregs v ∧ z.mem = s.mem ∧ z.host = s.host ∧
        (s.frames = [] → z.status = .halted ∧ z.pc = pre.pc ∧ z.frames = []) ∧
        (∀ fr rest, s.frames = fr :: rest → z = popFrame pre fr rest ∧
          z.pc = fr.retPc ∧ z.frames = rest ∧ z.status = .running ∧
          z.regs .r6 = fr.r6 ∧ z.regs .r7 = fr.r7 ∧ z.regs .r8 = fr.r8 ∧
          z.regs .r9 = fr.r9 ∧ z.regs .r10 = fr.r10))

/-- All conclusions are about `machineRun` on `generateFuncCodeWithAlloc`, from `termPc`.
    The checker validates the concrete paths instead of assuming an emitter layout. -/
theorem checkEdgeRefinement_sound (fc : FuncCert) (b : Block)
    (h : checkEdgeRefinement fc b = true) : EdgeSimulation fc b := by
  obtain ⟨hd, he⟩ := Bool.and_eq_true_iff.mp h
  have he' : EmittedChecks fc b := of_decide_eq_true he
  rcases he' with ⟨_, _, _, hprefix, harms, hret, _⟩
  intro irst s outer hs hp hRef
  let code := generateFuncCodeWithAlloc fc.func fc.alloc
  have hc := checked_control fc b hd irst s outer hRef
  have hmoves := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hd).1).2
  obtain ⟨np, sp, hrp, hpp, hsp, hdp, hfp, hhp⟩ :=
    checkPath_sound code (code.size + 1) (termPc fc b) (operandCode fc.alloc b.term)
      (dispatchPc fc b) hprefix s hp hs
  have heq : dataState sp = dataState (runMoves (operandCode fc.alloc b.term) s) := by
    rw [runMoves_data _ _ hmoves]
    exact hdp
  constructor
  · intro tgt args hterm
    obtain ⟨choice, hmem, htest⟩ := selected_choice fc.alloc b.term s tgt args (hc.trans hterm)
    have hprefixRef := checked_prefix fc b hd irst s outer tgt args hterm hRef
    rw [← heq] at hprefixRef
    obtain ⟨tb, target, htb, htarget, hmove⟩ :=
      checked_moves fc b hd irst (dataState sp) outer hprefixRef tgt args hterm
    have hArm := List.all_eq_true.mp harms (choice, tgt, args) hmem
    obtain ⟨n, z, hr, ht, hz, hdata, hframes, hhost⟩ :=
      checked_arm_run fc b tb choice tgt args target hArm htb htarget sp hpp hsp (by
        intro test ht
        rw [test_eval_congr test sp _ heq]
        exact htest test ht)
    refine ⟨tb, target, np + n, z, htb, htarget, ?_, ht, hz,
      hframes.trans hfp, hhost.trans hhp, ?_⟩
    · change machineRun code ByteArray.empty (np + n) s = z
      rw [machineRun_add, hrp]
      exact hr
    · rw [hdata]
      exact hmove
  · intro v hv
    have hfetch : code[sp.pc]? = some .exit := by
      rw [hpp]
      simpa only [hv, decide_eq_true_eq] using hret
    have hval : sp.regs .r0 = irst.vregs v := by
      have hvalue := hc
      simp only [hv, observeTerm, evalIRTerm, exit_r0, IRTermResult.ret.injEq] at hvalue
      exact (congrArg (fun m => m.regs .r0) heq).trans (by simpa only [hv, dataState] using hvalue)
    let z := stepAt code sp .exit
    have hrz : runEdge fc (np + 1) s = z := by
      change machineRun code ByteArray.empty (np + 1) s = z
      rw [machineRun_succ, hrp, fetched_step code sp .exit hsp hfetch]
    have hmem : sp.mem = s.mem := by
      have hm := congrArg MachState.mem hdp
      exact hm.trans (by simpa only [hv, dataState] using ret_mem fc.alloc v (dataState s))
    have hzval : z.regs .r0 = irst.vregs v := (exit_r0 sp).trans hval
    refine ⟨np, sp, z, hrp, hsp, hfetch, hfp, hhp, hval, hrz, rfl, hzval, ?_, ?_, ?_, ?_⟩
    · cases hf : sp.frames
      all_goals simpa [z, stepAt, hf, popFrame] using hmem
    · cases hf : sp.frames
      all_goals simpa [z, stepAt, hf, popFrame] using hhp
    · intro hf
      simp [z, stepAt, hfp, hf]
    · intro fr rest hf
      have he : z = popFrame sp fr rest := by simp [z, stepAt, hfp, hf]
      rw [he]
      exact ⟨rfl, rfl, rfl, hsp, rfl, rfl, rfl, rfl, rfl⟩

def prologueCode (fc : FuncCert) : List Insn :=
  (emitParallelLocMoves (entryPrologueMoveArray fc.alloc fc.func.params.toList) .r0 .r5 #[]).toList

/-- Check the entry label at PC zero and the ABI moves in the actual emitted prefix. -/
def checkEntryPrologue (fc : FuncCert) : Bool :=
  let code := generateFuncCodeWithAlloc fc.func fc.alloc
  fc.func.isEntry && decide (code[0]? = some (.label "entrypoint")) &&
  decide (findLabelIdx code "entrypoint" = some 0) &&
  checkPath code (code.size + 1) 0 (prologueCode fc) (1 + (prologueCode fc).length)

/-- Entry marshaling runs from PC zero of the actual program to the first body instruction. -/
theorem entryPrologue_refines (fc : FuncCert) (outer : UInt64 → Prop)
    (live : List VReg) (irst : IRState) (s : MachineState)
    (hCheck : checkEntryPrologue fc = true) (hp : s.pc = 0) (hs : s.status = .running)
    (hLen : fc.func.params.toList.length ≤ 5) (hND : listNoDup fc.func.params.toList = true)
    (hValid : ∀ p ∈ fc.func.params.toList,
      vregLocValid (alignedBaseStack fc.func.stackAllocBytes) fc.alloc.totalStackBytes fc.alloc p = true ∧
      ∀ v, getLoc fc.alloc p ≠ .imm v)
    (hDisj : pairwiseDisjointLocs fc.alloc fc.func.params.toList = true)
    (hSub : ∀ v ∈ live, v ∈ fc.func.params.toList)
    (hMem : MemAgreeOutside (fun a => outer a ∨
      inFrameSpill irst.stackPtr (alignedBaseStack fc.func.stackAllocBytes) fc.alloc.totalStackBytes a)
      irst.mem s.mem)
    (hSp : irst.stackPtr = s.regs .r10) (hRo : irst.rodataBase = s.rodataBase)
    (hArgs : ∀ i (hi : i < fc.func.params.toList.length),
      irst.vregs fc.func.params.toList[i] = s.regs ([Reg.r1, .r2, .r3, .r4, .r5][i]'(by
        simp only [List.length_cons, List.length_nil] at *
        omega))) :
    ∃ fuel z, runEdge fc fuel s = z ∧ z.pc = 1 + (prologueCode fc).length ∧
      z.status = .running ∧ z.frames = s.frames ∧ z.host = s.host ∧
      findLabelIdx (generateFuncCodeWithAlloc fc.func fc.alloc) "entrypoint" = some 0 ∧
      Refines fc outer live irst (dataState z) := by
  simp only [checkEntryPrologue, Bool.and_eq_true, decide_eq_true_eq] at hCheck
  obtain ⟨n, z, hn, ht, hz, hd, hf, hh⟩ := checkPath_sound _ _ _ _ _ hCheck.2 s hp hs
  refine ⟨n, z, hn, ht, hz, hf, hh, hCheck.1.2, ?_⟩
  rw [hd]
  exact emitParallelLocMoves_refines_entryPrologue fc.alloc
    (alignedBaseStack fc.func.stackAllocBytes) fc.alloc.totalStackBytes outer fc.func.params.toList
    live irst (dataState s) hLen hND hValid hDisj hSub hMem hSp hRo hArgs

/-- SSA-valid non-coalesced cycle: fresh `(v2, v3) ← (v1, v0)` in `(r1, r2)`. -/
def cycleSource : Block := { id := 0, term := .jmp 1 #[1, 0] }
def cycleTarget : Block := { id := 1, params := #[2, 3], term := .ret 2 }
def cycleCert : FuncCert where
  func := { name := "cycle"
            labelPrefix := "cycle_"
            params := #[0, 1]
            blocks := #[cycleSource, cycleTarget]
            nextVReg := 4 }
  alloc := { locs := ((((Std.HashMap.emptyWithCapacity 16).insert 0 (.reg .r1)).insert 1
               (.reg .r2)).insert 2 (.reg .r1)).insert 3 (.reg .r2)
             orderedBlocks := #[cycleSource, cycleTarget]
             totalStackBytes := 0
             spillCount := 0
             usesScratch := true }
  inCert := [(0, []), (1, [])]
  outCert := [(0, [0, 1]), (1, [])]

private theorem cycle_target_checks : TargetChecks cycleCert cycleSource cycleTarget #[1, 0] := by
  refine ⟨rfl, by decide, ?_, by cbv, ?_, ?_, ?_, ?_, ?_, by cbv⟩
  · intro p hp
    have hp' : p = 2 ∨ p = 3 := by simpa [cycleTarget] using hp
    rcases hp' with rfl | rfl
    all_goals constructor
    all_goals cbv
  · intro p _ v hv hn
    exact False.elim (hn hv)
  · intro v hv hn
    exact False.elim (hn hv)
  · intro a ha
    have ha' : a = 1 ∨ a = 0 := by simpa using ha
    rcases ha' with rfl | rfl
    all_goals refine ⟨by decide, ?_⟩
    all_goals cbv
  · intro hh
    have hx : (cycleTarget.params.toList.zip [1, 0]).any (fun (p, a) =>
        moveUsesMemTmpR5 (getLoc cycleCert.alloc p) (getLoc cycleCert.alloc a)) = false := by cbv
    rw [hx] at hh
    contradiction
  · intro v hv
    have hv' : v = 2 ∨ v = 3 := by simpa [cycleCert, cycleTarget, lookupLive] using hv
    rcases hv' with rfl | rfl
    all_goals cbv

theorem cycle_accepted : checkEdgeRefinement cycleCert cycleSource = true := by
  have ht : checkTarget cycleCert cycleSource (1, #[1, 0]) = true := by
    change (decide (TargetChecks cycleCert cycleSource cycleTarget #[1, 0]) && _) = true
    rw [decide_eq_true cycle_target_checks]
    cbv
  apply Bool.and_eq_true_iff.mpr
  constructor
  · change (_ && _ && (checkTarget cycleCert cycleSource (1, #[1, 0]) && true) && _ && _) = true
    rw [ht]
    cbv
  · cbv

/-- Symbolic values and arbitrary memory/host: the generated fallthrough swaps both values. -/
theorem cycle_machine_preserves_swap (s : MachineState) :
    let run := machineRun (generateFuncCodeWithAlloc cycleCert.func cycleCert.alloc) ByteArray.empty 4
      { s with pc := 0, status := .running }
    run.regs .r1 = s.regs .r2 ∧ run.regs .r2 = s.regs .r1 ∧
      run.status = .running ∧ run.pc = 4 := by cbv

theorem arity_rejected :
    checkEdgeRefinement cycleCert { cycleSource with term := .jmp 1 #[1] } = false := by cbv

/-- Two distinct target parameters cannot share one register. -/
def aliasCert : FuncCert :=
  { cycleCert with alloc := { cycleCert.alloc with locs := cycleCert.alloc.locs.insert 3 (.reg .r1) } }

theorem aliasing_rejected : checkEdgeRefinement aliasCert cycleSource = false := by
  have hBad : ¬TargetChecks aliasCert cycleSource cycleTarget #[1, 0] := by
    intro h
    rcases h with ⟨_, _, _, hd, _⟩
    have hx : pairwiseDisjointLocs aliasCert.alloc cycleTarget.params.toList = false := by cbv
    rw [hx] at hd
    contradiction
  have ht : checkTarget aliasCert cycleSource (1, #[1, 0]) = false := by
    change (decide (TargetChecks aliasCert cycleSource cycleTarget #[1, 0]) && _) = false
    rw [decide_eq_false hBad]
    rfl
  have hd : checkDataRefinement aliasCert cycleSource = false := by
    change (_ && _ && (checkTarget aliasCert cycleSource (1, #[1, 0]) && true) && _ && _) = false
    rw [ht]
    cbv
  simp only [checkEdgeRefinement, hd, Bool.false_and]

def returnFunc : Func :=
  { name := "return_v0", params := #[0], blocks := #[{ id := 0, term := .ret 0 }], nextVReg := 1 }

/-- The finite return certificate used for a kernel-checked live-out regression. -/
def returnCert : FuncCert where
  func := returnFunc
  alloc := { locs := (Std.HashMap.emptyWithCapacity 16).insert 0 (.reg .r1)
             orderedBlocks := returnFunc.blocks
             totalStackBytes := 0
             spillCount := 0
             usesScratch := false }
  inCert := [(0, [])]
  outCert := [(0, [])]

theorem return_live_out_empty : lookupLive returnCert.outCert 0 = [] := by rfl

theorem return_accepted : checkEdgeRefinement returnCert returnFunc.blocks[0]! = true := by cbv

/-- Exercise the real certificate producer, whose unbounded loops are runtime computations.
    The soundness theorem above remains entirely kernel checked. -/
def generatedReturnRegression : Bool :=
  let fc := buildFuncCert returnFunc
  (lookupLive fc.outCert 0).isEmpty && checkEdgeRefinement fc returnFunc.blocks[0]!

#eval do
  unless generatedReturnRegression do
    throw (IO.userError "Generated return v0 certificate failed edge refinement")
  IO.println "[Generated return v0 regression PASSED] outCert = [], checkEdgeRefinement = true"

theorem cycle_entry_accepted : checkEntryPrologue cycleCert = true := by cbv

def inconsistentCert : FuncCert :=
  { cycleCert with alloc := { cycleCert.alloc with orderedBlocks := #[cycleSource] } }

theorem inconsistent_order_rejected : checkEdgeRefinement inconsistentCert cycleSource = false := by
  have hBad : ¬EmittedChecks inconsistentCert cycleSource := by
    intro h
    have hx : blocksLookupEquiv inconsistentCert.func.blocks.toList
        inconsistentCert.alloc.orderedBlocks.toList = false := by cbv
    have hh := h.1
    rw [hx] at hh
    contradiction
  simp only [checkEdgeRefinement, decide_eq_false hBad, Bool.and_false]

/-- Exercise every conditional layout: both no-op optimizations, either no-op arm alone,
    auxiliary labels, either successor next, and neither successor next. -/
def layoutCert (kind : Nat) (tNoop eNoop : Bool) (next : Nat) : FuncCert :=
  let ta := if tNoop then #[0, 1] else #[1, 0]
  let ea := if eNoop then #[0, 1] else #[1, 0]
  let term := match kind with
    | 0 => Term.br 0 1 ta 2 ea
    | 1 => Term.brCmp .ult 0 1 1 ta 2 ea
    | _ => Term.brCmpImm .slt 0 (-1) 1 ta 2 ea
  let source : Block := { id := 0, term }
  let yes : Block := { id := 1, params := #[2, 3], term := .ret 2 }
  let no : Block := { id := 2, params := #[4, 5], term := .ret 4 }
  let pad : Block := { id := 3, term := .ret 0 }
  let blocks := #[source, yes, no, pad]
  let ordered := match next with
    | 1 => blocks
    | 2 => #[source, no, yes, pad]
    | _ => #[source, pad, yes, no]
  { func := { cycleCert.func with blocks, nextVReg := 6 }
    alloc := { cycleCert.alloc with
      orderedBlocks := ordered
      locs := (cycleCert.alloc.locs.insert 4 (.reg .r1)).insert 5 (.reg .r2) }
    inCert := [(0, []), (1, []), (2, []), (3, [])]
    outCert := [(0, [0, 1]), (1, []), (2, []), (3, [])] }

#eval do
  for kind in [0:3] do
    for tNoop in [true, false] do
      for eNoop in [true, false] do
        for next in [0:3] do
          let fc := layoutCert kind tNoop eNoop next
          for block in fc.func.blocks do
            unless checkEdgeRefinement fc block do
              throw (IO.userError s!"Rejected layout {kind}, {tNoop}, {eNoop}, next={next}, block={block.id}")
  let explicit := { cycleCert with alloc := { cycleCert.alloc with
    orderedBlocks := #[cycleTarget, cycleSource] } }
  unless checkEdgeRefinement explicit cycleSource do
    throw (IO.userError "Rejected explicit jump layout")
  let fc := layoutCert 1 false false 0
  let source := { fc.func.blocks[0]! with stmts := #[.cmp .ult 6 0 1] }
  let blocks := fc.func.blocks.set! 0 source
  let withStmt := { fc with
    func := { fc.func with blocks, nextVReg := 7 }
    alloc := { fc.alloc with
      orderedBlocks := fc.alloc.orderedBlocks.set! 0 source
      locs := fc.alloc.locs.insert 6 (.reg .r3) } }
  for block in blocks do
    unless checkEdgeRefinement withStmt block do
      throw (IO.userError s!"Rejected nonempty body / auxiliary counter at block {block.id}")
  IO.println "[Emitted layout regressions PASSED] 36 branch layouts, explicit jump, body and auxiliary counter"

/-- Register-only comparison keeps the live left operand in `r5` without a scratch load. -/
def liveR5Source : Block := { id := 0, term := .brCmp .ne 63 64 1 #[] 2 #[] }

def liveR5Cert : FuncCert where
  func := { name := "live_r5"
            labelPrefix := "live_r5_"
            params := #[63, 64]
            blocks := #[liveR5Source, { id := 1, term := .ret 63 }, { id := 2, term := .ret 64 }]
            nextVReg := 65 }
  alloc := { locs := ((Std.HashMap.emptyWithCapacity 16).insert 63 (.reg .r5)).insert 64 (.reg .r1)
             orderedBlocks := #[liveR5Source, { id := 1, term := .ret 63 }, { id := 2, term := .ret 64 }]
             totalStackBytes := 0
             spillCount := 0
             usesScratch := false }
  inCert := [(0, []), (1, [63]), (2, [64])]
  outCert := [(0, [63, 64]), (1, []), (2, [])]

theorem live_r5_prefix_empty : operandCode liveR5Cert.alloc liveR5Source.term = [] := by cbv

theorem live_r5_accepted : checkEdgeRefinement liveR5Cert liveR5Source = true := by
  have hEmpty : edgeCode liveR5Cert #[] #[] = [] := by cbv
  have hYes : TargetChecks liveR5Cert liveR5Source { id := 1, term := .ret 63 } #[] := by
    simp only [TargetChecks]
    rw [hEmpty]
    simp [liveR5Cert, liveR5Source, lookupLive, liveAtTerm]
    all_goals cbv
  have hNo : TargetChecks liveR5Cert liveR5Source { id := 2, term := .ret 64 } #[] := by
    simp only [TargetChecks]
    rw [hEmpty]
    simp [liveR5Cert, liveR5Source, lookupLive, liveAtTerm]
    all_goals cbv
  have ht : checkTarget liveR5Cert liveR5Source (1, #[]) = true := by
    change (decide (TargetChecks liveR5Cert liveR5Source { id := 1, term := .ret 63 } #[]) && _) = true
    rw [decide_eq_true hYes]
    cbv
  have he : checkTarget liveR5Cert liveR5Source (2, #[]) = true := by
    change (decide (TargetChecks liveR5Cert liveR5Source { id := 2, term := .ret 64 } #[]) && _) = true
    rw [decide_eq_true hNo]
    cbv
  apply Bool.and_eq_true_iff.mpr
  constructor
  · change (_ && _ &&
      (checkTarget liveR5Cert liveR5Source (1, #[]) &&
        (checkTarget liveR5Cert liveR5Source (2, #[]) && true)) && _ && _) = true
    rw [ht, he]
    cbv
  · cbv

/-- A nontrivial entry ABI permutation executes the emitted prefix from PC zero. -/
def swappedEntryCert : FuncCert :=
  { cycleCert with func := { cycleCert.func with params := #[1, 0] } }

theorem swapped_entry_accepted : checkEntryPrologue swappedEntryCert = true := by cbv

theorem swapped_entry_machine (s : MachineState) :
    let run := runEdge swappedEntryCert 4 { s with pc := 0, status := .running }
    run.pc = 4 ∧ run.status = .running ∧ run.regs .r1 = s.regs .r2 ∧
      run.regs .r2 = s.regs .r1 ∧ run.frames = s.frames ∧ run.host = s.host := by cbv

theorem return_machine_halts (s : MachineState) :
    let run := runEdge returnCert 2 { s with pc := 1, status := .running, frames := [] }
    run.pc = 2 ∧ run.status = .halted ∧ run.regs .r0 = s.regs .r1 ∧
      run.mem = s.mem ∧ run.host = s.host := by
  cbv
  repeat constructor

theorem return_machine_restores_caller (s : MachineState) (fr : CallFrame) (rest : List CallFrame) :
    let run := runEdge returnCert 2 { s with pc := 1, status := .running, frames := fr :: rest }
    run.pc = fr.retPc ∧ run.status = .running ∧ run.frames = rest ∧
      run.regs .r0 = s.regs .r1 ∧ run.regs .r6 = fr.r6 ∧ run.regs .r7 = fr.r7 ∧
      run.regs .r8 = fr.r8 ∧ run.regs .r9 = fr.r9 ∧ run.regs .r10 = fr.r10 ∧
      run.mem = s.mem ∧ run.host = s.host := by
  cbv
  repeat constructor

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.ProgramEdgeRefinement."

end LeanSVM.Compiler.ProgramEdgeRefinement
