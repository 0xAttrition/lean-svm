import Examples.StrictFallibleReplay

/-! Concrete strict ELF executions with independent source, scratch, and runtime proofs. -/

namespace Examples.StrictFallibleRuntime

open LeanSVM LeanSVM.Compiler LeanSVM.Verify
open LowerSource LowerSemantics LowerObservation EntrypointSemantics CertifiedAdmissibility
open Examples.StrictFallibleReplay

open Lean Elab Term Meta in
partial def internMonoCode (baseName : Name) (code : MonoCode) : StateRefT Nat TermElabM Expr := do
  let children : List MonoCode := match code with
    | .letBind _ _ b => [b]
    | .jp _ _ b c => [b, c]
    | .cases _ alts fallback => alts.map (fun (_, _, b) => b) ++ fallback.toList
    | _ => []
  let mut value := toExpr code
  for child in children do
    let replacement ← internMonoCode baseName child
    let original := toExpr child
    value := value.replace fun e => if e == original then some replacement else none
  let i ← get
  modify (· + 1)
  let name := baseName.appendAfter s!"_{i}"
  addAndCompile (.defnDecl {
    name := name, levelParams := [], type := mkConst ``MonoCode, value := value
    hints := .regular 0, safety := .safe })
  return mkConst name

open Lean Elab Term in
elab "strict_source_fixture" n:ident : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo n
  let (m, _) ← match LowerExtract.extractForLower (← getEnv) name with
    | .ok data => pure data
    | .error msg => throwError "source fixture: {msg}"
  let mut value := toExpr m
  let baseName := (← getCurrNamespace) ++ Name.mkSimple (name.getString! ++ "Code")
  for decl in m.decls do
    let (replacement, _) ← (internMonoCode (baseName ++ decl.name) decl.body).run 0
    let original := toExpr decl.body
    value := value.replace fun e => if e == original then some replacement else none
  return value

def evilMono : MonoProgram := strict_source_fixture evilEntry

open Lean Elab Tactic Meta in
elab "checked_rfl" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← goal.getType
  let sub ← mkFreshExprSyntheticOpaqueMVar target
  replaceMainGoal [sub.mvarId!]
  evalTactic (← `(tactic| rfl))
  let proof ← instantiateMVars sub
  let target ← instantiateMVars target
  let closure ← Closure.mkValueTypeClosure target proof false
  let name ← mkAuxLemma closure.levelParams.toList closure.type closure.value
  goal.assign (mkAppN (mkConst name closure.levelArgs.toList) closure.exprArgs)

open Lean Elab Tactic Meta in
elab "checked_step " t:tacticSeq : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← goal.getType
  let sub ← mkFreshExprSyntheticOpaqueMVar target
  replaceMainGoal [sub.mvarId!]
  evalTactic t
  let proof ← instantiateMVars sub
  let target ← instantiateMVars target
  if (← withTransparency .all (whnf target)).isConstOf ``True then
    goal.assign proof
    return
  let closure ← Closure.mkValueTypeClosure target proof false
  let name ← mkAuxLemma closure.levelParams.toList closure.type closure.value
  goal.assign (mkAppN (mkConst name closure.levelArgs.toList) closure.exprArgs)

macro "mono_trace" : tactic => `(tactic|
  repeat first
    | exact .refl _
    | checked_step refine .step (.letVal (by checked_rfl)) ?_
    | checked_step refine .step (.letCall (by checked_rfl)) ?_
    | checked_step refine .step .jpDef ?_
    | checked_step refine .step (.jmp (by checked_rfl)) ?_
    | checked_step refine .step (.casesTake (by checked_rfl)) ?_
    | checked_step refine .step (.retFrame (by checked_rfl)) ?_
    | checked_step refine .step (.retTop (by checked_rfl)) ?_)

theorem packed_mono (x : Input) :
    MonoHalts packedResult.2.monoProg packedResult.2.rodata x
      ⟨0, Proofs.storeBytes x.initMem x.ptr .b8
        (packedHelper (x.ptr + 8) x.ptr x.ptr x.ptr x.ptr x.ptr), x.hostState⟩ := by
  mono_trace
  simp only [CertifiedIR.and_mask64]
  exact .refl _

theorem packed_correspondence :
    SourceCorrespondence packedEntry packedResult.2.monoProg packedResult.2.rodata := by
  intro x s hi rc post hr
  change (0, s.writeU64 x.ptr (packedHelper (x.ptr + 8) x.ptr x.ptr x.ptr x.ptr x.ptr)) = (rc, post) at hr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr.symm
  refine ⟨_, packed_mono x, OutputRep.of_exact rfl hi.2.2 ?_⟩
  rw [CompileProofs.svmState_writeU64_eq_storeBytes, hi.1]

theorem packedFallible_mono (x : Input) :
    MonoHalts packedFallibleResult.2.monoProg packedFallibleResult.2.rodata x
      (if x.ptr + 8 = 0 then ⟨123, x.initMem, x.hostState⟩ else
        ⟨0, Proofs.storeBytes x.initMem x.ptr .b8
          (packedHelper (x.ptr + 8) x.ptr x.ptr x.ptr x.ptr x.ptr), x.hostState⟩) := by
  mono_trace
  simp only [CertifiedIR.and_mask64]
  by_cases h : x.ptr + 8 = 0
  · simp only [h, beq_self_eq_true, boolW, ↓reduceIte]
    mono_trace
  · simp only [h, beq_eq_false_iff_ne.mpr h, boolW, Bool.false_eq_true, ↓reduceIte]
    mono_trace
    simp only [CertifiedIR.and_mask64]
    exact .refl _

theorem packedFallible_correspondence :
    SourceCorrespondence packedFallibleEntry packedFallibleResult.2.monoProg
      packedFallibleResult.2.rodata := by
  intro x s hi rc post hr
  by_cases h : x.ptr + 8 = 0
  · have hr' : SolanaM.runEntry (packedFallibleEntry x.ptr) s = (123, s) := by
      simp [packedFallibleEntry, packedFallibleHelper, SolanaM.runEntry, h]
    rw [hr'] at hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr.symm
    refine ⟨⟨123, x.initMem, x.hostState⟩, ?_, OutputRep.of_exact rfl hi.2.2 hi.1⟩
    simpa only [h, ↓reduceIte] using packedFallible_mono x
  · have hr' : SolanaM.runEntry (packedFallibleEntry x.ptr) s =
        (0, s.writeU64 x.ptr (packedHelper (x.ptr + 8) x.ptr x.ptr x.ptr x.ptr x.ptr)) := by
      simp [packedFallibleEntry, packedFallibleHelper, packedHelper, rawStoreU64, SolanaM.runEntry, h]
    rw [hr'] at hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr.symm
    refine ⟨⟨0, Proofs.storeBytes x.initMem x.ptr .b8
      (packedHelper (x.ptr + 8) x.ptr x.ptr x.ptr x.ptr x.ptr), x.hostState⟩,
      ?_, OutputRep.of_exact rfl hi.2.2 ?_⟩
    · simpa only [h, ↓reduceIte] using packedFallible_mono x
    · rw [CompileProofs.svmState_writeU64_eq_storeBytes, hi.1]

theorem writeU32_meta (s : SvmState) (p : Ptr) (v : UInt32) :
    (s.writeU32 p v).toMeta = s.toMeta := rfl

theorem writeU64_meta (s : SvmState) (p : Ptr) (v : UInt64) :
    (s.writeU64 p v).toMeta = s.toMeta := rfl

def evilOutput (x : Input) : Output :=
  let d := Proofs.loadBytes x.initMem (x.ptr + 8 + 8) .b8
  let ix := Proofs.loadBytes x.initMem (x.ptr + 8 + 16) .b8
  let mode := Proofs.loadBytes x.initMem (d + 48) .b8
  let req := Proofs.loadBytes x.initMem (ix + 24) .b8
  let qty := Proofs.loadBytes x.initMem (ix + 48) .b8
  let mark := Proofs.loadBytes x.initMem (ix + 64) .b8
  if Proofs.loadBytes x.initMem (x.ptr + 8) .b8 = 0 then
    ⟨Err.invalidInstructionData, x.initMem, x.hostState⟩
  else if mode = 0 then
    ⟨0, Proofs.storeBytes (Proofs.storeBytes (Proofs.storeBytes (Proofs.storeBytes
      (Proofs.storeBytes x.initMem d .b4 0x5445524D) (d + 4) .b4 0)
      (d + 8) .b8 req) (d + 16) .b8 mark) (d + 24) .b8 (qty + 1), x.hostState⟩
  else if mode = 2 then
    ⟨0, Proofs.storeBytes (Proofs.storeBytes (Proofs.storeBytes (Proofs.storeBytes
      (Proofs.storeBytes x.initMem d .b4 0x5445524D) (d + 4) .b4 7)
      (d + 8) .b8 req) (d + 16) .b8 mark) (d + 24) .b8 qty, x.hostState⟩
  else ⟨123, x.initMem, x.hostState⟩

theorem evil_mono_zero (x : Input)
    (hn : Proofs.loadBytes x.initMem (x.ptr + 8) .b8 = 0)
 :
    MonoHalts evilMono [] x (evilOutput x) := by
  simp only [evilOutput, hn, ↓reduceIte]
  mono_trace
  simp only [CertifiedIR.and_mask64]
  simp only [hn, beq_self_eq_true, boolW, ↓reduceIte]
  mono_trace

theorem evil_mono_mode0 (x : Input)
    (hn : Proofs.loadBytes x.initMem (x.ptr + 8) .b8 ≠ 0)
    (hm : Proofs.loadBytes x.initMem (Proofs.loadBytes x.initMem (x.ptr + 8 + 8) .b8 + 48) .b8 = 0)
 :
    MonoHalts evilMono [] x (evilOutput x) := by
  simp only [evilOutput, hn, hm, ↓reduceIte]
  mono_trace
  simp only [CertifiedIR.and_mask64]
  simp only [beq_eq_false_iff_ne.mpr hn, boolW, Bool.false_eq_true, ↓reduceIte]
  mono_trace
  simp only [CertifiedIR.and_mask64]
  simp only [hm, beq_self_eq_true, boolW, ↓reduceIte]
  mono_trace
  simp only [CertifiedIR.and_mask64]
  exact .refl _

theorem evil_mono_mode2 (x : Input)
    (hn : Proofs.loadBytes x.initMem (x.ptr + 8) .b8 ≠ 0)
    (hm : Proofs.loadBytes x.initMem (Proofs.loadBytes x.initMem (x.ptr + 8 + 8) .b8 + 48) .b8 ≠ 0)
    (h2 : Proofs.loadBytes x.initMem (Proofs.loadBytes x.initMem (x.ptr + 8 + 8) .b8 + 48) .b8 = 2)
 :
    MonoHalts evilMono [] x (evilOutput x) := by
  simp only [evilOutput, hn, h2, ↓reduceIte]
  mono_trace
  simp only [CertifiedIR.and_mask64]
  simp only [beq_eq_false_iff_ne.mpr hn, boolW, Bool.false_eq_true, ↓reduceIte]
  mono_trace
  simp only [CertifiedIR.and_mask64]
  simp only [beq_eq_false_iff_ne.mpr hm, boolW, Bool.false_eq_true, ↓reduceIte]
  mono_trace
  simp only [CertifiedIR.and_mask64]
  simp only [h2, beq_self_eq_true, boolW, ↓reduceIte]
  mono_trace
  simp only [CertifiedIR.and_mask64]
  exact .refl _

theorem evil_mono_other (x : Input)
    (hn : Proofs.loadBytes x.initMem (x.ptr + 8) .b8 ≠ 0)
    (hm : Proofs.loadBytes x.initMem (Proofs.loadBytes x.initMem (x.ptr + 8 + 8) .b8 + 48) .b8 ≠ 0)
    (h2 : Proofs.loadBytes x.initMem (Proofs.loadBytes x.initMem (x.ptr + 8 + 8) .b8 + 48) .b8 ≠ 2)
 :
    MonoHalts evilMono [] x (evilOutput x) := by
  simp only [evilOutput, hn, hm, h2, ↓reduceIte]
  mono_trace
  simp only [CertifiedIR.and_mask64]
  simp only [beq_eq_false_iff_ne.mpr hn, boolW, Bool.false_eq_true, ↓reduceIte]
  mono_trace
  simp only [CertifiedIR.and_mask64]
  simp only [beq_eq_false_iff_ne.mpr hm, boolW, Bool.false_eq_true, ↓reduceIte]
  mono_trace
  simp only [CertifiedIR.and_mask64]
  simp only [beq_eq_false_iff_ne.mpr h2, boolW, Bool.false_eq_true, ↓reduceIte]
  mono_trace

theorem evil_mono (x : Input) : MonoHalts evilMono [] x (evilOutput x) := by
  by_cases hn : Proofs.loadBytes x.initMem (x.ptr + 8) .b8 = 0
  · exact evil_mono_zero x hn
  · by_cases hm : Proofs.loadBytes x.initMem (Proofs.loadBytes x.initMem (x.ptr + 8 + 8) .b8 + 48) .b8 = 0
    · exact evil_mono_mode0 x hn hm
    · by_cases h2 : Proofs.loadBytes x.initMem (Proofs.loadBytes x.initMem (x.ptr + 8 + 8) .b8 + 48) .b8 = 2
      · exact evil_mono_mode2 x hn hm h2
      · exact evil_mono_other x hn hm h2

def evilModel (ptr : Ptr) (s : SvmState) : UInt64 × SvmState :=
  let p := ptr + 8
  let d := s.readU64 (p + 8)
  let ix := s.readU64 (p + 16)
  let mode := s.readU64 (d + 48)
  let req := s.readU64 (ix + 24)
  let qty := s.readU64 (ix + 48)
  let mark := s.readU64 (ix + 64)
  if s.readU64 p = 0 then (Err.invalidInstructionData, s)
  else if mode = 0 then
    (0, ((((s.writeU32 d 0x5445524D).writeU32 (d + 4) 0).writeU64 (d + 8) req).writeU64
      (d + 16) mark).writeU64 (d + 24) (qty + 1))
  else if mode = 2 then
    (0, ((((s.writeU32 d 0x5445524D).writeU32 (d + 4) 7).writeU64 (d + 8) req).writeU64
      (d + 16) mark).writeU64 (d + 24) qty)
  else (123, s)


def evilAction (d req qty mark : UInt64) (flag : UInt32) : SolanaM Unit := do
  rawStoreU32 d 0x5445524D
  rawStoreU32 (d + 4) flag
  rawStoreU64 (d + 8) req
  rawStoreU64 (d + 16) mark
  rawStoreU64 (d + 24) qty

def evilAfterCheck (d ix : UInt64) : SolanaM Unit := do
  let mode ← rawLoadU64 (d + 48)
  let req ← rawLoadU64 (ix + 24)
  let qty ← rawLoadU64 (ix + 48)
  let mark ← rawLoadU64 (ix + 64)
  if mode == 0 then evilAction d req (qty + 1) mark 0
  else if mode == 2 then evilAction d req qty mark 7
  else SolanaM.fail 123

theorem evil_prefix (p : Ptr) (s : SvmState) :
    handleEvil p s = (SolanaM.require (s.readU64 p != 0) Err.invalidInstructionData >>= fun _ =>
      evilAfterCheck (s.readU64 (p + 8)) (s.readU64 (p + 16))) s := rfl

theorem conditional_apply {α β : Type} (p : Prop) [Decidable p] (f g : α → β) (a : α) :
    (if p then f else g) a = if p then f a else g a := by
  by_cases h : p
  all_goals simp only [h, ↓reduceIte]

theorem evil_after_check (d ix : UInt64) (s : SvmState) :
    evilAfterCheck d ix s =
      if s.readU64 (d + 48) == 0 then
        evilAction d (s.readU64 (ix + 24)) (s.readU64 (ix + 48) + 1) (s.readU64 (ix + 64)) 0 s
      else if s.readU64 (d + 48) == 2 then
        evilAction d (s.readU64 (ix + 24)) (s.readU64 (ix + 48)) (s.readU64 (ix + 64)) 7 s
      else .err 123 s := by
  simp only [evilAfterCheck, rawLoadU64, bind, SolanaM.bind, conditional_apply, SolanaM.fail]

theorem evil_action (d req qty mark : UInt64) (flag : UInt32) (s : SvmState) :
    evilAction d req qty mark flag s =
      .ok () (((((s.writeU32 d 0x5445524D).writeU32 (d + 4) flag).writeU64 (d + 8) req).writeU64
        (d + 16) mark).writeU64 (d + 24) qty) := rfl

theorem evil_run_zero (ptr : Ptr) (s : SvmState)
    (hn : s.readU64 (ptr + 8) = 0)
 : SolanaM.runEntry (evilEntry ptr) s = evilModel ptr s := by
  simp only [evilModel, hn, ↓reduceIte]
  unfold evilEntry SolanaM.runEntry
  rw [evil_prefix]
  simp only [bind, SolanaM.bind, SolanaM.require, bne_iff_ne]
  simp [hn, SolanaM.fail, Err.invalidInstructionData]

theorem evil_run_mode0 (ptr : Ptr) (s : SvmState)
    (hn : s.readU64 (ptr + 8) ≠ 0)
    (hm : s.readU64 (s.readU64 (ptr + 8 + 8) + 48) = 0)
 : SolanaM.runEntry (evilEntry ptr) s = evilModel ptr s := by
  simp only [evilModel, hn, hm, ↓reduceIte]
  unfold evilEntry SolanaM.runEntry
  rw [evil_prefix]
  simp only [bind, SolanaM.bind, SolanaM.require, bne_iff_ne]
  rw [ite_eq_left hn]
  simp only [SolanaM.pure]
  rw [evil_after_check]
  simp [hm, evil_action]

theorem evil_run_mode2 (ptr : Ptr) (s : SvmState)
    (hn : s.readU64 (ptr + 8) ≠ 0)
    (h2 : s.readU64 (s.readU64 (ptr + 8 + 8) + 48) = 2)
 : SolanaM.runEntry (evilEntry ptr) s = evilModel ptr s := by
  simp only [evilModel, hn, h2, ↓reduceIte]
  unfold evilEntry SolanaM.runEntry
  rw [evil_prefix]
  simp only [bind, SolanaM.bind, SolanaM.require, bne_iff_ne]
  rw [ite_eq_left hn]
  simp only [SolanaM.pure]
  rw [evil_after_check]
  simp [h2, evil_action]

theorem evil_run_other (ptr : Ptr) (s : SvmState)
    (hn : s.readU64 (ptr + 8) ≠ 0)
    (hm : s.readU64 (s.readU64 (ptr + 8 + 8) + 48) ≠ 0)
    (h2 : s.readU64 (s.readU64 (ptr + 8 + 8) + 48) ≠ 2)
 : SolanaM.runEntry (evilEntry ptr) s = evilModel ptr s := by
  simp only [evilModel, hn, hm, h2, ↓reduceIte]
  unfold evilEntry SolanaM.runEntry
  rw [evil_prefix]
  simp only [bind, SolanaM.bind, SolanaM.require, bne_iff_ne]
  rw [ite_eq_left hn]
  simp only [SolanaM.pure]
  rw [evil_after_check]
  simp [hm, h2]

theorem evil_run (ptr : Ptr) (s : SvmState) : SolanaM.runEntry (evilEntry ptr) s = evilModel ptr s := by
  by_cases hn : s.readU64 (ptr + 8) = 0
  · exact evil_run_zero ptr s hn
  · by_cases hm : s.readU64 (s.readU64 (ptr + 8 + 8) + 48) = 0
    · exact evil_run_mode0 ptr s hn hm
    · by_cases h2 : s.readU64 (s.readU64 (ptr + 8 + 8) + 48) = 2
      · exact evil_run_mode2 ptr s hn h2
      · exact evil_run_other ptr s hn hm h2


section
attribute [local simp] CompileProofs.svmState_readU64_eq_loadBytes
  CompileProofs.svmState_writeU32_eq_storeBytes CompileProofs.svmState_writeU64_eq_storeBytes
  writeU32_meta writeU64_meta SvmState.toMeta_ofMemMeta SvmState.mem_ofMemMeta

theorem evil_model_output (x : Input) :
    let result := evilModel x.ptr (SvmState.ofMemMeta x.initMem x.hostState)
    (⟨result.1, result.2.mem, result.2.toMeta⟩ : Output) = evilOutput x := by
  simp only [evilModel, evilOutput, CompileProofs.svmState_readU64_eq_loadBytes, SvmState.mem_ofMemMeta]
  repeat' split
  all_goals simp_all

theorem evil_correspondence : SourceCorrespondence evilEntry evilMono [] := by
  apply sourceCorrespondence_of_runEntry evilModel evil_run
  intro x
  simpa only [← evil_model_output] using evil_mono x
end

open LeanSVM LeanSVM.Compiler LeanSVM.Verify
open LowerObservation LowerProofs CompileProofs ProgramRefinement ProgramMachine
open ProgramCallRefinement ProgramEndToEnd ProgramBlockRefinement CertifiedAdmissibility

structure Point where
  f : Func
  fc : FuncCert
  depth : Nat
  saved : List (UInt64 × Nat × Nat)
  loc : Location
  ir : IRState
  env : Host

/-- Structural evaluator used only to enumerate a finite proof graph. -/
def fastStmts (p : Program) (call : Func → IRState → Host → IRProgOutcome Host) :
    List Stmt → IRState → Host → Option (IRState × Host)
  | [], ir, env => some (ir, env)
  | s :: ss, ir, env =>
    match s with
    | .syscall dst sym args =>
      match solanaSyscallSem.call sym (evalCallArgs ir args) ir.mem env with
      | none => none
      | some (rv, mem, env') => fastStmts p call ss (retState ir dst rv mem) env'
    | .call dst name args =>
      match findHelper? p.helpers.toList name with
      | none => none
      | some hf =>
        if args.size == hf.params.size then
          match call hf (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
              ir.rodataBase ir.rodataBytes) env with
          | .stuck => none
          | .halted rv mem env' => fastStmts p call ss (retState ir dst rv mem) env'
        else none
    | _ => match evalIRStmt s ir with
      | none => none
      | some ir' => fastStmts p call ss ir' env

def fastBlocks (p : Program) : Nat → Func → BlockId → IRState → Host → IRProgOutcome Host
  | 0, _, _, _, _ => .stuck
  | n + 1, f, bid, ir, env =>
    match findBlock? f.blocks.toList bid with
    | none => .stuck
    | some b =>
      match fastStmts p (fun hf st md => fastBlocks p n hf 0 st md) b.stmts.toList ir env with
      | none => .stuck
      | some (ir', env') =>
        match evalIRTerm b.term ir' with
        | .ret rv => .halted rv ir'.mem env'
        | .trap => .stuck
        | .jump tgt args =>
          match findBlock? f.blocks.toList tgt with
          | none => .stuck
          | some tb => if args.size == tb.params.size then
              fastBlocks p n f tgt (bindBlockParams tb.params args ir') env'
            else .stuck

theorem fastStmts_eq (p : Program) (n : Nat) (call : Func → IRState → Host → IRProgOutcome Host)
    (hc : ∀ f ir env, call f ir env = evalIRProgBlocks p solanaSyscallSem f n 0 ir env)
    (ss : List Stmt) (ir : IRState) (env : Host) :
    fastStmts p call ss ir env =
      evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem n ss ir env := by
  induction ss generalizing ir env with
  | nil => rw [fastStmts, evalIRProgStmts_nil]
  | cons s ss ih =>
    cases s
    all_goals simp only [fastStmts, evalIRProgStmts_cons_eq]
    all_goals try dsimp only [retState]
    all_goals first
      | rfl
      | solve | simp only [ih]
      | skip
    all_goals try rw [hc]
    all_goals try simp only [ih]
    all_goals repeat' split
    all_goals simp_all

theorem fastStmts_canonical (p : Program) (n : Nat) (ss : List Stmt) (ir : IRState) (env : Host) :
    fastStmts p (fun f st md => evalIRProgBlocks p solanaSyscallSem f n 0 st md) ss ir env =
      evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem n ss ir env :=
  fastStmts_eq p n _ (fun _ _ _ => rfl) ss ir env

theorem fastBlocks_eq (p : Program) (n : Nat) (f : Func) (bid : BlockId) (ir : IRState) (env : Host) :
    fastBlocks p n f bid ir env = evalIRProgBlocks p solanaSyscallSem f n bid ir env := by
  induction n generalizing f bid ir env with
  | zero => rw [fastBlocks, evalIRProgBlocks.eq_1]
  | succ n ih =>
    rw [fastBlocks, evalIRProgBlocks.eq_2]
    simp only [ih]
    simp only [fastStmts_canonical]
    repeat' split
    all_goals simp_all

theorem fastStmts_production (p : Program) (n : Nat) (ss : List Stmt) (ir : IRState) (env : Host) :
    fastStmts p (fun f st md => fastBlocks p n f 0 st md) ss ir env =
      evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem n ss ir env :=
  fastStmts_eq p n _ (fun f st md => fastBlocks_eq p n f 0 st md) ss ir env

def successors (p : Program) (hs : List FuncCert) (q : Point) : List Point :=
  match q.loc with
  | .block bid =>
    match findBlock? q.f.blocks.toList bid with
    | none => []
    | some b =>
      { q with loc := .stmts b.stmts.toList } ::
        match fastStmts p (fun hf st md => fastBlocks p 20 hf 0 st md) b.stmts.toList q.ir q.env with
        | none => []
        | some (ir, env) =>
          match evalIRTerm b.term ir with
          | .jump tgt args =>
            match findBlock? q.f.blocks.toList tgt with
            | none => []
            | some tb => [{ q with loc := .block tgt, ir := bindBlockParams tb.params args ir, env := env }]
          | _ => []
  | .stmts [] => []
  | .stmts (s :: ss) =>
    match s with
    | .call dst name args =>
      match findHelper? p.helpers.toList name with
      | none => []
      | some hf =>
        let start := initFuncIRState hf (args.toList.map q.ir.vregs) q.ir.mem (q.ir.stackPtr + 4096)
          q.ir.rodataBase q.ir.rodataBytes
        (hs.filter (fun fc => fc.func.name == hf.name)).map (fun fc =>
          ⟨hf, fc, q.depth + 1, (q.ir.stackPtr, fcBase q.fc, fcTotal q.fc) :: q.saved,
            .block 0, start, q.env⟩) ++
          match fastBlocks p 20 hf 0 start q.env with
          | .halted rv mem env => [{ q with loc := .stmts ss, ir := retState q.ir dst rv mem, env := env }]
          | _ => []
    | .syscall .. => []
    | _ => match evalIRStmt s q.ir with
      | none => []
      | some ir => [{ q with loc := .stmts ss, ir := ir }]

def Complete (p : Program) (q : Point) : Prop :=
  match q.loc with
  | .block bid => ∀ b, findBlock? q.f.blocks.toList bid = some b →
      ∃ ir env, evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem 20 b.stmts.toList q.ir q.env = some (ir, env)
  | .stmts (.call _ name args :: _) => ∀ hf, findHelper? p.helpers.toList name = some hf →
      ∃ rv mem env, evalIRProgBlocks p solanaSyscallSem hf 20 0
        (initFuncIRState hf (args.toList.map q.ir.vregs) q.ir.mem (q.ir.stackPtr + 4096)
          q.ir.rodataBase q.ir.rodataBytes) q.env = .halted rv mem env
  | .stmts (.syscall .. :: _) => False
  | _ => True

theorem block_unique {p f bid ir env n k rv mem env' rv' mem' env''}
    (h : evalIRProgBlocks p solanaSyscallSem f n bid ir env = .halted rv mem env')
    (h' : evalIRProgBlocks p solanaSyscallSem f k bid ir env = .halted rv' mem' env'') :
    rv = rv' ∧ mem = mem' ∧ env' = env'' := by
  have a := (evalIRProgBlocks_fuel_mono p solanaSyscallSem n (max n k) (Nat.le_max_left _ _)).1
    f bid ir env rv mem env' h
  have b := (evalIRProgBlocks_fuel_mono p solanaSyscallSem k (max n k) (Nat.le_max_right _ _)).1
    f bid ir env rv' mem' env'' h'
  cases a.symm.trans b
  exact ⟨rfl, rfl, rfl⟩

theorem stmts_unique {p ss ir env n k ir' env' ir'' env''}
    (h : evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem n ss ir env = some (ir', env'))
    (h' : evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem k ss ir env = some (ir'', env'')) :
    ir' = ir'' ∧ env' = env'' := by
  have a := (evalIRProgBlocks_fuel_mono p solanaSyscallSem n (max n k) (Nat.le_max_left _ _)).2
    ss ir env ir' env' h
  have b := (evalIRProgBlocks_fuel_mono p solanaSyscallSem k (max n k) (Nat.le_max_right _ _)).2
    ss ir env ir'' env'' h'
  exact Prod.mk.inj (Option.some.inj (a.symm.trans b))

theorem covered {p ec hs x} (points : List Point)
    (hentry : (⟨p.entry, ec, 0, [], .block 0,
      initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata, x.hostState⟩ : Point) ∈ points)
    (hc : ∀ q ∈ points, Complete p q)
    (hn : ∀ q ∈ points, ∀ r ∈ successors p hs q, r ∈ points)
    {f fc d saved loc ir env} (hr : Reach p ec hs x f fc d saved loc ir env) :
    (⟨f, fc, d, saved, loc, ir, env⟩ : Point) ∈ points := by
  induction hr with
  | entry => exact hentry
  | body hr hb ih =>
    apply hn _ ih
    simp only [successors, hb, List.mem_cons]
    exact Or.inl trivial
  | plain hr he ih =>
    apply hn _ ih
    rename_i f fc d saved s ss ir env ir'
    cases s
    all_goals try (solve | cases he)
    all_goals simp only [successors, he, List.mem_cons, List.not_mem_nil, or_false]
  | syscall hr he ih => exact False.elim (hc _ ih)
  | callee hr hf ha hmem hname ih =>
    apply hn _ ih
    simp only [successors, hf, List.mem_append, List.mem_map, List.mem_filter]
    exact Or.inl ⟨_, ⟨hmem, beq_iff_eq.mpr hname⟩, rfl⟩
  | resume hr hf ha he ih =>
    obtain ⟨rv, mem, env, hb⟩ := hc _ ih _ hf
    obtain ⟨rfl, rfl, rfl⟩ := block_unique he hb
    apply hn _ ih
    simp only [successors, hf, fastBlocks_eq, hb, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inr trivial
  | jump hr hb he hj ht ha ih =>
    obtain ⟨ir, env, hb'⟩ := hc _ ih _ hb
    obtain ⟨rfl, rfl⟩ := stmts_unique he hb'
    apply hn _ ih
    simp only [successors, hb, fastBlocks_eq, fastStmts_canonical, hb', hj, ht, List.mem_cons,
      List.not_mem_nil, or_false]
    exact Or.inr trivial

open LeanSVM LeanSVM.Compiler LeanSVM.Verify
open LowerObservation LowerProofs CompileProofs ProgramRefinement ProgramMachine
open ProgramEndToEnd ProgramBlockRefinement ProgramCallRefinement CertifiedAdmissibility CertifiedEmission
open Examples.StrictFallibleReplay


def runtimeInput : Input where
  ptr := ACC_MEM_LO + 256
  initMem := fun _ => 0
  initStackSp := 0x200001000
  hostState := {}

def rootPoint (r : CertifiedCompileResult) : Point :=
  ⟨r.optProg.entry, r.entryCert, 0, [], .block 0,
    initFuncIRState r.optProg.entry [runtimeInput.ptr] runtimeInput.initMem runtimeInput.initStackSp
      runtimeInput.rodataBase r.optProg.rodata, runtimeInput.hostState⟩

def Numeric (q : Point) : Prop :=
  q.ir.stackPtr = runtimeInput.initStackSp + 4096 * UInt64.ofNat q.depth ∧
  q.depth < ProgramMachine.maxCallDepth ∧ runtimeInput.initStackSp.toNat + 4096 * q.depth < 2 ^ 64 ∧
  STACK_MEM_LO.toNat + fcTotal q.fc ≤ q.ir.stackPtr.toNat ∧
  q.ir.stackPtr.toNat ≤ STACK_MEM_HI.toNat ∧ fcBase q.fc = fcTotal q.fc

instance (q : Point) : Decidable (Numeric q) := by
  unfold Numeric
  infer_instance

def Access (q : Point) : Prop :=
  match q.loc with
  | .stmts (s :: _) => stmtMemDisjointFromSpills (fun _ => False) q.ir s
  | _ => True

theorem spill_empty {sp base total a} (h : base = total) (ha : inFrameSpill sp base total a) : False := by
  obtain ⟨off, k, hl, hu, _, _⟩ := ha
  rw [h] at hu
  omega

theorem runtime_of_graph (r : CertifiedCompileResult) (points : List Point)
    (he : rootPoint r ∈ points)
    (hc : ∀ q ∈ points, Complete r.optProg q)
    (hn : ∀ q ∈ points, ∀ s ∈ successors r.optProg r.helperCerts q, s ∈ points)
    (hg : ∀ q ∈ points, Numeric q)
    (ha : ∀ q ∈ points, Access q)
    (hro : r.optProg.rodata = ByteArray.empty) :
    RuntimeAdmissibility r.optProg r.entryCert r.helperCerts runtimeInput := by
  have hr := @covered r.optProg r.entryCert r.helperCerts runtimeInput points he hc hn
  constructor
  · decide
  · have hi := hg _ he
    simpa only [rootPoint, initFuncIRState, bindParallelVals_stackPtr] using hi.2.2.2.1
  · decide
  · decide
  · decide
  · intro _ _ h
    exact h
  · rw [hro]
    intro i hi
    change i < 0 at hi
    omega
  · intro f fc d saved loc ir env hreach
    have hq := hg _ (hr hreach)
    exact ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1,
      fun _ h => False.elim (spill_empty hq.2.2.2.2.2 h),
      fun _ _ _ h => False.elim (spill_empty hq.2.2.2.2.2 h)⟩
  · intro f fc d saved s ss ir env hreach
    exact ha _ (hr hreach)
  · intro f fc d saved dst sym args ss ir env hreach
    exact False.elim (hc _ (hr hreach))

def packedPoint0 : Point := rootPoint packedStrict

def packedPoint1 : Point :=
  (successors packedStrict.optProg packedStrict.helperCerts packedPoint0).getD 0 packedPoint0

def packedPoint2 : Point :=
  (successors packedStrict.optProg packedStrict.helperCerts packedPoint1).getD 0 packedPoint1

def packedPoint3 : Point :=
  (successors packedStrict.optProg packedStrict.helperCerts packedPoint2).getD 0 packedPoint2

def packedPoint4 : Point :=
  (successors packedStrict.optProg packedStrict.helperCerts packedPoint3).getD 0 packedPoint3

def packedPoint5 : Point :=
  (successors packedStrict.optProg packedStrict.helperCerts packedPoint4).getD 0 packedPoint4

def packedPoint6 : Point :=
  (successors packedStrict.optProg packedStrict.helperCerts packedPoint5).getD 0 packedPoint5

def packedPoint7 : Point :=
  (successors packedStrict.optProg packedStrict.helperCerts packedPoint6).getD 0 packedPoint6

def packedPoint8 : Point :=
  (successors packedStrict.optProg packedStrict.helperCerts packedPoint7).getD 0 packedPoint7

def packedPoint9 : Point :=
  (successors packedStrict.optProg packedStrict.helperCerts packedPoint8).getD 0 packedPoint8

def packedPoint10 : Point :=
  (successors packedStrict.optProg packedStrict.helperCerts packedPoint9).getD 0 packedPoint9

def packedPoint11 : Point :=
  (successors packedStrict.optProg packedStrict.helperCerts packedPoint10).getD 0 packedPoint10

def packedPoint12 : Point :=
  (successors packedStrict.optProg packedStrict.helperCerts packedPoint11).getD 0 packedPoint11

def packedPoint13 : Point :=
  (successors packedStrict.optProg packedStrict.helperCerts packedPoint12).getD 0 packedPoint12

def packedPoint14 : Point :=
  (successors packedStrict.optProg packedStrict.helperCerts packedPoint13).getD 0 packedPoint13

def packedPoint15 : Point :=
  (successors packedStrict.optProg packedStrict.helperCerts packedPoint5).getD 1 packedPoint5

def packedPoint16 : Point :=
  (successors packedStrict.optProg packedStrict.helperCerts packedPoint15).getD 0 packedPoint15

def packedPoint17 : Point :=
  (successors packedStrict.optProg packedStrict.helperCerts packedPoint16).getD 0 packedPoint16

def packedPoints : List Point := [
  packedPoint0,
  packedPoint1,
  packedPoint2,
  packedPoint3,
  packedPoint4,
  packedPoint5,
  packedPoint6,
  packedPoint7,
  packedPoint8,
  packedPoint9,
  packedPoint10,
  packedPoint11,
  packedPoint12,
  packedPoint13,
  packedPoint14,
  packedPoint15,
  packedPoint16,
  packedPoint17]

def falliblePoint0 : Point := rootPoint packedFallibleStrict

def falliblePoint1 : Point :=
  (successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint0).getD 0 falliblePoint0

def falliblePoint2 : Point :=
  (successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint1).getD 0 falliblePoint1

def falliblePoint3 : Point :=
  (successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint2).getD 0 falliblePoint2

def falliblePoint4 : Point :=
  (successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint3).getD 0 falliblePoint3

def falliblePoint5 : Point :=
  (successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint4).getD 0 falliblePoint4

def falliblePoint6 : Point :=
  (successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint5).getD 0 falliblePoint5

def falliblePoint7 : Point :=
  (successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint6).getD 0 falliblePoint6

def falliblePoint8 : Point :=
  (successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint7).getD 0 falliblePoint7

def falliblePoint9 : Point :=
  (successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint8).getD 0 falliblePoint8

def falliblePoint10 : Point :=
  (successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint6).getD 1 falliblePoint6

def falliblePoint11 : Point :=
  (successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint10).getD 0 falliblePoint10

def falliblePoint12 : Point :=
  (successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint11).getD 0 falliblePoint11

def falliblePoint13 : Point :=
  (successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint12).getD 0 falliblePoint12

def falliblePoint14 : Point :=
  (successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint13).getD 0 falliblePoint13

def falliblePoint15 : Point :=
  (successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint14).getD 0 falliblePoint14

def falliblePoint16 : Point :=
  (successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint15).getD 0 falliblePoint15

def falliblePoint17 : Point :=
  (successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint16).getD 0 falliblePoint16

def falliblePoint18 : Point :=
  (successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint17).getD 0 falliblePoint17

def falliblePoint19 : Point :=
  (successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint5).getD 1 falliblePoint5

def falliblePoint20 : Point :=
  (successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint0).getD 1 falliblePoint0

def falliblePoint21 : Point :=
  (successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint20).getD 0 falliblePoint20

def falliblePoint22 : Point :=
  (successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint21).getD 0 falliblePoint21

def falliblePoint23 : Point :=
  (successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint22).getD 0 falliblePoint22

def falliblePoint24 : Point :=
  (successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint23).getD 0 falliblePoint23

def falliblePoints : List Point := [
  falliblePoint0,
  falliblePoint1,
  falliblePoint2,
  falliblePoint3,
  falliblePoint4,
  falliblePoint5,
  falliblePoint6,
  falliblePoint7,
  falliblePoint8,
  falliblePoint9,
  falliblePoint10,
  falliblePoint11,
  falliblePoint12,
  falliblePoint13,
  falliblePoint14,
  falliblePoint15,
  falliblePoint16,
  falliblePoint17,
  falliblePoint18,
  falliblePoint19,
  falliblePoint20,
  falliblePoint21,
  falliblePoint22,
  falliblePoint23,
  falliblePoint24]

def evilPoint0 : Point := rootPoint evilStrict

def evilPoint1 : Point :=
  (successors evilStrict.optProg evilStrict.helperCerts evilPoint0).getD 0 evilPoint0

def evilPoint2 : Point :=
  (successors evilStrict.optProg evilStrict.helperCerts evilPoint1).getD 0 evilPoint1

def evilPoint3 : Point :=
  (successors evilStrict.optProg evilStrict.helperCerts evilPoint2).getD 0 evilPoint2

def evilPoint4 : Point :=
  (successors evilStrict.optProg evilStrict.helperCerts evilPoint3).getD 0 evilPoint3

def evilPoint5 : Point :=
  (successors evilStrict.optProg evilStrict.helperCerts evilPoint4).getD 0 evilPoint4

def evilPoint6 : Point :=
  (successors evilStrict.optProg evilStrict.helperCerts evilPoint5).getD 0 evilPoint5

def evilPoint7 : Point :=
  (successors evilStrict.optProg evilStrict.helperCerts evilPoint6).getD 0 evilPoint6

def evilPoint8 : Point :=
  (successors evilStrict.optProg evilStrict.helperCerts evilPoint7).getD 0 evilPoint7

def evilPoint9 : Point :=
  (successors evilStrict.optProg evilStrict.helperCerts evilPoint4).getD 1 evilPoint4

def evilPoint10 : Point :=
  (successors evilStrict.optProg evilStrict.helperCerts evilPoint9).getD 0 evilPoint9

def evilPoint11 : Point :=
  (successors evilStrict.optProg evilStrict.helperCerts evilPoint10).getD 0 evilPoint10

def evilPoint12 : Point :=
  (successors evilStrict.optProg evilStrict.helperCerts evilPoint11).getD 0 evilPoint11

def evilPoint13 : Point :=
  (successors evilStrict.optProg evilStrict.helperCerts evilPoint12).getD 0 evilPoint12

def evilPoint14 : Point :=
  (successors evilStrict.optProg evilStrict.helperCerts evilPoint3).getD 1 evilPoint3

def evilPoint15 : Point :=
  (successors evilStrict.optProg evilStrict.helperCerts evilPoint0).getD 1 evilPoint0

def evilPoint16 : Point :=
  (successors evilStrict.optProg evilStrict.helperCerts evilPoint15).getD 0 evilPoint15

def evilPoint17 : Point :=
  (successors evilStrict.optProg evilStrict.helperCerts evilPoint16).getD 0 evilPoint16

def evilPoint18 : Point :=
  (successors evilStrict.optProg evilStrict.helperCerts evilPoint15).getD 1 evilPoint15

def evilPoint19 : Point :=
  (successors evilStrict.optProg evilStrict.helperCerts evilPoint18).getD 0 evilPoint18

def evilPoint20 : Point :=
  (successors evilStrict.optProg evilStrict.helperCerts evilPoint18).getD 1 evilPoint18

def evilPoint21 : Point :=
  (successors evilStrict.optProg evilStrict.helperCerts evilPoint20).getD 0 evilPoint20

def evilPoints : List Point := [
  evilPoint0,
  evilPoint1,
  evilPoint2,
  evilPoint3,
  evilPoint4,
  evilPoint5,
  evilPoint6,
  evilPoint7,
  evilPoint8,
  evilPoint9,
  evilPoint10,
  evilPoint11,
  evilPoint12,
  evilPoint13,
  evilPoint14,
  evilPoint15,
  evilPoint16,
  evilPoint17,
  evilPoint18,
  evilPoint19,
  evilPoint20,
  evilPoint21]

macro "graph_member" : tactic => `(tactic| (
  try unfold packedPoints
  try unfold falliblePoints
  try unfold evilPoints
  repeat first
    | exact List.mem_cons_self
    | apply List.mem_cons_of_mem))

macro "graph_complete" : tactic => `(tactic|
  first
    | exact True.intro
    | intro b hb
      have hb' : b = _ := Option.some.inj hb.symm
      subst b
      rw [← fastStmts_production]
      exact ⟨_, _, rfl⟩
    | intro f hf
      have hf' : f = _ := Option.some.inj hf.symm
      subst f
      rw [← fastBlocks_eq]
      exact ⟨_, _, _, rfl⟩)

macro "graph_closed0" : tactic => `(tactic| (
  intro q h
  cases h))

macro "graph_closed1" : tactic => `(tactic| (
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  subst q
  graph_member))

macro "graph_closed2" : tactic => `(tactic| (
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  all_goals subst q
  all_goals graph_member))

macro "all_graph_points " t:tacticSeq : tactic => `(tactic|
  repeat first
    | exact fun _ h => False.elim (List.not_mem_nil h)
    | rw [List.forall_mem_cons]
      refine ⟨by checked_step $t, ?_⟩)

theorem packedPoint0_closed : ∀ q ∈ successors packedStrict.optProg packedStrict.helperCerts packedPoint0,
    q ∈ packedPoints := by
  rw [show successors packedStrict.optProg packedStrict.helperCerts packedPoint0 =
    [packedPoint1] from rfl]
  graph_closed1

theorem packedPoint1_closed : ∀ q ∈ successors packedStrict.optProg packedStrict.helperCerts packedPoint1,
    q ∈ packedPoints := by
  rw [show successors packedStrict.optProg packedStrict.helperCerts packedPoint1 =
    [packedPoint2] from rfl]
  graph_closed1

theorem packedPoint2_closed : ∀ q ∈ successors packedStrict.optProg packedStrict.helperCerts packedPoint2,
    q ∈ packedPoints := by
  rw [show successors packedStrict.optProg packedStrict.helperCerts packedPoint2 =
    [packedPoint3] from rfl]
  graph_closed1

theorem packedPoint3_closed : ∀ q ∈ successors packedStrict.optProg packedStrict.helperCerts packedPoint3,
    q ∈ packedPoints := by
  rw [show successors packedStrict.optProg packedStrict.helperCerts packedPoint3 =
    [packedPoint4] from rfl]
  graph_closed1

theorem packedPoint4_closed : ∀ q ∈ successors packedStrict.optProg packedStrict.helperCerts packedPoint4,
    q ∈ packedPoints := by
  rw [show successors packedStrict.optProg packedStrict.helperCerts packedPoint4 =
    [packedPoint5] from rfl]
  graph_closed1

theorem packedPoint5_closed : ∀ q ∈ successors packedStrict.optProg packedStrict.helperCerts packedPoint5,
    q ∈ packedPoints := by
  rw [show successors packedStrict.optProg packedStrict.helperCerts packedPoint5 =
    [packedPoint6, packedPoint15] from rfl]
  graph_closed2

theorem packedPoint6_closed : ∀ q ∈ successors packedStrict.optProg packedStrict.helperCerts packedPoint6,
    q ∈ packedPoints := by
  rw [show successors packedStrict.optProg packedStrict.helperCerts packedPoint6 =
    [packedPoint7] from rfl]
  graph_closed1

theorem packedPoint7_closed : ∀ q ∈ successors packedStrict.optProg packedStrict.helperCerts packedPoint7,
    q ∈ packedPoints := by
  rw [show successors packedStrict.optProg packedStrict.helperCerts packedPoint7 =
    [packedPoint8] from rfl]
  graph_closed1

theorem packedPoint8_closed : ∀ q ∈ successors packedStrict.optProg packedStrict.helperCerts packedPoint8,
    q ∈ packedPoints := by
  rw [show successors packedStrict.optProg packedStrict.helperCerts packedPoint8 =
    [packedPoint9] from rfl]
  graph_closed1

theorem packedPoint9_closed : ∀ q ∈ successors packedStrict.optProg packedStrict.helperCerts packedPoint9,
    q ∈ packedPoints := by
  rw [show successors packedStrict.optProg packedStrict.helperCerts packedPoint9 =
    [packedPoint10] from rfl]
  graph_closed1

theorem packedPoint10_closed : ∀ q ∈ successors packedStrict.optProg packedStrict.helperCerts packedPoint10,
    q ∈ packedPoints := by
  rw [show successors packedStrict.optProg packedStrict.helperCerts packedPoint10 =
    [packedPoint11] from rfl]
  graph_closed1

theorem packedPoint11_closed : ∀ q ∈ successors packedStrict.optProg packedStrict.helperCerts packedPoint11,
    q ∈ packedPoints := by
  rw [show successors packedStrict.optProg packedStrict.helperCerts packedPoint11 =
    [packedPoint12] from rfl]
  graph_closed1

theorem packedPoint12_closed : ∀ q ∈ successors packedStrict.optProg packedStrict.helperCerts packedPoint12,
    q ∈ packedPoints := by
  rw [show successors packedStrict.optProg packedStrict.helperCerts packedPoint12 =
    [packedPoint13] from rfl]
  graph_closed1

theorem packedPoint13_closed : ∀ q ∈ successors packedStrict.optProg packedStrict.helperCerts packedPoint13,
    q ∈ packedPoints := by
  rw [show successors packedStrict.optProg packedStrict.helperCerts packedPoint13 =
    [packedPoint14] from rfl]
  graph_closed1

theorem packedPoint14_closed : ∀ q ∈ successors packedStrict.optProg packedStrict.helperCerts packedPoint14,
    q ∈ packedPoints := by
  rw [show successors packedStrict.optProg packedStrict.helperCerts packedPoint14 =
    [] from rfl]
  graph_closed0

theorem packedPoint15_closed : ∀ q ∈ successors packedStrict.optProg packedStrict.helperCerts packedPoint15,
    q ∈ packedPoints := by
  rw [show successors packedStrict.optProg packedStrict.helperCerts packedPoint15 =
    [packedPoint16] from rfl]
  graph_closed1

theorem packedPoint16_closed : ∀ q ∈ successors packedStrict.optProg packedStrict.helperCerts packedPoint16,
    q ∈ packedPoints := by
  rw [show successors packedStrict.optProg packedStrict.helperCerts packedPoint16 =
    [packedPoint17] from rfl]
  graph_closed1

theorem packedPoint17_closed : ∀ q ∈ successors packedStrict.optProg packedStrict.helperCerts packedPoint17,
    q ∈ packedPoints := by
  rw [show successors packedStrict.optProg packedStrict.helperCerts packedPoint17 =
    [] from rfl]
  graph_closed0

theorem falliblePoint0_closed : ∀ q ∈ successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts
  falliblePoint0,
    q ∈ falliblePoints := by
  rw [show successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint0 =
    [falliblePoint1, falliblePoint20] from rfl]
  graph_closed2

theorem falliblePoint1_closed : ∀ q ∈ successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts
  falliblePoint1,
    q ∈ falliblePoints := by
  rw [show successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint1 =
    [falliblePoint2] from rfl]
  graph_closed1

theorem falliblePoint2_closed : ∀ q ∈ successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts
  falliblePoint2,
    q ∈ falliblePoints := by
  rw [show successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint2 =
    [falliblePoint3] from rfl]
  graph_closed1

theorem falliblePoint3_closed : ∀ q ∈ successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts
  falliblePoint3,
    q ∈ falliblePoints := by
  rw [show successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint3 =
    [falliblePoint4] from rfl]
  graph_closed1

theorem falliblePoint4_closed : ∀ q ∈ successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts
  falliblePoint4,
    q ∈ falliblePoints := by
  rw [show successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint4 =
    [falliblePoint5] from rfl]
  graph_closed1

theorem falliblePoint5_closed : ∀ q ∈ successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts
  falliblePoint5,
    q ∈ falliblePoints := by
  rw [show successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint5 =
    [falliblePoint6, falliblePoint19] from rfl]
  graph_closed2

theorem falliblePoint6_closed : ∀ q ∈ successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts
  falliblePoint6,
    q ∈ falliblePoints := by
  rw [show successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint6 =
    [falliblePoint7, falliblePoint10] from rfl]
  graph_closed2

theorem falliblePoint7_closed : ∀ q ∈ successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts
  falliblePoint7,
    q ∈ falliblePoints := by
  rw [show successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint7 =
    [falliblePoint8] from rfl]
  graph_closed1

theorem falliblePoint8_closed : ∀ q ∈ successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts
  falliblePoint8,
    q ∈ falliblePoints := by
  rw [show successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint8 =
    [falliblePoint9] from rfl]
  graph_closed1

theorem falliblePoint9_closed : ∀ q ∈ successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts
  falliblePoint9,
    q ∈ falliblePoints := by
  rw [show successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint9 =
    [] from rfl]
  graph_closed0

theorem falliblePoint10_closed : ∀ q ∈ successors packedFallibleStrict.optProg
  packedFallibleStrict.helperCerts falliblePoint10,
    q ∈ falliblePoints := by
  rw [show successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint10 =
    [falliblePoint11] from rfl]
  graph_closed1

theorem falliblePoint11_closed : ∀ q ∈ successors packedFallibleStrict.optProg
  packedFallibleStrict.helperCerts falliblePoint11,
    q ∈ falliblePoints := by
  rw [show successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint11 =
    [falliblePoint12] from rfl]
  graph_closed1

theorem falliblePoint12_closed : ∀ q ∈ successors packedFallibleStrict.optProg
  packedFallibleStrict.helperCerts falliblePoint12,
    q ∈ falliblePoints := by
  rw [show successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint12 =
    [falliblePoint13] from rfl]
  graph_closed1

theorem falliblePoint13_closed : ∀ q ∈ successors packedFallibleStrict.optProg
  packedFallibleStrict.helperCerts falliblePoint13,
    q ∈ falliblePoints := by
  rw [show successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint13 =
    [falliblePoint14] from rfl]
  graph_closed1

theorem falliblePoint14_closed : ∀ q ∈ successors packedFallibleStrict.optProg
  packedFallibleStrict.helperCerts falliblePoint14,
    q ∈ falliblePoints := by
  rw [show successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint14 =
    [falliblePoint15] from rfl]
  graph_closed1

theorem falliblePoint15_closed : ∀ q ∈ successors packedFallibleStrict.optProg
  packedFallibleStrict.helperCerts falliblePoint15,
    q ∈ falliblePoints := by
  rw [show successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint15 =
    [falliblePoint16] from rfl]
  graph_closed1

theorem falliblePoint16_closed : ∀ q ∈ successors packedFallibleStrict.optProg
  packedFallibleStrict.helperCerts falliblePoint16,
    q ∈ falliblePoints := by
  rw [show successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint16 =
    [falliblePoint17] from rfl]
  graph_closed1

theorem falliblePoint17_closed : ∀ q ∈ successors packedFallibleStrict.optProg
  packedFallibleStrict.helperCerts falliblePoint17,
    q ∈ falliblePoints := by
  rw [show successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint17 =
    [falliblePoint18] from rfl]
  graph_closed1

theorem falliblePoint18_closed : ∀ q ∈ successors packedFallibleStrict.optProg
  packedFallibleStrict.helperCerts falliblePoint18,
    q ∈ falliblePoints := by
  rw [show successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint18 =
    [] from rfl]
  graph_closed0

theorem falliblePoint19_closed : ∀ q ∈ successors packedFallibleStrict.optProg
  packedFallibleStrict.helperCerts falliblePoint19,
    q ∈ falliblePoints := by
  rw [show successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint19 =
    [] from rfl]
  graph_closed0

theorem falliblePoint20_closed : ∀ q ∈ successors packedFallibleStrict.optProg
  packedFallibleStrict.helperCerts falliblePoint20,
    q ∈ falliblePoints := by
  rw [show successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint20 =
    [falliblePoint21] from rfl]
  graph_closed1

theorem falliblePoint21_closed : ∀ q ∈ successors packedFallibleStrict.optProg
  packedFallibleStrict.helperCerts falliblePoint21,
    q ∈ falliblePoints := by
  rw [show successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint21 =
    [falliblePoint22] from rfl]
  graph_closed1

theorem falliblePoint22_closed : ∀ q ∈ successors packedFallibleStrict.optProg
  packedFallibleStrict.helperCerts falliblePoint22,
    q ∈ falliblePoints := by
  rw [show successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint22 =
    [falliblePoint23] from rfl]
  graph_closed1

theorem falliblePoint23_closed : ∀ q ∈ successors packedFallibleStrict.optProg
  packedFallibleStrict.helperCerts falliblePoint23,
    q ∈ falliblePoints := by
  rw [show successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint23 =
    [falliblePoint24] from rfl]
  graph_closed1

theorem falliblePoint24_closed : ∀ q ∈ successors packedFallibleStrict.optProg
  packedFallibleStrict.helperCerts falliblePoint24,
    q ∈ falliblePoints := by
  rw [show successors packedFallibleStrict.optProg packedFallibleStrict.helperCerts falliblePoint24 =
    [] from rfl]
  graph_closed0

theorem evilPoint0_closed : ∀ q ∈ successors evilStrict.optProg evilStrict.helperCerts evilPoint0,
    q ∈ evilPoints := by
  rw [show successors evilStrict.optProg evilStrict.helperCerts evilPoint0 =
    [evilPoint1, evilPoint15] from rfl]
  graph_closed2

theorem evilPoint1_closed : ∀ q ∈ successors evilStrict.optProg evilStrict.helperCerts evilPoint1,
    q ∈ evilPoints := by
  rw [show successors evilStrict.optProg evilStrict.helperCerts evilPoint1 =
    [evilPoint2] from rfl]
  graph_closed1

theorem evilPoint2_closed : ∀ q ∈ successors evilStrict.optProg evilStrict.helperCerts evilPoint2,
    q ∈ evilPoints := by
  rw [show successors evilStrict.optProg evilStrict.helperCerts evilPoint2 =
    [evilPoint3] from rfl]
  graph_closed1

theorem evilPoint3_closed : ∀ q ∈ successors evilStrict.optProg evilStrict.helperCerts evilPoint3,
    q ∈ evilPoints := by
  rw [show successors evilStrict.optProg evilStrict.helperCerts evilPoint3 =
    [evilPoint4, evilPoint14] from rfl]
  graph_closed2

theorem evilPoint4_closed : ∀ q ∈ successors evilStrict.optProg evilStrict.helperCerts evilPoint4,
    q ∈ evilPoints := by
  rw [show successors evilStrict.optProg evilStrict.helperCerts evilPoint4 =
    [evilPoint5, evilPoint9] from rfl]
  graph_closed2

theorem evilPoint5_closed : ∀ q ∈ successors evilStrict.optProg evilStrict.helperCerts evilPoint5,
    q ∈ evilPoints := by
  rw [show successors evilStrict.optProg evilStrict.helperCerts evilPoint5 =
    [evilPoint6] from rfl]
  graph_closed1

theorem evilPoint6_closed : ∀ q ∈ successors evilStrict.optProg evilStrict.helperCerts evilPoint6,
    q ∈ evilPoints := by
  rw [show successors evilStrict.optProg evilStrict.helperCerts evilPoint6 =
    [evilPoint7] from rfl]
  graph_closed1

theorem evilPoint7_closed : ∀ q ∈ successors evilStrict.optProg evilStrict.helperCerts evilPoint7,
    q ∈ evilPoints := by
  rw [show successors evilStrict.optProg evilStrict.helperCerts evilPoint7 =
    [evilPoint8] from rfl]
  graph_closed1

theorem evilPoint8_closed : ∀ q ∈ successors evilStrict.optProg evilStrict.helperCerts evilPoint8,
    q ∈ evilPoints := by
  rw [show successors evilStrict.optProg evilStrict.helperCerts evilPoint8 =
    [] from rfl]
  graph_closed0

theorem evilPoint9_closed : ∀ q ∈ successors evilStrict.optProg evilStrict.helperCerts evilPoint9,
    q ∈ evilPoints := by
  rw [show successors evilStrict.optProg evilStrict.helperCerts evilPoint9 =
    [evilPoint10] from rfl]
  graph_closed1

theorem evilPoint10_closed : ∀ q ∈ successors evilStrict.optProg evilStrict.helperCerts evilPoint10,
    q ∈ evilPoints := by
  rw [show successors evilStrict.optProg evilStrict.helperCerts evilPoint10 =
    [evilPoint11] from rfl]
  graph_closed1

theorem evilPoint11_closed : ∀ q ∈ successors evilStrict.optProg evilStrict.helperCerts evilPoint11,
    q ∈ evilPoints := by
  rw [show successors evilStrict.optProg evilStrict.helperCerts evilPoint11 =
    [evilPoint12] from rfl]
  graph_closed1

theorem evilPoint12_closed : ∀ q ∈ successors evilStrict.optProg evilStrict.helperCerts evilPoint12,
    q ∈ evilPoints := by
  rw [show successors evilStrict.optProg evilStrict.helperCerts evilPoint12 =
    [evilPoint13] from rfl]
  graph_closed1

theorem evilPoint13_closed : ∀ q ∈ successors evilStrict.optProg evilStrict.helperCerts evilPoint13,
    q ∈ evilPoints := by
  rw [show successors evilStrict.optProg evilStrict.helperCerts evilPoint13 =
    [] from rfl]
  graph_closed0

theorem evilPoint14_closed : ∀ q ∈ successors evilStrict.optProg evilStrict.helperCerts evilPoint14,
    q ∈ evilPoints := by
  rw [show successors evilStrict.optProg evilStrict.helperCerts evilPoint14 =
    [] from rfl]
  graph_closed0

theorem evilPoint15_closed : ∀ q ∈ successors evilStrict.optProg evilStrict.helperCerts evilPoint15,
    q ∈ evilPoints := by
  rw [show successors evilStrict.optProg evilStrict.helperCerts evilPoint15 =
    [evilPoint16, evilPoint18] from rfl]
  graph_closed2

theorem evilPoint16_closed : ∀ q ∈ successors evilStrict.optProg evilStrict.helperCerts evilPoint16,
    q ∈ evilPoints := by
  rw [show successors evilStrict.optProg evilStrict.helperCerts evilPoint16 =
    [evilPoint17] from rfl]
  graph_closed1

theorem evilPoint17_closed : ∀ q ∈ successors evilStrict.optProg evilStrict.helperCerts evilPoint17,
    q ∈ evilPoints := by
  rw [show successors evilStrict.optProg evilStrict.helperCerts evilPoint17 =
    [] from rfl]
  graph_closed0

theorem evilPoint18_closed : ∀ q ∈ successors evilStrict.optProg evilStrict.helperCerts evilPoint18,
    q ∈ evilPoints := by
  rw [show successors evilStrict.optProg evilStrict.helperCerts evilPoint18 =
    [evilPoint19, evilPoint20] from rfl]
  graph_closed2

theorem evilPoint19_closed : ∀ q ∈ successors evilStrict.optProg evilStrict.helperCerts evilPoint19,
    q ∈ evilPoints := by
  rw [show successors evilStrict.optProg evilStrict.helperCerts evilPoint19 =
    [] from rfl]
  graph_closed0

theorem evilPoint20_closed : ∀ q ∈ successors evilStrict.optProg evilStrict.helperCerts evilPoint20,
    q ∈ evilPoints := by
  rw [show successors evilStrict.optProg evilStrict.helperCerts evilPoint20 =
    [evilPoint21] from rfl]
  graph_closed1

theorem evilPoint21_closed : ∀ q ∈ successors evilStrict.optProg evilStrict.helperCerts evilPoint21,
    q ∈ evilPoints := by
  rw [show successors evilStrict.optProg evilStrict.helperCerts evilPoint21 =
    [] from rfl]
  graph_closed0

theorem packed_runtime :
    RuntimeAdmissibility packedStrict.optProg packedStrict.entryCert packedStrict.helperCerts runtimeInput := by
  apply runtime_of_graph packedStrict packedPoints
  · exact List.mem_cons_self
  · unfold packedPoints
    all_graph_points graph_complete
  · unfold packedPoints
    all_graph_points first
      | exact packedPoint0_closed
      | exact packedPoint1_closed
      | exact packedPoint2_closed
      | exact packedPoint3_closed
      | exact packedPoint4_closed
      | exact packedPoint5_closed
      | exact packedPoint6_closed
      | exact packedPoint7_closed
      | exact packedPoint8_closed
      | exact packedPoint9_closed
      | exact packedPoint10_closed
      | exact packedPoint11_closed
      | exact packedPoint12_closed
      | exact packedPoint13_closed
      | exact packedPoint14_closed
      | exact packedPoint15_closed
      | exact packedPoint16_closed
      | exact packedPoint17_closed
  · unfold packedPoints
    all_graph_points decide +kernel
  · unfold packedPoints
    all_graph_points first
      | exact True.intro
      | exact fun _ _ h => h
  · rfl

theorem fallible_runtime :
    RuntimeAdmissibility packedFallibleStrict.optProg packedFallibleStrict.entryCert
      packedFallibleStrict.helperCerts runtimeInput := by
  apply runtime_of_graph packedFallibleStrict falliblePoints
  · exact List.mem_cons_self
  · unfold falliblePoints
    all_graph_points graph_complete
  · unfold falliblePoints
    all_graph_points first
      | exact falliblePoint0_closed
      | exact falliblePoint1_closed
      | exact falliblePoint2_closed
      | exact falliblePoint3_closed
      | exact falliblePoint4_closed
      | exact falliblePoint5_closed
      | exact falliblePoint6_closed
      | exact falliblePoint7_closed
      | exact falliblePoint8_closed
      | exact falliblePoint9_closed
      | exact falliblePoint10_closed
      | exact falliblePoint11_closed
      | exact falliblePoint12_closed
      | exact falliblePoint13_closed
      | exact falliblePoint14_closed
      | exact falliblePoint15_closed
      | exact falliblePoint16_closed
      | exact falliblePoint17_closed
      | exact falliblePoint18_closed
      | exact falliblePoint19_closed
      | exact falliblePoint20_closed
      | exact falliblePoint21_closed
      | exact falliblePoint22_closed
      | exact falliblePoint23_closed
      | exact falliblePoint24_closed
  · unfold falliblePoints
    all_graph_points decide +kernel
  · unfold falliblePoints
    all_graph_points first
      | exact True.intro
      | exact fun _ _ h => h
  · rfl

theorem evil_runtime :
    RuntimeAdmissibility evilStrict.optProg evilStrict.entryCert evilStrict.helperCerts runtimeInput := by
  apply runtime_of_graph evilStrict evilPoints
  · exact List.mem_cons_self
  · unfold evilPoints
    all_graph_points graph_complete
  · unfold evilPoints
    all_graph_points first
      | exact evilPoint0_closed
      | exact evilPoint1_closed
      | exact evilPoint2_closed
      | exact evilPoint3_closed
      | exact evilPoint4_closed
      | exact evilPoint5_closed
      | exact evilPoint6_closed
      | exact evilPoint7_closed
      | exact evilPoint8_closed
      | exact evilPoint9_closed
      | exact evilPoint10_closed
      | exact evilPoint11_closed
      | exact evilPoint12_closed
      | exact evilPoint13_closed
      | exact evilPoint14_closed
      | exact evilPoint15_closed
      | exact evilPoint16_closed
      | exact evilPoint17_closed
      | exact evilPoint18_closed
      | exact evilPoint19_closed
      | exact evilPoint20_closed
      | exact evilPoint21_closed
  · unfold evilPoints
    all_graph_points decide +kernel
  · unfold evilPoints
    all_graph_points first
      | exact True.intro
      | exact fun _ _ h => h
  · rfl

open LeanSVM LeanSVM.Compiler LeanSVM.Verify
open LowerSource LowerSemantics LowerObservation LowerCertificate LowerHelperABI
open LowerABIEndToEnd CertifiedAdmissibility EntrypointSemantics
open Examples.StrictFallibleReplay

abbrev lowerPrivate (_ : Input) (a : Ptr) : Prop := a.toNat < STACK_MEM_HI.toNat

def scratchCheck (ctx : LowerCtx) (x : Input) : Bool :=
  ctx.cert.nodes.toList.all fun n =>
    match callSyntax? ctx n, siteMode? ctx n, n.callDepth? with
    | some call, some mode, some d =>
      (reservedOffsets call mode).all fun off =>
        (List.range 8).all fun i => decide (lowerPrivate x
          (x.initStackSp + UInt64.ofNat (4096 * d) + Proofs.signExt16 off + UInt64.ofNat i))
    | none, _, _ => true
    | _, none, _ => true
    | _, _, none => false

theorem scratchCheck_sound {ctx x} (h : scratchCheck ctx x = true) (ms : MonoState) :
    ABIScratch ctx { x with privateRegion := lowerPrivate x } ms := by
  intro code env k mc he n hn hcode hd call mode hc hm _ off hoff i hi
  have hn' := List.all_eq_true.mp h n hn
  rw [hc, hm] at hn'
  cases heq : n.callDepth? with
  | none => simp only [heq, Bool.false_eq_true] at hn'
  | some d =>
    rw [heq] at hn'
    have hk := hd d heq
    have ho := List.all_eq_true.mp hn' off hoff
    have hb := List.all_eq_true.mp ho i (List.mem_range.mpr hi)
    simpa only [hk] using of_decide_eq_true hb

inductive SafeTrace (m : MonoProgram) (ro : MonoRodata) (P : MonoState → Prop) : MonoState → Prop where
  | done {y} : P (.halted y) → SafeTrace m ro P (.halted y)
  | step {a b} : MonoStep m ro a b → P a → SafeTrace m ro P b → SafeTrace m ro P a

theorem SafeTrace.reachable {m ro P a} (h : SafeTrace m ro P a) {b}
    (hr : MonoStepStar m ro a b) : P b := by
  induction h with
  | done hp =>
    cases hr with
    | refl => exact hp
    | step hs _ => cases hs
  | step hs hp _ ih =>
    cases hr with
    | refl => exact hp
    | step hs' ht =>
      cases monoStep_deterministic hs hs'
      exact ih ht

macro "visible_source_loads" : tactic => `(tactic| (
  intro dst fn args body env k mc w addr he hl ha i hi
  cases he
  all_goals cases hl
  all_goals cases ha
  all_goals change ¬ ((_ + UInt64.ofNat i).toNat < STACK_MEM_HI.toNat)
  all_goals simp only [runtimeInput, ACC_MEM_LO, CertifiedIR.and_mask64,
    ProgramRefinement.memSizeNat, UInt64.toNat_add, UInt64.toNat_ofNat] at *
  all_goals change ¬ ((_ + i % 18446744073709551616) % 18446744073709551616 < 12884901888)
  all_goals omega))

macro "safe_source_trace" : tactic => `(tactic|
  repeat first
    | exact .done (by visible_source_loads)
    | refine .step (.letVal rfl) (by visible_source_loads) ?_
    | refine .step (.letCall rfl) (by visible_source_loads) ?_
    | refine .step .jpDef (by visible_source_loads) ?_
    | refine .step (.jmp rfl) (by visible_source_loads) ?_
    | refine .step (.casesTake rfl) (by visible_source_loads) ?_
    | refine .step (.retFrame rfl) (by visible_source_loads) ?_
    | refine .step (.retTop rfl) (by visible_source_loads) ?_)


theorem packed_scratch : scratchCheck
    ⟨packedStrictEvidence.monoProg, packedStrictEvidence.rodata,
      packedStrict.rawProg, packedStrictEvidence.lowerCert⟩ (abiObservationInput runtimeInput) = true := by
  decide +kernel

theorem fallible_scratch : scratchCheck
    ⟨packedFallibleStrictEvidence.monoProg, packedFallibleStrictEvidence.rodata,
      packedFallibleStrict.rawProg, packedFallibleStrictEvidence.lowerCert⟩
      (abiObservationInput runtimeInput) = true := by
  decide +kernel

theorem evil_scratch : scratchCheck
    ⟨evilStrictEvidence.monoProg, evilStrictEvidence.rodata,
      evilStrict.rawProg, evilStrictEvidence.lowerCert⟩ (abiObservationInput runtimeInput) = true := by
  decide +kernel

theorem packed_loads : SafeTrace packedStrictEvidence.monoProg packedStrictEvidence.rodata
    (LowerMemory.LoadsOutsidePrivate { runtimeInput with privateRegion := lowerPrivate runtimeInput })
    (MonoState.init packedStrictEvidence.monoProg runtimeInput) := by
  safe_source_trace

theorem fallible_loads : SafeTrace packedFallibleStrictEvidence.monoProg packedFallibleStrictEvidence.rodata
    (LowerMemory.LoadsOutsidePrivate { runtimeInput with privateRegion := lowerPrivate runtimeInput })
    (MonoState.init packedFallibleStrictEvidence.monoProg runtimeInput) := by
  safe_source_trace

theorem evil_loads : SafeTrace evilStrictEvidence.monoProg evilStrictEvidence.rodata
    (LowerMemory.LoadsOutsidePrivate { runtimeInput with privateRegion := lowerPrivate runtimeInput })
    (MonoState.init evilStrictEvidence.monoProg runtimeInput) := by
  safe_source_trace


/-- The concrete lowering policy is fixed, including its complete reachable-state obligations. -/
def ScratchConditions (t : LowerEvidence) (raw : Program) : Prop :=
  ReachableScratchAt lowerPrivate ⟨t.monoProg, t.rodata, raw, t.lowerCert⟩ (abiObservationInput runtimeInput) ∧
  (∀ state, MonoStepStar t.monoProg t.rodata (MonoState.init t.monoProg (abiObservationInput runtimeInput)) state →
    LowerMemory.LoadsOutsidePrivate
      { abiObservationInput runtimeInput with privateRegion := lowerPrivate (abiObservationInput runtimeInput)
        } state) ∧
  (∀ addr, lowerPrivate (abiObservationInput runtimeInput) addr → (abiObservationInput runtimeInput).privateRegion addr)

theorem refinement_of_scratch {t : LowerEvidence} {raw : Program}
    (hc : scratchCheck ⟨t.monoProg, t.rodata, raw, t.lowerCert⟩ (abiObservationInput runtimeInput) = true)
    (hl : SafeTrace t.monoProg t.rodata
      (LowerMemory.LoadsOutsidePrivate { runtimeInput with privateRegion := lowerPrivate runtimeInput })
      (MonoState.init t.monoProg runtimeInput)) :
    ScratchConditions t raw := by
  refine ⟨?_, ?_, ?_⟩
  · intro state _
    exact scratchCheck_sound hc state
  · intro state hr
    exact hl.reachable hr
  · intro addr hp
    exact Or.inl hp

theorem packed_refinement : ScratchConditions packedStrictEvidence packedStrict.rawProg :=
  refinement_of_scratch packed_scratch packed_loads

theorem fallible_refinement : ScratchConditions packedFallibleStrictEvidence packedFallibleStrict.rawProg :=
  refinement_of_scratch fallible_scratch fallible_loads

theorem evil_refinement : ScratchConditions evilStrictEvidence evilStrict.rawProg :=
  refinement_of_scratch evil_scratch evil_loads

/-- The canonical state is a concrete inhabitant of the runtime representation relation. -/
def runtimeState : SvmState := SvmState.ofMemMeta runtimeInput.initMem runtimeInput.hostState

theorem runtime_input_rep : InputRep runtimeInput runtimeState := ⟨rfl, rfl, rfl⟩

def packedPost : SvmState := runtimeState.writeU64 runtimeInput.ptr
  (packedHelper (runtimeInput.ptr + 8) runtimeInput.ptr runtimeInput.ptr
    runtimeInput.ptr runtimeInput.ptr runtimeInput.ptr)

theorem packed_run : SolanaM.runEntry (packedEntry runtimeInput.ptr) runtimeState = (0, packedPost) := rfl

theorem fallible_run :
    SolanaM.runEntry (packedFallibleEntry runtimeInput.ptr) runtimeState = (0, packedPost) := rfl

theorem evil_run_concrete :
    SolanaM.runEntry (evilEntry runtimeInput.ptr) runtimeState = (Err.invalidInstructionData, runtimeState) := rfl

/-- Exact bytes, pinned digest, source observations, and every machine execution prefix. -/
def FixtureOutcome (r : CertifiedCompileResult) (code : UInt64) (post : SvmState) (digest : String) : Prop :=
  ∃ (a : LoadedArtifact) (z : Output), a.elfBytes = r.elfBytes ∧ a.sha256Hex = digest ∧
    ArtifactBinding a r.insns r.optProg.rodata ∧ MachineHalts r.insns r.optProg.rodata runtimeInput z ∧
    z.retCode = code ∧ z.finalHost = post.toMeta ∧
    (∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat → z.finalMem addr = post.mem addr) ∧
    (∀ n, (machineRun r.insns r.optProg.rodata n (initState runtimeInput)).status ≠ .trapped) ∧
    (∀ other, MachineHalts r.insns r.optProg.rodata runtimeInput other → other = z)

theorem evil_optimizer :
    OptimizeProofs.validateOptProgram evilStrict.rawProg evilStrict.optProg evilStrict.optCert = true := by
  decide +kernel

theorem evil_emission :
    evilStrict.insns = certifiedInsns evilStrict.optProg evilStrict.entryCert evilStrict.helperCerts := by
  change evilBackend.2.2.2 = certifiedInsns evilBackend.1 evilBackend.2.1 evilBackend.2.2.1
  cbv

theorem packed_optimizer :
    OptimizeProofs.validateOptProgram packedStrict.rawProg packedStrict.optProg packedStrict.optCert = true := by
  decide +kernel

theorem packed_emission :
    packedStrict.insns = certifiedInsns packedStrict.optProg packedStrict.entryCert packedStrict.helperCerts := by
  change packedBackend.2.2.2 = certifiedInsns packedBackend.1 packedBackend.2.1 packedBackend.2.2.1
  cbv

theorem fallible_optimizer :
    OptimizeProofs.validateOptProgram packedFallibleStrict.rawProg packedFallibleStrict.optProg
      packedFallibleStrict.optCert = true := by
  decide +kernel

theorem fallible_emission :
    packedFallibleStrict.insns = certifiedInsns packedFallibleStrict.optProg packedFallibleStrict.entryCert
      packedFallibleStrict.helperCerts := by
  change packedFallibleBackend.2.2.2 = certifiedInsns packedFallibleBackend.1 packedFallibleBackend.2.1
    packedFallibleBackend.2.2.1
  cbv

/-- The production strict fixture has an inhabited exact-byte runtime outcome. -/
theorem evil_runtime_outcome : FixtureOutcome evilStrict Err.invalidInstructionData runtimeState
    "8acba9c883a51cb8476a7fa94fe77c357f49ab5743b5a80a5d49dca1c48eb2d9" := by
  have hs : SourceCorrespondence evilEntry evilStrictEvidence.monoProg evilStrictEvidence.rodata := by
    exact evil_correspondence
  obtain ⟨a, z, he, hb, hz, hc, hh, hm, hf, hu⟩ := strict_runtime_outcome_of_checked
    evil_strict_lower evil_optimizer evil_strict_machine evil_strict_image evil_emission
    hs (Or.inr ⟨lowerPrivate, evil_refinement⟩) evil_runtime runtime_input_rep evil_run_concrete
  exact ⟨a, z, he, (hb.1.trans (congrArg sha256Hex he)).trans evil_strict_sha256,
    hb, hz, hc, hh, hm, hf, hu⟩

/-- The production strict fixture has an inhabited exact-byte runtime outcome. -/
theorem packed_runtime_outcome : FixtureOutcome packedStrict 0 packedPost
    "9f4ae597729aeeca20218ed0f2fde1be253f98330ca9d288fff6da4c498232ab" := by
  have hs : SourceCorrespondence packedEntry packedStrictEvidence.monoProg packedStrictEvidence.rodata := by
    exact packed_correspondence
  obtain ⟨a, z, he, hb, hz, hc, hh, hm, hf, hu⟩ := strict_runtime_outcome_of_checked
    packed_strict_lower packed_optimizer packed_strict_machine packed_strict_image packed_emission
    hs (Or.inr ⟨lowerPrivate, packed_refinement⟩) packed_runtime runtime_input_rep packed_run
  exact ⟨a, z, he, (hb.1.trans (congrArg sha256Hex he)).trans packed_strict_sha256,
    hb, hz, hc, hh, hm, hf, hu⟩

/-- The production strict fixture has an inhabited exact-byte runtime outcome. -/
theorem fallible_runtime_outcome : FixtureOutcome packedFallibleStrict 0 packedPost
    "80a9dad7c42c14db5fb5fc7b50050d12fbcca378ad0cd8fd332d1f6550d6028b" := by
  have hs : SourceCorrespondence packedFallibleEntry packedFallibleStrictEvidence.monoProg
    packedFallibleStrictEvidence.rodata := by
    exact packedFallible_correspondence
  obtain ⟨a, z, he, hb, hz, hc, hh, hm, hf, hu⟩ := strict_runtime_outcome_of_checked
    packedFallible_strict_lower fallible_optimizer packedFallible_strict_machine packedFallible_strict_image
      fallible_emission
    hs (Or.inr ⟨lowerPrivate, fallible_refinement⟩) fallible_runtime runtime_input_rep fallible_run
  exact ⟨a, z, he, (hb.1.trans (congrArg sha256Hex he)).trans packedFallible_strict_sha256,
    hb, hz, hc, hh, hm, hf, hu⟩

end Examples.StrictFallibleRuntime

#eval LeanSVM.Verify.Hygiene.auditNamespace "Examples.StrictFallibleRuntime."
