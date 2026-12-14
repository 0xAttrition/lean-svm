import LeanSVM.Compiler.LowerABIEndToEnd

namespace LeanSVM.Compiler.LowerABIEndToEnd

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerValue LeanSVM.Compiler.LowerLayout
open LeanSVM.Compiler.LowerHelpers LeanSVM.Compiler.LowerHelpers.Support
open LeanSVM.Compiler.LowerHelperABI LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.LowerScratchObs
open LeanSVM.Compiler.LowerRegFacts

attribute [local instance] instDecidableEqVarRep instDecidableEqMonoCode

open LeanSVM.Compiler.LowerHelperABI.Examples

/-- The existing six-argument fixture now passes whole-program ABI validation. -/
theorem packed_program_accepted :
    validateLowerProgramABI sixSrc [] (sixIR (-8)) (sixCtx (-8)).cert = true := by decide

theorem payload_success_program_accepted :
    validateLowerProgramABI (fallSrc 0) [] (fallIR 0 (-8)) (fallCtx 0 (-8)).cert = true := by decide

theorem payload_error_program_accepted :
    validateLowerProgramABI (fallSrc 1) [] (fallIR 1 (-8)) (fallCtx 1 (-8)).cert = true := by decide

theorem unit_program_accepted :
    validateLowerProgramABI unitCtx.source [] unitCtx.target unitCtx.cert = true := by decide

/-- A wrong reload displacement is rejected even though the mutated CFG is valid. -/
theorem result_offset_mutation_rejected :
    checkProgramCFG (fallIR 1 (-16)) = true ∧
    validateLowerProgramABI (fallSrc 1) [] (fallIR 1 (-16)) (fallCtx 1 (-8)).cert = false := by decide

def changedTag : Program :=
  { fallIR 1 (-8) with helpers := #[fallHelper 0] }

theorem tag_mutation_rejected :
    validateLowerProgramABI (fallSrc 1) [] changedTag (fallCtx 1 (-8)).cert = false := by decide

def changedPayload : Program :=
  { fallIR 1 (-8) with helpers := #[{ fallHelper 1 with blocks := #[
    ⟨0, #[], #[.store .b8 1 8 1, .constImm 2 1], .ret 2⟩] }] }

theorem payload_mutation_rejected :
    validateLowerProgramABI (fallSrc 1) [] changedPayload (fallCtx 1 (-8)).cert = false := by decide

theorem packed_overlap_mutation_rejected :
    validateLowerProgramABI sixSrc [] (sixIR (-12)) (sixCtx (-8)).cert = false := by decide

/-- A scalar helper is called while a fallible helper's output pointer is suspended. -/
def nestedSource : MonoProgram :=
  ⟨`entry, [⟨`entry, [0], fallEntry⟩,
    ⟨`fall, [10], .letBind 12 (.app `identity [.var 10]) (fallBody 1)⟩,
    ⟨`identity, [20], .ret 20⟩]⟩

def nestedTarget : Program :=
  { fallIR 1 (-8) with helpers := #[
      { fallHelper 1 with blocks := #[⟨0, #[],
        #[.call (some 3) "identity" #[0], .store .b8 1 8 0, .constImm 2 1], .ret 2⟩] },
      { name := "identity", labelPrefix := "identity", isEntry := false, params := #[0]
        blocks := #[⟨0, #[], #[], .ret 0⟩] }] }

def nestedCall : LowerNode :=
  { layoutN 1 with
    srcCode := .letBind 12 (.app `identity [.var 10]) (fallBody 1)
    rule := .helperCall, succs := [5, 6] }

def nestedCert : LowerCert :=
  ⟨#[callN, nestedCall,
      { retN 1 with irLoc := ⟨some "fall", 0, 1⟩, succs := List.range 7 }, okN, errN,
      { id := 5, srcCode := .ret 20, irLoc := ⟨some "identity", 0, 0⟩
        varMap := [(20, .reg 0)], jpMap := [], callDepth? := some 2
        rule := .helperRet, succs := List.range 7 },
      { layoutN 1 with
        id := 6
        irLoc := ⟨some "fall", 0, 1⟩
        varMap := [(10, .reg 0), (12, .reg 3)] }],
    0, #[⟨`fall, "fall", 1⟩, ⟨`identity, "identity", 5⟩]⟩

theorem nested_scalar_program_accepted :
    validateLowerProgramABI nestedSource [] nestedTarget nestedCert = true := by decide

/-- A scalar return destination cannot overwrite its enclosing fallible output pointer. -/
def clobberedOutput : Program :=
  { nestedTarget with
    helpers := nestedTarget.helpers.set! 0
      { fallHelper 1 with
        blocks := #[⟨0, #[],
          #[.call (some 1) "identity" #[0], .store .b8 1 8 0, .constImm 2 1], .ret 2⟩] } }

theorem output_pointer_mutation_rejected :
    validateLowerProgramABI nestedSource [] clobberedOutput nestedCert = false := by decide

/-- The legacy load/add/store program remains accepted. -/
theorem memory_program_accepted :
    validateLowerProgramABI LowerEndToEnd.witSource [] LowerEndToEnd.witTarget
      LowerEndToEnd.witCert = true := by decide

/-- Entry-block parameter and rodata-table structural checks remain enforced on the ABI path. -/
def malformedEntryParams : Program :=
  let v := fallIR 1 (-8)
  { v with entry := { v.entry with
      blocks := v.entry.blocks.set! 0 { v.entry.blocks[0]'(by decide) with params := #[99] } } }

def malformedRodataTable : Program :=
  { fallIR 1 (-8) with rodataTables := #[⟨0, 8, 8⟩] }

theorem malformed_entry_params_rejected :
    OptimizeProofs.certifyLoweredProg malformedEntryParams = false ∧
    validateLowerProgramABI (fallSrc 1) [] malformedEntryParams (fallCtx 1 (-8)).cert = false := by
  decide

theorem malformed_rodata_table_rejected :
    checkRodataCert malformedRodataTable malformedRodataTable.rodataTables = false ∧
    validateLowerProgramABI (fallSrc 1) [] malformedRodataTable (fallCtx 1 (-8)).cert = false := by
  decide


/-- A dynamic branch runs while the caller-owned fallible result buffer is suspended. -/
def branchBody : MonoCode :=
  .cases 10 [(0, [], fallBody 0)] (some (fallBody 1))

def branchSource : MonoProgram :=
  ⟨`entry, [⟨`entry, [0], fallEntry⟩, ⟨`fall, [10], branchBody⟩]⟩

def branchTarget (clobber : Bool) : Program :=
  let ps := if clobber then #[4, 1] else #[4]
  let qs := if clobber then #[5, 1] else #[5]
  let args := if clobber then #[0, 0] else #[0]
  { fallIR 1 (-8) with helpers := #[{ fallHelper 1 with blocks := #[
      ⟨0, #[], #[], .brCmpImm .eq 0 0 1 args 2 args⟩,
      ⟨1, ps, #[.store .b8 1 0 4, .constImm 2 0], .ret 2⟩,
      ⟨2, qs, #[.store .b8 1 8 5, .constImm 6 1], .ret 6⟩] }] }

def branchNode : LowerNode :=
  { layoutN 1 with srcCode := branchBody, rule := .control, succs := [5, 7] }

def branchCert : LowerCert :=
  ⟨#[callN, branchNode,
      { retN 0 with
        irLoc := ⟨some "fall", 1, 0⟩
        varMap := [(11, .ctorTag 0 [.reg 4, .erased])]
        succs := List.range 8 },
      okN, errN,
      { layoutN 0 with id := 5, irLoc := ⟨some "fall", 1, 0⟩, varMap := [(10, .reg 4)] },
      { retN 1 with
        id := 6
        irLoc := ⟨some "fall", 2, 0⟩
        varMap := [(11, .ctorTag 1 [.reg 5, .erased])]
        succs := List.range 8 },
      { layoutN 1 with
        id := 7
        irLoc := ⟨some "fall", 2, 0⟩
        varMap := [(10, .reg 5)]
        succs := [6] }], 0, #[⟨`fall, "fall", 1⟩]⟩

theorem branch_fallible_program_accepted :
    validateLowerProgramABI branchSource [] (branchTarget false) branchCert = true := by decide

/-- Ordinary control validation accepts this extra parallel write, but the ABI gate rejects it. -/
theorem branch_output_pointer_mutation_rejected :
    LowerControl.checkControl ⟨branchSource, [], branchTarget true, branchCert⟩ branchNode = true ∧
    checkControlABI ⟨branchSource, [], branchTarget true, branchCert⟩ branchNode = false ∧
    validateLowerProgramABI branchSource [] (branchTarget true) branchCert = false := by decide

/-- Host results must also preserve the live hidden pointer. -/
def logBody : MonoCode :=
  .letBind 12 (.externCall "sol_log_64_" []) (fallBody 1)

def logSource : MonoProgram :=
  ⟨`entry, [⟨`entry, [0], fallEntry⟩, ⟨`fall, [10], logBody⟩]⟩

def logTarget (dst : VReg) : Program :=
  { fallIR 1 (-8) with helpers := #[{ fallHelper 1 with blocks := #[
      ⟨0, #[], #[.syscall (some dst) "sol_log_64_" #[], .store .b8 1 8 0, .constImm 2 1], .ret 2⟩] }] }

def logNode : LowerNode :=
  { layoutN 1 with srcCode := logBody, rule := .syscall, succs := [5] }

def logCert : LowerCert :=
  ⟨#[callN, logNode,
      { retN 1 with irLoc := ⟨some "fall", 0, 1⟩, succs := List.range 6 }, okN, errN,
      { layoutN 1 with id := 5, irLoc := ⟨some "fall", 0, 1⟩ }], 0, #[⟨`fall, "fall", 1⟩]⟩

theorem syscall_fallible_program_accepted :
    validateLowerProgramABI logSource [] (logTarget 3) logCert = true := by decide

theorem syscall_output_pointer_mutation_rejected :
    LowerEffects.checkSyscall ⟨logSource, [], logTarget 1, logCert⟩ logNode = true ∧
    checkABICore ⟨logSource, [], logTarget 1, logCert⟩ logNode = false ∧
    validateLowerProgramABI logSource [] (logTarget 1) logCert = false := by decide

/-- Branching inside a helper after a source-only call returns through its suspended ABI frame. -/
def inlineChoice (tag : Nat) : MonoCode :=
  .letBind 11 (.ctor tag [.var 12, .erased]) (.ret 11)

def inlineCases : MonoCode :=
  .cases 12 [(0, [], inlineChoice 0)] (some (inlineChoice 1))

def inlineFallBody : MonoCode :=
  .letBind 12 (.app `identity [.var 10]) inlineCases

def inlineFallSource : MonoProgram :=
  ⟨`entry, [⟨`entry, [0], fallEntry⟩, ⟨`fall, [10], inlineFallBody⟩,
    ⟨`identity, [20], .ret 20⟩]⟩

def inlineFallCert : LowerCert :=
  { branchCert with nodes := #[callN,
      { branchNode with srcCode := inlineFallBody, rule := .inline, succs := [8] },
      { branchCert.nodes[2]'(by decide) with succs := List.range 10 }, okN, errN,
      { branchCert.nodes[5]'(by decide) with srcCode := inlineChoice 0, varMap := [(12, .reg 4)] },
      { branchCert.nodes[6]'(by decide) with succs := List.range 10 },
      { branchCert.nodes[7]'(by decide) with srcCode := inlineChoice 1, varMap := [(12, .reg 5)] },
      { id := 8, srcCode := .ret 20, irLoc := ⟨some "fall", 0, 0⟩
        varMap := [(20, .reg 0)], jpMap := [], callDepth? := some 1
        rule := .inline, succs := [9], kont := .direct (some (9, 12)) },
      { branchNode with id := 9, srcCode := inlineCases, varMap := [(12, .reg 0)] }] }

theorem inline_branch_fallible_program_accepted :
    validateLowerProgramABI inlineFallSource [] (branchTarget false) inlineFallCert = true := by decide

/-- This branch executes before the inline frame returns to the fallible helper. -/
def suspendedInlineBody : MonoCode :=
  .cases 20 [(0, [], .ret 20)] (some (.ret 20))

def suspendedFallBody : MonoCode :=
  .letBind 12 (.app `identity [.var 10]) (inlineChoice 1)

def suspendedSource : MonoProgram :=
  ⟨`entry, [⟨`entry, [0], fallEntry⟩, ⟨`fall, [10], suspendedFallBody⟩,
    ⟨`identity, [20], suspendedInlineBody⟩]⟩

def suspendedTarget : Program :=
  { fallIR 1 (-8) with helpers := #[{ fallHelper 1 with blocks := #[
      ⟨0, #[], #[], .brCmpImm .eq 0 0 1 #[0] 1 #[0]⟩,
      ⟨1, #[4], #[.store .b8 1 8 4, .constImm 2 1], .ret 2⟩] }] }

def suspendedCert : LowerCert :=
  ⟨#[callN,
      { layoutN 1 with srcCode := suspendedFallBody, rule := .inline, succs := [5] },
      { retN 1 with
        irLoc := ⟨some "fall", 1, 0⟩
        varMap := [(11, .ctorTag 1 [.reg 4, .erased])]
        succs := List.range 8 }, okN, errN,
      { id := 5, srcCode := suspendedInlineBody, irLoc := ⟨some "fall", 0, 0⟩
        varMap := [(20, .reg 0)], jpMap := [], callDepth? := some 1
        rule := .control, succs := [6], kont := .direct (some (7, 12)) },
      { id := 6, srcCode := .ret 20, irLoc := ⟨some "fall", 1, 0⟩
        varMap := [(20, .reg 4)], jpMap := [], callDepth? := some 1
        rule := .inline, succs := [7], kont := .direct (some (7, 12)) },
      { layoutN 1 with
        id := 7
        srcCode := inlineChoice 1
        irLoc := ⟨some "fall", 1, 0⟩
        varMap := [(12, .reg 4)] }], 0, #[⟨`fall, "fall", 1⟩]⟩

theorem suspended_inline_branch_program_accepted :
    validateLowerProgramABI suspendedSource [] suspendedTarget suspendedCert = true := by decide

/-- All recursive-call, unwind, and direct-return gates run on the ABI path. -/
theorem tail_inline_nodes_abi_accepted :
    LowerInline.tailCtx.cert.nodes.toList.all (checkABICore LowerInline.tailCtx) = true := by decide

def changedInlineResume : LowerCert :=
  { suspendedCert with nodes := suspendedCert.nodes.modify 6 fun n =>
      { n with kont := .direct (some (7, 99)) } }

theorem inline_resume_mutation_rejected :
    validateLowerProgramABI suspendedSource [] suspendedTarget changedInlineResume = false := by decide

theorem zero_fold_abi_accepted :
    checkABICore LowerFold.zeroCtx LowerFold.zeroNode = true := by decide

theorem arithmetic_diamond_abi_accepted :
    checkABICore (LowerArithmetic.arithCtx LowerArithmetic.u64Div LowerArithmetic.divTarget)
      (LowerArithmetic.arithNode LowerArithmetic.u64Div) = true := by decide

theorem rodata_abi_accepted :
    checkABICore (LowerRodata.witnessCtx 0) LowerRodata.witnessNode = true := by decide

#print axioms ABIFramesWith.start
#print axioms ABIFramesScoped.empty
#print axioms action_guarded
#print axioms action_guard_check
#print axioms guarded_eval
#print axioms slice_guard
#print axioms advance_loc
#print axioms ScopedSegs.refl
#print axioms ScopedSegs.single_checked
#print axioms ScopedSegs.trans
#print axioms OrdinaryLift.Control.switch_guarded
#print axioms OrdinaryLift.Arithmetic.pre_guarded
#print axioms OrdinaryLift.Arithmetic.diamond_guarded
#print axioms OrdinaryLift.Rodata.branch_guarded
#print axioms controlZero_sound
#print axioms checkABICore_sound
#print axioms validateLowerProgramABI_sound

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerABIEndToEnd."

end LeanSVM.Compiler.LowerABIEndToEnd

#print axioms LeanSVM.Compiler.LowerABIEndToEnd.InlineLift.checkInlineLoopEntry_sound
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.InlineLift.checkInlineLoopBackEdge_sound
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.InlineLift.checkInlineLoopExit_sound
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.InlineLift.inlineLoop_preserves_suspended_caller

#print axioms LeanSVM.Compiler.LowerABIEndToEnd.InlineLift.checkJumpValue_sound

#print axioms LeanSVM.Compiler.LowerABIEndToEnd.checkScalarizedOkReturn_sound
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.checkScalarizedOkResume_sound

#print axioms LeanSVM.Compiler.LowerABIEndToEnd.OrdinaryLift.Control.checkJoinedStepCases_sound
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.InlineLift.checkJoinedStepReturn_sound

#print axioms LeanSVM.Compiler.LowerABIEndToEnd.validateLowerProgramABI_sound_at

#print axioms LeanSVM.Compiler.LowerABIEndToEnd.Cursor.allocation
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.Cursor.ordinary
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.Cursor.foldedReturn_sound
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.Cursor.composeFacts
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.validateLowerProgramABI_stackAlloc_sound_at

#print axioms LeanSVM.Compiler.LowerABIEndToEnd.OrdinaryLift.Control.checkFoldedJoinedStepCases_sound

#print axioms LeanSVM.Compiler.LowerABIEndToEnd.OrdinaryLift.Control.switchArm_sound

#print axioms LeanSVM.Compiler.LowerABIEndToEnd.OrdinaryLift.Control.checkSwitchChain_sound

#print axioms LeanSVM.Compiler.LowerABIEndToEnd.OrdinaryLift.Control.checkJp_sound

#print axioms LeanSVM.Compiler.LowerABIEndToEnd.OrdinaryLift.Control.checkJmp_sound

#print axioms LeanSVM.Compiler.LowerABIEndToEnd.ScalarLift.checkFacts_sound

#print axioms LeanSVM.Compiler.LowerABIEndToEnd.checkScalarizedOkReturnFacts_sound
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.checkNoScratch_sound

#print axioms LeanSVM.Compiler.LowerABIEndToEnd.ABIFramesScoped.transport

#print axioms LeanSVM.Compiler.LowerABIEndToEnd.ScopedInlineLift.checkInlineBody_sound

#print axioms LeanSVM.Compiler.LowerABIEndToEnd.ScopedInlineLift.checkInlineLoopEntry_sound

#print axioms LeanSVM.Compiler.LowerABIEndToEnd.ScopedInlineLift.checkDirect_sound
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.ScopedInlineLift.checkJoinedStepReturn_sound
