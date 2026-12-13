import Examples.StrictFallibleReplay
import Examples.Noop
import Examples.CertifiedCounter
import LeanSVM.Compiler.CertifiedEndToEnd

namespace Examples.StrictDiagnostics

open LeanSVM LeanSVM.Compiler
open CertifiedEndToEnd

open Lean Elab Term in
/-- Exercise the actual environment API, then reify data for independent kernel validation. -/
elab "diagnostic_fixture" n:ident : term => do
  let env ← getEnv
  let name ← realizeGlobalConstNoOverloadWithInfo n
  let r ← match diagnoseStrict env name {} with
    | .error err => throwError "strict diagnostic: {repr err}"
    | .ok r => pure r
  match compileEntrypointCertifiedStrict env name {} with
  | .error msg => throwError "strict compilation: {msg}"
  | .ok strictResult =>
    unless r.elfBytes == strictResult.elfBytes do throwError "strict image differs"
  return toExpr r

/-- Fallible and packed fixtures exercise both public strict entry points in the real environment. -/
def evilDiagnostic : CertifiedCompileResult := diagnostic_fixture StrictFallibleReplay.evilEntry

def packedDiagnostic : CertifiedCompileResult := diagnostic_fixture StrictFallibleReplay.packedEntry

def packedFallibleDiagnostic : CertifiedCompileResult :=
  diagnostic_fixture StrictFallibleReplay.packedFallibleEntry

/-- Diagnostics preserve every result field, including complete ELF bytes and lowering evidence. -/
theorem fallible_diagnostics_exact :
    evilDiagnostic = StrictFallibleReplay.evilStrict ∧
      packedDiagnostic = StrictFallibleReplay.packedStrict ∧
      packedFallibleDiagnostic = StrictFallibleReplay.packedFallibleStrict := by
  exact ⟨rfl, rfl, rfl⟩

open Lean Elab Command in
-- Compatibility retains its static pointer check for the same indirect-pointer fixture.
run_elab do
  match compileEntrypointCertified (← getEnv) ``StrictFallibleReplay.evilEntry {} with
  | .error msg =>
    unless msg.startsWith "TraceSpillSafe violation" do throwError "unexpected compatibility failure: {msg}"
  | .ok _ => throwError "compatibility skipped its static spill check"

/-- This checkout calls the requested checked entrypoint `strictCheckedCounter`. -/
def counterResult : CertifiedCompileResult := diagnostic_fixture Examples.CertifiedCounter.strictCheckedCounter

def noopResult : CertifiedCompileResult := diagnostic_fixture Examples.Noop.entrypoint

def counterEvidence : LowerEvidence := counterResult.lowerEvidence?.getD checkedEvidence

def noopEvidence : LowerEvidence := noopResult.lowerEvidence?.getD checkedEvidence

open ProgramEndToEnd ProgramEdgeRefinement

def counterB0 : Block := counterResult.optProg.entry.blocks[0]!
def counterB1 : Block := counterResult.optProg.entry.blocks[1]!
def counterB2 : Block := counterResult.optProg.entry.blocks[2]!

theorem counter_target_one : TargetChecks counterResult.entryCert counterB0 counterB1 #[] := by
  have hp : counterB1.params = #[] := rfl
  have hi : lookupLive counterResult.entryCert.inCert counterB1.id = [0, 1] := rfl
  have ho : liveAtTerm counterResult.entryCert counterB0 = [0, 1, 1] := rfl
  have he : edgeCode counterResult.entryCert #[] #[] = [] := by cbv
  simp only [TargetChecks, hp, hi, ho, he]
  simp
  all_goals repeat' constructor
  all_goals cbv

theorem counter_target_two : TargetChecks counterResult.entryCert counterB0 counterB2 #[] := by
  have hp : counterB2.params = #[] := rfl
  have hi : lookupLive counterResult.entryCert.inCert counterB2.id = [] := rfl
  have ho : liveAtTerm counterResult.entryCert counterB0 = [0, 1, 1] := rfl
  have he : edgeCode counterResult.entryCert #[] #[] = [] := by cbv
  simp only [TargetChecks, hp, hi, ho, he]
  simp
  all_goals repeat' constructor
  all_goals cbv

theorem counter_branch : checkEdgeRefinement counterResult.entryCert counterB0 = true := by
  have ht : checkTarget counterResult.entryCert counterB0 (1, #[]) = true := by
    change (decide (TargetChecks counterResult.entryCert counterB0 counterB1 #[]) && _) = true
    rw [decide_eq_true counter_target_one]
    cbv
  have he : checkTarget counterResult.entryCert counterB0 (2, #[]) = true := by
    change (decide (TargetChecks counterResult.entryCert counterB0 counterB2 #[]) && _) = true
    rw [decide_eq_true counter_target_two]
    cbv
  apply Bool.and_eq_true_iff.mpr
  constructor
  · change (_ && _ && (checkTarget counterResult.entryCert counterB0 (1, #[]) &&
      (checkTarget counterResult.entryCert counterB0 (2, #[]) && true)) && _ && _) = true
    rw [ht, he]
    cbv
  · cbv

theorem counter_function : checkFunction counterResult.optProg counterResult.entryCert = true := by
  have hb : counterResult.entryCert.func.blocks.toList ++
      counterResult.entryCert.alloc.orderedBlocks.toList =
      [counterB0, counterB1, counterB2, counterB0, counterB1, counterB2] := rfl
  simp only [checkFunction, hb, List.all_cons, List.all_nil, counter_branch]
  cbv

/-- Data reification grants no trust to the elaborator: every acceptance check runs in the kernel. -/
theorem counter_checks :
    LowerABIEndToEnd.validateLowerProgramABI counterEvidence.monoProg counterEvidence.rodata
      counterResult.rawProg counterEvidence.lowerCert = true ∧
    OptimizeProofs.validateOptProgram counterResult.rawProg counterResult.optProg counterResult.optCert = true ∧
    ProgramEndToEnd.validateMachineProgram counterResult.optProg counterResult.entryCert
      counterResult.helperCerts = true ∧ CertifiedElf.checkCertifiedImage counterResult = true := by
  constructor
  · decide +kernel
  · constructor
    · decide +kernel
    · constructor
      · simp only [ProgramEndToEnd.validateMachineProgram, counter_function]
        cbv
      · decide +kernel

theorem noop_checks :
    LowerABIEndToEnd.validateLowerProgramABI noopEvidence.monoProg noopEvidence.rodata
      noopResult.rawProg noopEvidence.lowerCert = true ∧
    OptimizeProofs.validateOptProgram noopResult.rawProg noopResult.optProg noopResult.optCert = true ∧
    ProgramEndToEnd.validateMachineProgram noopResult.optProg noopResult.entryCert
      noopResult.helperCerts = true ∧ CertifiedElf.checkCertifiedImage noopResult = true := by
  constructor
  · decide +kernel
  · constructor
    · decide +kernel
    · constructor
      · cbv
      · decide +kernel

theorem counter_diagnostic_success :
    diagnoseStrictValidate counterResult counterEvidence = .ok counterResult := by
  simp only [diagnoseStrictValidate, counter_checks.1, counter_checks.2.1,
    counter_checks.2.2.1, counter_checks.2.2.2, ↓reduceIte]
  rfl

theorem noop_diagnostic_success :
    diagnoseStrictValidate noopResult noopEvidence = .ok noopResult := by
  simp only [diagnoseStrictValidate, noop_checks.1, noop_checks.2.1,
    noop_checks.2.2.1, noop_checks.2.2.2, ↓reduceIte]
  rfl

/-- The public API's successful results retain the full strict compiler contract for any environment. -/
theorem diagnostic_success_is_strict (env : Lean.Environment) (entry : Lean.Name) (opts : CompileOptions)
    (r : CertifiedCompileResult) (h : diagnoseStrict env entry opts = .ok r) :
    compileEntrypointCertifiedStrict env entry opts = .ok r :=
  diagnoseStrict_implies_strict_ok env entry opts r h

/-- The real closure implementation fails at its own budget boundary, independently of conversion. -/
theorem closure_failure (env : Lean.Environment) :
    diagnoseStrictClosure env ``Examples.Noop.entrypoint 0 =
      .error (.extractClosureFailed "fuel exhausted") := rfl

/-- A modeled primitive cannot itself be converted into an entrypoint. -/
theorem conversion_failure (env : Lean.Environment) :
    diagnoseStrictExtract env ``LeanSVM.rawStackAlloc =
      .error (.extractConvertFailed "primitive entry") := rfl

/-- Missing replay entries and unbound jumps are replay failures. -/
theorem missing_replay_entry :
    diagnoseStrictReplay `absent noopResult.rawProg noopEvidence.monoProg noopEvidence.rodata =
      .error (.replayFailed "missing replay entry") := rfl

def unsupportedSource : LowerSource.MonoProgram :=
  ⟨`unsupported, [⟨`unsupported, [0], .jmp 0 []⟩]⟩

theorem unsupported_replay :
    diagnoseStrictReplay `unsupported noopResult.rawProg unsupportedSource [] =
      .error (.replayFailed "missing replay join") := by
  cbv

/-- Change only node zero's rule, preserving its ID and all other nodes and artifacts. -/
def badLower : LowerEvidence :=
  { counterEvidence with lowerCert.nodes := (counterEvidence.lowerCert.nodes.modify 0
      (fun n => { n with rule := .argPack })) }

theorem exact_failed_node_and_rule :
    strictFailedLowerNodes counterResult.rawProg badLower = [(0, .argPack)] := by
  decide +kernel

theorem lower_failure :
    diagnoseStrictValidate counterResult badLower = .error (.lowerValidateFailed [(0, .argPack)]) := by
  have hl : LowerABIEndToEnd.validateLowerProgramABI badLower.monoProg badLower.rodata
      counterResult.rawProg badLower.lowerCert = false := by decide +kernel
  simp only [diagnoseStrictValidate, hl, Bool.false_eq_true, ↓reduceIte, exact_failed_node_and_rule]

/-- A different rejected rule at the same node remains a distinct public diagnostic. -/
def badFallibleLower : LowerEvidence :=
  { counterEvidence with lowerCert.nodes := (counterEvidence.lowerCert.nodes.modify 0
      (fun n => { n with rule := .fallibleRet })) }

theorem fallible_lower_failure :
    diagnoseStrictValidate counterResult badFallibleLower =
      .error (.lowerValidateFailed [(0, .fallibleRet)]) := by
  have hl : LowerABIEndToEnd.validateLowerProgramABI badFallibleLower.monoProg badFallibleLower.rodata
      counterResult.rawProg badFallibleLower.lowerCert = false := by decide +kernel
  have hn : strictFailedLowerNodes counterResult.rawProg badFallibleLower = [(0, .fallibleRet)] := by
    decide +kernel
  simp only [diagnoseStrictValidate, hl, hn, Bool.false_eq_true, ↓reduceIte]

theorem same_node_distinct_errors :
    diagnoseStrictValidate counterResult badLower ≠ diagnoseStrictValidate counterResult badFallibleLower := by
  rw [lower_failure, fallible_lower_failure]
  intro h
  cases h

/-- IDs are reported from nodes themselves, including multiple failures and non-index IDs. -/
def badLowerIds : LowerEvidence :=
  { counterEvidence with lowerCert.nodes :=
      ((counterEvidence.lowerCert.nodes.modify 0 (fun n => { n with id := 700, rule := .argPack })).modify 5
        (fun n => { n with rule := .fallibleRet })) }

theorem exact_multiple_ids_and_rules :
    strictFailedLowerNodes counterResult.rawProg badLowerIds = [(700, .argPack), (5, .fallibleRet)] := by
  decide +kernel

/-- A root-binding failure need not have any locally rejected nodes. -/
def badRoot : LowerEvidence := { counterEvidence with lowerCert.entry := 999 }

theorem global_lower_failure :
    strictFailedLowerNodes counterResult.rawProg badRoot = [] ∧
      diagnoseStrictValidate counterResult badRoot = .error (.lowerValidateFailed []) := by
  constructor
  · decide +kernel
  · have hl : LowerABIEndToEnd.validateLowerProgramABI badRoot.monoProg badRoot.rodata
        counterResult.rawProg badRoot.lowerCert = false := by decide +kernel
    have hn : strictFailedLowerNodes counterResult.rawProg badRoot = [] := by decide +kernel
    simp only [diagnoseStrictValidate, hl, hn, Bool.false_eq_true, ↓reduceIte]

/-- Removing the optimizer trace preserves source replay but rejects optimization. -/
def badOpt : CertifiedCompileResult := { counterResult with optCert.entryTrace := [] }

theorem opt_failure :
    diagnoseStrictValidate badOpt counterEvidence = .error (.compileFailed "optimizer validation failed") := by
  have ho : OptimizeProofs.validateOptProgram badOpt.rawProg badOpt.optProg badOpt.optCert = false := by
    decide +kernel
  have hl : LowerABIEndToEnd.validateLowerProgramABI counterEvidence.monoProg counterEvidence.rodata
      badOpt.rawProg counterEvidence.lowerCert = true := counter_checks.1
  simp only [diagnoseStrictValidate, hl, ho, Bool.false_eq_true, ↓reduceIte]

/-- Corrupt only the machine certificate, leaving the optimizer inputs untouched. -/
def badMachine : CertifiedCompileResult :=
  { counterResult with entryCert.func.blocks := #[] }

theorem machine_failure :
    diagnoseStrictValidate badMachine counterEvidence = .error .machineValidateFailed := by
  have hm : ProgramEndToEnd.validateMachineProgram badMachine.optProg badMachine.entryCert
      badMachine.helperCerts = false := by decide +kernel
  have hl : LowerABIEndToEnd.validateLowerProgramABI counterEvidence.monoProg counterEvidence.rodata
      badMachine.rawProg counterEvidence.lowerCert = true := counter_checks.1
  have ho : OptimizeProofs.validateOptProgram badMachine.rawProg badMachine.optProg
      badMachine.optCert = true := counter_checks.2.1
  simp only [diagnoseStrictValidate, hl, ho, hm, Bool.false_eq_true, ↓reduceIte]

/-- Mutate one image byte while all preceding validators still accept. -/
def badImage : CertifiedCompileResult :=
  { counterResult with elfBytes := counterResult.elfBytes.set! 0 0 }

theorem image_failure : diagnoseStrictValidate badImage counterEvidence = .error .imageCheckFailed := by
  have hi : CertifiedElf.checkCertifiedImage badImage = false := by decide +kernel
  simp only [diagnoseStrictValidate, show badImage.rawProg = counterResult.rawProg from rfl,
    show badImage.optProg = counterResult.optProg from rfl,
    show badImage.optCert = counterResult.optCert from rfl,
    show badImage.entryCert = counterResult.entryCert from rfl,
    show badImage.helperCerts = counterResult.helperCerts from rfl,
    counter_checks.1, counter_checks.2.1, counter_checks.2.2.1, hi, Bool.false_eq_true, ↓reduceIte]

/-- Multiple corruptions report the first stage, preserving the complete rejected-node list. -/
theorem first_failure :
    diagnoseStrictValidate badImage badLower = .error (.lowerValidateFailed [(0, .argPack)]) := by
  change diagnoseStrictValidate { counterResult with elfBytes := counterResult.elfBytes.set! 0 0 }
    badLower = _
  have hl : LowerABIEndToEnd.validateLowerProgramABI badLower.monoProg badLower.rodata
      counterResult.rawProg badLower.lowerCert = false := by decide +kernel
  simp only [diagnoseStrictValidate, hl, Bool.false_eq_true, ↓reduceIte, exact_failed_node_and_rule]

/-- Core errors are preserved verbatim, before any extraction or replay is attempted. -/
theorem compile_failure (env : Lean.Environment) (entry : Lean.Name) (opts : CompileOptions) (msg : String)
    (h : compileEntrypointCertifiedCore env entry false = .error msg) :
    diagnoseStrict env entry opts = .error (.compileFailed msg) := by
  simp [diagnoseStrict, h, Except.mapError, bind, Except.bind]

open Lean Elab Command in
-- Exercise a concrete production compilation error on the actual environment.
run_elab do
  match diagnoseStrict (← getEnv) `Examples.StrictDiagnostics.absent {} with
  | .error (.compileFailed _) => pure ()
  | _ => throwError "missing declaration was not classified as a compilation failure"

end Examples.StrictDiagnostics

#eval LeanSVM.Verify.Hygiene.auditNamespace "Examples.StrictDiagnostics."
