import LeanSVM.Compiler.CertifiedIR

namespace LeanSVM.Compiler

open Lean
open ProgramRefinement OptimizeProofs

/-- Compatibility preserves structural certification. Strict mode also requires source-bound replay. -/
inductive CertificationMode where
  | compat
  | strict
  deriving BEq, DecidableEq

/-- Compatibility uses static spill analysis. Strict proofs require runtime spill admissibility. -/
def CertificationMode.checkStaticSpills : CertificationMode → Bool
  | .compat => true
  | .strict => false

/-- Apply presentation options without changing any certified artifact. -/
def CertifiedCompileResult.withOptions (r : CertifiedCompileResult) (opts : CompileOptions) :
    CertifiedCompileResult :=
  { r with
    rawIrDump := if opts.dumpIR then
      String.intercalate "\n\n" ((r.rawProg.entry :: r.rawProg.helpers.toList).map formatFunc) else ""
    optIrDump := if opts.dumpIR then
      String.intercalate "\n\n" ((r.optProg.entry :: r.optProg.helpers.toList).map formatFunc) else ""
    asmDump := if opts.dumpAsm then SBPF.formatProgram r.insns else "" }

/-- Shared compilation with an explicit, fail-closed lowering policy. Compatibility performs
    no source extraction. Unsupported strict replay rules return an error. -/
def compileEntrypointCertifiedWith (mode : CertificationMode)
    (env : Environment) (entry : Name) (opts : CompileOptions := {}) :
    Except String CertifiedCompileResult := do
  let r ← compileEntrypointCertifiedCore env entry
    mode.checkStaticSpills
  let r := r.withOptions opts
  match mode with
  | .compat => return r
  | .strict =>
    let ev ← (LowerTrace.emit env entry r.rawProg).mapError
      (fun msg => s!"[lean-svm] Strict lowering certification failed for {entry}: {msg}")
    if !ProgramEndToEnd.validateMachineProgram r.optProg r.entryCert r.helperCerts then
      throw "machine-program validation failed"
    if !CertifiedElf.checkCertifiedImage r then
      throw "certified ELF image validation failed"
    return { r with lowerEvidence? := some ev, translationValid := true }

/-- Original three-argument API and certification policy. -/
def compileEntrypointCertified (env : Environment) (entryName : Name) (opts : CompileOptions := {}) :
    Except String CertifiedCompileResult :=
  compileEntrypointCertifiedWith .compat env entryName opts

/-- Certify source-bound lowering ABI validation, optimizer validation, machine refinement,
and the exact ELF bytes bound to their SHA-256 by `strict_certification_evidence`.
Full runtime refinement via `CertifiedAdmissibility.strict_runtime_outcome` additionally
requires source correspondence, `LowerEvidence.RefinementConditions`, and `RuntimeAdmissibility`.
Strict mode replaces conservative static spill pointer analysis with semantic runtime spill admissibility. -/
def compileEntrypointCertifiedStrict (env : Environment) (entry : Name) (opts : CompileOptions := {}) :
    Except String CertifiedCompileResult :=
  compileEntrypointCertifiedWith .strict env entry opts

/-- First rejected strict stage. Core compilation includes optimizer validation.
Global lower-certificate failures have an empty node list. -/
inductive StrictStageError where
  | compileFailed (msg : String)
  | extractClosureFailed (msg : String)
  | extractConvertFailed (msg : String)
  | replayFailed (msg : String)
  | lowerValidateFailed (failedNodes : List (Nat × LowerCertificate.LowerRule))
  | machineValidateFailed
  | imageCheckFailed
  deriving DecidableEq, Repr

/-- Read-only closure discovery with an explicit budget for bounded diagnostic probes. -/
def diagnoseStrictClosure (env : Environment) (entry : Name)
    (budget : Nat := LowerExtract.defaultClosureBudget) : Except StrictStageError (List Name) :=
  (LowerExtract.extractClosure env entry budget).mapError
    StrictStageError.extractClosureFailed

/-- Closure discovery is checked separately. All subsequent extraction errors are conversion errors.
The authoritative extractor still supplies the source, rodata, and source-program check. -/
def diagnoseStrictExtract (env : Environment) (entry : Name) :
    Except StrictStageError (LowerSource.MonoProgram × LowerSemantics.MonoRodata) := do
  if LowerExtract.modeledPrimitive entry then
    throw (.extractConvertFailed "primitive entry")
  let _ ← diagnoseStrictClosure env entry
  (LowerExtract.extractForLower env entry).mapError StrictStageError.extractConvertFailed

/-- Replay uses exactly the production replay implementation, budget, root state, and bindings. -/
def diagnoseStrictReplay (entry : Name) (p : Program)
    (m : LowerSource.MonoProgram) (ro : LowerSemantics.MonoRodata) :
    Except StrictStageError LowerEvidence :=
  (LowerTrace.emitRaw entry p m ro).mapError StrictStageError.replayFailed

/-- Exact rejected node IDs paired with their actual rules, in certificate order.
Global root, helper, source, CFG, rodata, or link failures may reject with no rejected local nodes. -/
def strictFailedLowerNodes (p : Program) (ev : LowerEvidence) :
    List (Nat × LowerCertificate.LowerRule) :=
  let ctx : LowerCertificate.LowerCtx := ⟨ev.monoProg, ev.rodata, p, ev.lowerCert⟩
  ev.lowerCert.nodes.toList.filterMap fun n =>
    if LowerEndToEnd.validateLowerNode ctx n ||
        (LowerABIEndToEnd.validateLowerNodeABI ctx n && LowerABIEndToEnd.checkABICoreFacts ctx n) then
      none else some (n.id, n.rule)

/-- Read-only independent validators, also usable on deliberately mutated diagnostic fixtures. -/
def diagnoseStrictValidate (r : CertifiedCompileResult) (ev : LowerEvidence) :
    Except StrictStageError CertifiedCompileResult :=
  if LowerABIEndToEnd.validateLowerProgramABI ev.monoProg ev.rodata r.rawProg ev.lowerCert then
    if OptimizeProofs.validateOptProgram r.rawProg r.optProg r.optCert then
      if ProgramEndToEnd.validateMachineProgram r.optProg r.entryCert r.helperCerts then
        if CertifiedElf.checkCertifiedImage r then
          .ok { r with lowerEvidence? := some ev, translationValid := true }
        else .error .imageCheckFailed
      else .error .machineValidateFailed
    else .error (.compileFailed "optimizer validation failed")
  else .error (.lowerValidateFailed (strictFailedLowerNodes r.rawProg ev))

/-- Read-only strict compilation diagnostics. No production lowering, replay, or validator is changed.
Core compilation errors retain their original message. Later checks report the first rejected stage. -/
def diagnoseStrict (env : Environment) (entry : Name) (opts : CompileOptions := {}) :
    Except StrictStageError CertifiedCompileResult := do
  let r ← (compileEntrypointCertifiedCore env entry false).mapError StrictStageError.compileFailed
  let (m, ro) ← diagnoseStrictExtract env entry
  let ev ← diagnoseStrictReplay entry (r.withOptions opts).rawProg m ro
  diagnoseStrictValidate (r.withOptions opts) ev

theorem diagnoseStrictExtract_ok (env : Environment) (entry : Name)
    (m : LowerSource.MonoProgram) (ro : LowerSemantics.MonoRodata)
    (h : diagnoseStrictExtract env entry = .ok (m, ro)) :
    LowerExtract.extractForLower env entry = .ok (m, ro) := by
  unfold diagnoseStrictExtract diagnoseStrictClosure at h
  split at h
  · cases h
  · cases hc : LowerExtract.extractClosure env entry LowerExtract.defaultClosureBudget with
    | error msg => simp [hc, Except.mapError, bind, Except.bind] at h
    | ok names =>
      simp only [hc, Except.mapError, bind, Except.bind] at h
      cases hx : LowerExtract.extractForLower env entry with
      | error msg => simp [hx] at h
      | ok pair =>
        simp only [hx, Except.ok.injEq] at h
        exact h ▸ rfl

/-- Staged replay and independent validation reconstruct the original authoritative emitter. -/
theorem diagnoseStrictReplay_emit (env : Environment) (entry : Name) (p : Program)
    (m : LowerSource.MonoProgram) (ro : LowerSemantics.MonoRodata) (ev : LowerEvidence)
    (hx : LowerExtract.extractForLower env entry = .ok (m, ro))
    (hr : diagnoseStrictReplay entry p m ro = .ok ev)
    (hv : LowerABIEndToEnd.validateLowerProgramABI ev.monoProg ev.rodata p ev.lowerCert = true) :
    LowerTrace.emit env entry p = .ok ev := by
  unfold diagnoseStrictReplay at hr
  cases he : LowerTrace.emitRaw entry p m ro with
  | error msg => simp [he, Except.mapError] at hr
  | ok raw =>
    simp only [he, Except.mapError, Except.ok.injEq] at hr
    subst ev
    simp only [LowerTrace.emit, hx, bind, Except.bind, he, hv, ↓reduceIte, pure, Except.pure]

/-- Diagnostic success is exactly an unchanged strict success, including its entire result. -/
theorem diagnoseStrict_implies_strict_ok (env : Environment) (entry : Name) (opts : CompileOptions)
    (r : CertifiedCompileResult) (h : diagnoseStrict env entry opts = .ok r) :
    compileEntrypointCertifiedStrict env entry opts = .ok r := by
  unfold diagnoseStrict at h
  cases hc : compileEntrypointCertifiedCore env entry false with
  | error msg => simp [hc, Except.mapError, bind, Except.bind] at h
  | ok c =>
    simp only [hc, Except.mapError, bind, Except.bind] at h
    cases hx : diagnoseStrictExtract env entry with
    | error msg => simp [hx] at h
    | ok pair =>
      rcases pair with ⟨m, ro⟩
      simp only [hx] at h
      cases hr : diagnoseStrictReplay entry (c.withOptions opts).rawProg m ro with
      | error msg => simp [hr] at h
      | ok ev =>
        simp only [hr] at h
        unfold diagnoseStrictValidate at h
        split at h
        · rename_i hl
          split at h
          · split at h
            · rename_i hm
              split at h
              · rename_i hi
                have he := diagnoseStrictReplay_emit env entry _ m ro ev
                  (diagnoseStrictExtract_ok env entry m ro hx) hr hl
                unfold compileEntrypointCertifiedStrict compileEntrypointCertifiedWith
                simp only [CertificationMode.checkStaticSpills]
                simp only [hc, bind, Except.bind, he, Except.mapError]
                simp only [hm, hi, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                cases h
                rfl
              · cases h
            · cases h
          · cases h
        · cases h

def CertifiedCompileResult.formatCertStats (r : CertifiedCompileResult) : String :=
  r.toCompileResult.formatStats ++
  "\n  ELF verify   : PASSED (sBPF v3 headers, load segments, and .text roundtrip)" ++
  (if r.translationValid then "\n  translation  : CERTIFIED (validateLowerProgramABI = true)"
    else "\n  translation  : UNVERIFIED (compatibility mode)") ++
  s!"\n  lower cert   : CERTIFIED (certifyLoweredProg = {r.lowerValid})" ++
  s!"\n  opt cert     : CERTIFIED (validateOptProgram = {r.optValid}, {r.optStepsCount} verified pass steps)" ++
  s!"\n  refinement   : CERTIFIED (validateProgramRefinement = {r.refinementValid}," ++
    s!" shipped ELF = certified pre-peephole ELF = {r.elfBytes.size} B, 0 unverified peephole rewrites)"

end LeanSVM.Compiler

namespace LeanSVM.Compiler.Proofs

open LeanSVM.Compiler ProgramRefinement LeanSVM.SBPF

/-- Compatibility performs exactly the original core compilation and presentation update. -/
theorem compileEntrypointCertified_compat_core (env : Lean.Environment) (entry : Lean.Name)
    (opts : CompileOptions) :
    compileEntrypointCertified env entry opts =
      (compileEntrypointCertifiedCore env entry).map (fun r => r.withOptions opts) := by
  unfold compileEntrypointCertified compileEntrypointCertifiedWith
  simp only [CertificationMode.checkStaticSpills]
  cases compileEntrypointCertifiedCore env entry
  all_goals rfl

/-- All existing guarantees survive policy and presentation changes. -/
theorem compileEntrypointCertifiedWith_facts
    (mode : CertificationMode) (env : Lean.Environment) (entry : Lean.Name) (opts : CompileOptions)
    (r : CertifiedCompileResult) (h : compileEntrypointCertifiedWith mode env entry opts = .ok r) :
    ∃ c, compileEntrypointCertifiedCore env entry
        mode.checkStaticSpills = .ok c ∧
      r.rawProg = c.rawProg ∧ r.optProg = c.optProg ∧ r.optCert = c.optCert ∧
      r.entryCert = c.entryCert ∧ r.helperCerts = c.helperCerts ∧
      r.insns = c.insns ∧ r.elfBytes = c.elfBytes ∧
      r.prePeepholeInsns = c.prePeepholeInsns ∧ r.prePeepholeElf = c.prePeepholeElf ∧
      r.lowerValid = c.lowerValid ∧ r.optValid = c.optValid ∧ r.refinementValid = c.refinementValid := by
  unfold compileEntrypointCertifiedWith at h
  cases hc : compileEntrypointCertifiedCore env entry
      mode.checkStaticSpills with
  | error msg => simp [hc, bind, Except.bind] at h
  | ok c =>
    simp only [hc, bind, Except.bind] at h
    cases mode with
    | compat =>
      cases h
      exact ⟨c, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | strict =>
      dsimp only at h
      cases hev : LowerTrace.emit env entry (c.withOptions opts).rawProg with
      | error msg => simp [hev, Except.mapError] at h
      | ok ev =>
        simp only [hev, Except.mapError] at h
        split at h
        · cases h
        · split at h
          · cases h
          · cases h
            exact ⟨c, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem compileEntrypointCertifiedWith_certifies_all
    (mode : CertificationMode) (env : Lean.Environment) (entryName : Lean.Name) (opts : CompileOptions)
    (r : CertifiedCompileResult)
    (h : compileEntrypointCertifiedWith mode env entryName opts = .ok r) :
    OptimizeProofs.certifyLoweredProg r.rawProg = true ∧
    OptimizeProofs.validateOptProgram r.rawProg r.optProg r.optCert = true ∧
    ProgramRefinement.validateProgramRefinement r.optProg r.entryCert r.helperCerts = true ∧
    ((∀ fuel inputPtr mem sp ro env0 rv mem' env',
        ProgramRefinement.evalIRProg r.rawProg CompileProofs.solanaSyscallSem
          fuel inputPtr mem sp ro env0 = .halted rv mem' env' →
        ∃ fuel', ProgramRefinement.evalIRProg r.optProg CompileProofs.solanaSyscallSem
          fuel' inputPtr mem sp ro env0 = .halted rv mem' env') ∧
     (∀ fuel inputPtr mem sp ro env0 rv mem' env',
        ProgramRefinement.evalIRProg r.optProg CompileProofs.solanaSyscallSem
          fuel inputPtr mem sp ro env0 = .halted rv mem' env' →
        ∃ fuel', ProgramRefinement.evalIRProg r.rawProg CompileProofs.solanaSyscallSem
          fuel' inputPtr mem sp ro env0 = .halted rv mem' env') ∧
     r.rawProg.rodata = r.optProg.rodata ∧
     r.rawProg.entry.stackAllocBytes = r.optProg.entry.stackAllocBytes) := by
  obtain ⟨c, hc, hraw, hopt, hcert, hec, hhs, hi, he, hpi, hpe, hl, ho, hr⟩ :=
    compileEntrypointCertifiedWith_facts mode env entryName opts r h
  rw [hraw, hopt, hcert, hec, hhs]
  exact (compileEntrypointCertifiedCore_facts env entryName c hc).1

theorem compileEntrypointCertified_certifies_all
    (env : Lean.Environment) (entryName : Lean.Name) (opts : CompileOptions)
    (r : CertifiedCompileResult)
    (h : compileEntrypointCertified env entryName opts = .ok r) :
    OptimizeProofs.certifyLoweredProg r.rawProg = true ∧
    OptimizeProofs.validateOptProgram r.rawProg r.optProg r.optCert = true ∧
    ProgramRefinement.validateProgramRefinement r.optProg r.entryCert r.helperCerts = true ∧
    ((∀ fuel inputPtr mem sp ro env0 rv mem' env',
        ProgramRefinement.evalIRProg r.rawProg CompileProofs.solanaSyscallSem
          fuel inputPtr mem sp ro env0 = .halted rv mem' env' →
        ∃ fuel', ProgramRefinement.evalIRProg r.optProg CompileProofs.solanaSyscallSem
          fuel' inputPtr mem sp ro env0 = .halted rv mem' env') ∧
     (∀ fuel inputPtr mem sp ro env0 rv mem' env',
        ProgramRefinement.evalIRProg r.optProg CompileProofs.solanaSyscallSem
          fuel inputPtr mem sp ro env0 = .halted rv mem' env' →
        ∃ fuel', ProgramRefinement.evalIRProg r.rawProg CompileProofs.solanaSyscallSem
          fuel' inputPtr mem sp ro env0 = .halted rv mem' env') ∧
     r.rawProg.rodata = r.optProg.rodata ∧
     r.rawProg.entry.stackAllocBytes = r.optProg.entry.stackAllocBytes) := by
  exact compileEntrypointCertifiedWith_certifies_all .compat env entryName opts r h

/-- **THEOREM (`compileEntrypointCertified` Enforces the `.rodata` Table Certificate)** (lean-svm#47):
    whenever `compileEntrypointCertified env entryName opts = .ok r`, the certified optimized
    program passes `checkRodataCert` against the table certificate recorded by `Lower`. By
    `checkRodataCert_sound`, every `.rodataLoad sz _ _ roOff n` in the shipped program then reads a
    `stride`-aligned span `[roOff, roOff + n * stride)` inside `r.optProg.rodata`, with
    `0 < n ≤ 2^31 - 1` and a pool of at most `2^31` bytes. -/
theorem compileEntrypointCertified_certifies_rodata
    (env : Lean.Environment) (entryName : Lean.Name) (opts : CompileOptions)
    (r : CertifiedCompileResult)
    (h : compileEntrypointCertified env entryName opts = .ok r) :
    checkRodataCert r.optProg r.rawProg.rodataTables = true := by
  obtain ⟨c, hc, hraw, hopt, hcert, hec, hhs, hi, he, hpi, hpe, hl, ho, hr⟩ :=
    compileEntrypointCertifiedWith_facts .compat env entryName opts r h
  rw [hraw, hopt]
  exact (compileEntrypointCertifiedCore_facts env entryName c hc).2.1

/-- Strict success carries accepted, source-bound lowering evidence and its semantic refinement. -/
theorem compileEntrypointCertified_certifies_lower
    (env : Lean.Environment) (entry : Lean.Name) (opts : CompileOptions)
    (r : CertifiedCompileResult)
    (h : compileEntrypointCertifiedStrict env entry opts = .ok r) :
    ∃ ev : LowerEvidence,
      r.lowerEvidence? = some ev ∧ r.translationValid = true ∧
      LowerExtract.extractForLower env entry = .ok (ev.monoProg, ev.rodata) ∧
      LowerABIEndToEnd.validateLowerProgramABI ev.monoProg ev.rodata r.rawProg ev.lowerCert = true ∧
      (∀ priv, LowerABIEndToEnd.ReachableScratch priv ⟨ev.monoProg, ev.rodata, r.rawProg, ev.lowerCert⟩ →
        (∀ x s, LowerSemantics.MonoStepStar ev.monoProg ev.rodata
          (LowerSemantics.MonoState.init ev.monoProg x) s →
          LowerMemory.LoadsOutsidePrivate { x with privateRegion := priv x } s) →
        LowerScratchObs.LowerRefinesOutside priv ev.monoProg ev.rodata r.rawProg) := by
  unfold compileEntrypointCertifiedStrict compileEntrypointCertifiedWith at h
  simp only [CertificationMode.checkStaticSpills] at h
  cases hc : compileEntrypointCertifiedCore env entry false with
  | error msg => simp [hc, bind, Except.bind] at h
  | ok c =>
    simp only [hc, bind, Except.bind] at h
    cases hev : LowerTrace.emit env entry (c.withOptions opts).rawProg with
    | error msg => simp [hev, Except.mapError] at h
    | ok ev =>
      simp only [hev, Except.mapError] at h
      split at h
      · cases h
      · split at h
        · cases h
        · cases h
          have hv := LowerTrace.emit_valid env entry _ ev hev
          exact ⟨ev, rfl, rfl, LowerTrace.emit_extracted env entry _ ev hev, hv,
            fun priv hs ha => LowerABIEndToEnd.validateLowerProgramABI_sound _ _ _ _ priv hv hs ha⟩

end LeanSVM.Compiler.Proofs

namespace LeanSVM.Compiler.CertifiedEmission
/-- **THEOREM (certified emission is exact)**: a successful `compileEntrypointCertified` ships the
    certified pre-peephole instructions and ELF, all validity flags hold, and the instructions are
    exactly `certifiedInsns` of the optimized program and its certificates. -/
theorem certified_emission_exact (e : Lean.Environment) (n : Lean.Name) (o : CompileOptions)
    (r : CertifiedCompileResult) (h : compileEntrypointCertified e n o = .ok r) :
    r.insns = r.prePeepholeInsns ∧ r.elfBytes = r.prePeepholeElf ∧ r.lowerValid = true ∧
      r.optValid = true ∧ r.refinementValid = true ∧
      r.insns = certifiedInsns r.optProg r.entryCert r.helperCerts := by
  obtain ⟨c, hc, hraw, hopt, hcert, hec, hhs, hi, he, hpi, hpe, hl, ho, hr⟩ :=
    Proofs.compileEntrypointCertifiedWith_facts .compat e n o r h
  rw [hi, he, hpi, hpe, hl, ho, hr, hopt, hec, hhs]
  exact (Proofs.compileEntrypointCertifiedCore_facts e n c hc).2.2

end LeanSVM.Compiler.CertifiedEmission

namespace LeanSVM.Compiler.CertifiedElf
open CertifiedEmission
/-- Connect the image certificate to the exact certificate-ordered emission theorem. The
compilation hypothesis ties the checked instruction array to the certified code generator.
-/
theorem certifiedImage_of_certifiedCompile (e : Lean.Environment) (n : Lean.Name)
    (o : CompileOptions) (r : CertifiedCompileResult)
    (hc : compileEntrypointCertified e n o = .ok r) (hi : checkCertifiedImage r = true) :
    CertifiedImage r.elfBytes (certifiedInsns r.optProg r.entryCert r.helperCerts)
      r.optProg.rodata := by
  have hexact := certified_emission_exact e n o r hc
  have himage := checkCertifiedImage_sound r hi
  rw [hexact.2.2.2.2.2] at himage
  exact himage

end LeanSVM.Compiler.CertifiedElf

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.Proofs.compileEntrypoint"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.CertifiedEmission."

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.diagnoseStrict"
