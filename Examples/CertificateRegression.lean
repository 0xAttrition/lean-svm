import Examples.Noop
import Examples.CertifiedCounter
import LeanSVM.Compiler.CertificateArtifact

namespace Examples.CertificateRegression

open LeanSVM LeanSVM.Compiler
open CertificateArtifact CertifiedEndToEnd

open Lean Elab Term in
/-- Run both production compilations during elaboration, reifying only the resulting data. -/
elab "certificate_pair" n:ident : term => do
  let env ← getEnv
  let name ← realizeGlobalConstNoOverloadWithInfo n
  let quiet ← match compileEntrypointCertifiedStrict env name {} with
    | .error msg => throwError "quiet strict compilation: {msg}"
    | .ok r => pure r
  let verbose ← match compileEntrypointCertifiedStrict env name { dumpIR := true, dumpAsm := true } with
    | .error msg => throwError "verbose strict compilation: {msg}"
    | .ok r => pure r
  unless quiet.rawIrDump != verbose.rawIrDump && quiet.asmDump != verbose.asmDump do
    throwError "diagnostic options did not change the dumps"
  return toExpr (quiet, verbose.withOptions {})

/-- Actual checked-counter compilations, with opposite dump settings. -/
def counterData : CertifiedCompileResult × CertifiedCompileResult :=
  certificate_pair LowerTrace.checkedCounter

/-- Actual constant-success compilations, with opposite dump settings. -/
def constantData : CertifiedCompileResult × CertifiedCompileResult :=
  certificate_pair constantSuccess

def counterPair : CertifiedCompileResult × CertifiedCompileResult :=
  (counterData.1, counterData.2.withOptions { dumpIR := true, dumpAsm := true })

def constantPair : CertifiedCompileResult × CertifiedCompileResult :=
  (constantData.1, constantData.2.withOptions { dumpIR := true, dumpAsm := true })

theorem counter_dumps :
    counterPair.1.rawIrDump ≠ counterPair.2.rawIrDump ∧
      counterPair.1.optIrDump ≠ counterPair.2.optIrDump ∧ counterPair.1.asmDump ≠ counterPair.2.asmDump := by
  decide +kernel

theorem constant_dumps :
    constantPair.1.rawIrDump ≠ constantPair.2.rawIrDump ∧ constantPair.1.asmDump ≠ constantPair.2.asmDump := by
  decide +kernel

theorem counter_presentation :
    counterPair.2 = counterPair.1.withOptions { dumpIR := true, dumpAsm := true } := rfl

theorem constant_presentation :
    constantPair.2 = constantPair.1.withOptions { dumpIR := true, dumpAsm := true } := rfl

/-- Both real strict results have accepted evidence and image validation. -/
theorem counter_quiet : counterPair.1 = checkedResult := rfl

theorem counter_evidence : counterPair.1.lowerEvidence? = some checkedEvidence := rfl

theorem counter_accepted : canIssue counterPair.1 = true := by
  simp only [canIssue, show counterPair.1.translationValid = true from rfl,
    ↓reduceIte, counter_evidence, ofResult]
  rw [counter_quiet, checked_accepts.2.1, checked_accepts.2.2, ← checked_emits]
  decide +kernel

theorem constant_quiet : constantPair.1 = constantResult := rfl

theorem constant_evidence : constantPair.1.lowerEvidence? = some constantEvidence := rfl

theorem constant_accepted : canIssue constantPair.1 = true := by
  simp only [canIssue, show constantPair.1.translationValid = true from rfl,
    ↓reduceIte, constant_evidence, ofResult]
  rw [constant_quiet, constant_accepts.1, constant_accepts.2, ← constant_emits]
  decide +kernel

/-- ELF, instructions, complete sidecar, and actual ELF SHA-256 ignore diagnostic options. -/
theorem counter_reproducible :
    counterPair.1.elfBytes = counterPair.2.elfBytes ∧ counterPair.1.insns = counterPair.2.insns ∧
      certificateBytes counterPair.1 = certificateBytes counterPair.2 ∧
      CertificateSHA256.sha256 counterPair.1.elfBytes = CertificateSHA256.sha256 counterPair.2.elfBytes := by
  rw [counter_presentation]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem constant_reproducible :
    constantPair.1.elfBytes = constantPair.2.elfBytes ∧ constantPair.1.insns = constantPair.2.insns ∧
      certificateBytes constantPair.1 = certificateBytes constantPair.2 := by
  rw [constant_presentation]
  exact ⟨rfl, rfl, rfl⟩

/-- Each opposite-dump certificate verifies against the other real compiler result. -/
theorem counter_cross_check :
    checkCertificate counterPair.1 (certificateBytes counterPair.2) = true ∧
      checkCertificate counterPair.2 (certificateBytes counterPair.1) = true := by
  rw [counter_presentation]
  constructor
  · exact checkCertificate_self _ counter_accepted
  · exact checkCertificate_self _ counter_accepted

theorem constant_cross_check :
    checkCertificate constantPair.1 (certificateBytes constantPair.2) = true ∧
      checkCertificate constantPair.2 (certificateBytes constantPair.1) = true := by
  rw [constant_presentation]
  constructor
  · exact checkCertificate_self _ constant_accepted
  · exact checkCertificate_self _ constant_accepted

/-- Corrupt exactly the first ELF byte of the real checked counter. -/
def badImage : CertifiedCompileResult :=
  { counterPair.1 with elfBytes := counterPair.1.elfBytes.set! 0 0 }

/-- Corrupt one lowering node, retaining the entire original target and every other node. -/
def badLower : CertifiedCompileResult :=
  let r := counterPair.1
  { r with lowerEvidence? := r.lowerEvidence?.map fun ev =>
      { ev with lowerCert.nodes := ev.lowerCert.nodes.modify 0 fun n => { n with succs := [999] } } }

theorem bad_image_rejected :
    checkCertificate badImage (certificateBytes counterPair.2) = false := by
  have h : CertifiedElf.checkCertifiedImage badImage = false := by decide +kernel
  simp only [checkCertificate, canIssue, show badImage.translationValid = true from rfl,
    show badImage.lowerEvidence? = some checkedEvidence from rfl, ↓reduceIte, ofResult, h,
    Bool.and_false, Bool.false_and]

theorem bad_lower_rejected :
    checkCertificate badLower (certificateBytes counterPair.2) = false := by
  decide +kernel

/-- Removing the optimizer trace fails even with a freshly generated sidecar. -/
theorem missing_opt_trace_rejected :
    let r := { counterPair.1 with optCert.entryTrace := [] }
    canIssue r = false ∧ checkCertificate r (certificateBytes r) = false := by
  have h : OptimizeProofs.validateOptProgram counterPair.1.rawProg counterPair.1.optProg
      { counterPair.1.optCert with entryTrace := [] } = false := by
    decide +kernel
  simp only [checkCertificate, canIssue, show counterPair.1.translationValid = true from rfl,
    counter_evidence, ↓reduceIte, h, Bool.and_false, Bool.false_and]
  exact ⟨True.intro, True.intro⟩

/-- Another valid program's instructions and ELF cannot replace the certified emission. -/
theorem substituted_emission_rejected :
    let r := { counterPair.1 with insns := constantPair.1.insns, elfBytes := constantPair.1.elfBytes }
    canIssue r = false ∧ checkCertificate r (certificateBytes r) = false := by
  have h : (constantPair.1.insns == CertifiedEmission.certifiedInsns counterPair.1.optProg
      counterPair.1.entryCert counterPair.1.helperCerts) = false := by
    rw [counter_quiet, ← checked_emits]
    decide +kernel
  simp only [checkCertificate, canIssue, show counterPair.1.translationValid = true from rfl,
    counter_evidence, ↓reduceIte, h, Bool.and_false, Bool.false_and]
  exact ⟨True.intro, True.intro⟩

/-- Different real entrypoints cannot substitute sidecars, even with opposite dump settings. -/
theorem opposite_dump_mismatch :
    checkCertificate counterPair.1 (certificateBytes constantPair.2) = false := by
  simp only [checkCertificate, counter_accepted, Bool.true_and]
  decide +kernel

open Lean Elab Term in
/-- Reify the real compiler's digest as data, then verify it independently in the kernel. -/
elab "certificate_digest" n:ident : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo n
  let r ← match compileEntrypointCertifiedStrict (← getEnv) name {} with
    | .error msg => throwError "digest compilation: {msg}"
    | .ok r => pure r
  let digest := CertificateSHA256.sha256 r.elfBytes
  return mkApp (.const ``ByteArray.mk []) (toExpr digest.data)

def counterSHA256 : ByteArray := certificate_digest LowerTrace.checkedCounter

def constantSHA256 : ByteArray := certificate_digest constantSuccess

theorem counter_sha256_verified :
    CertificateSHA256.sha256 counterPair.1.elfBytes = counterSHA256 := by
  decide +kernel

theorem constant_sha256_verified :
    CertificateSHA256.sha256 constantPair.1.elfBytes = constantSHA256 := by
  decide +kernel

/-- The recorded digest belongs to the exact production image accepted by the image checker. -/
theorem counter_image_and_sha256 :
    CertifiedElf.CertifiedImage counterPair.1.elfBytes counterPair.1.insns counterPair.1.optProg.rodata ∧
      (mkManifest counterPair.1).elfSHA256 = counterSHA256 := by
  constructor
  · rw [counter_quiet]
    exact CertifiedElf.checkCertifiedImage_sound _ checked_accepts.2.2
  · exact counter_sha256_verified

/-- A one-byte production-image mutation changes its actual SHA-256 digest. -/
theorem corrupted_image_sha256_mismatch :
    (mkManifest badImage).elfSHA256 ≠ (mkManifest counterPair.2).elfSHA256 := by
  decide +kernel

/-- A one-node replay mutation changes the lowering-certificate SHA-256 digest. -/
theorem corrupted_lower_sha256_mismatch :
    (mkManifest badLower).lowerCertHash ≠ (mkManifest counterPair.2).lowerCertHash := by
  decide +kernel

/-- Opposite dump options cannot conceal substitution of a different production ELF. -/
theorem opposite_dump_sha256_mismatch :
    (mkManifest counterPair.1).elfSHA256 ≠ (mkManifest constantPair.2).elfSHA256 := by
  decide +kernel

/-- The artifact binds the actual extracted source and immutable rodata. -/
theorem counter_source_bound :
    (mkManifest counterPair.1).sourceSHA256 = CertificateSHA256.sha256
      (CertificateCanonical.encodeMonoSource checkedEvidence.monoProg checkedEvidence.rodata) := rfl

theorem constant_image_and_sha256 :
    CertifiedElf.CertifiedImage constantPair.1.elfBytes constantPair.1.insns constantPair.1.optProg.rodata ∧
      (mkManifest constantPair.1).elfSHA256 = constantSHA256 := by
  constructor
  · rw [constant_quiet]
    exact CertifiedElf.checkCertifiedImage_sound _ constant_accepts.2
  · exact constant_sha256_verified

/-- Removing strict source evidence fails closed even with the original strict sidecar. -/
theorem missing_strict_evidence_rejected :
    checkCertificate { counterPair.1 with lowerEvidence? := none } (certificateBytes counterPair.2) = false := by
  decide +kernel

/-- Legacy results explicitly advertise the compatibility policy and absent source evidence. -/
theorem legacy_policy_explicit :
    (ofResult Legacy.exampleResult).mode = .compat ∧
      (ofResult Legacy.exampleResult).evidencePresent = false ∧
      (ofResult Legacy.exampleResult).translationValid = false := by
  decide +kernel

/-- Whole-program kernel acceptance for the six-node, two-constructor inline body. -/
theorem multinode_inline_accepted :
    let ctx := LowerInline.multiCtx
    LowerEndToEnd.validateLowerProgram ctx.source ctx.rodata ctx.target ctx.cert = true := by
  decide

/-- Accepted multi-node inlining composes to source-to-IR refinement. -/
theorem multinode_inline_refines :
    LowerSemantics.LowerRefines LowerInline.multiSource [] LowerInline.multiTarget :=
  LowerEndToEnd.validateLowerProgram_sound _ _ _ _ multinode_inline_accepted

/-- The two constructors and the caller continuation execute successfully for every input. -/
theorem multinode_inline_source_halts (x : LowerObservation.Input) :
    LowerSemantics.MonoHalts LowerInline.multiSource [] x ⟨0, x.initMem, x.hostState⟩ := by
  refine .step (.letCall rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.retFrame rfl) ?_
  refine .step (.letVal rfl) ?_
  exact .step (.retTop rfl) (.refl _)

/-- Non-vacuous source-to-IR execution through the complete multi-node inline body. -/
theorem multinode_inline_end_to_end (x : LowerObservation.Input) :
    ∃ z, LowerObservation.IRHalts LowerInline.multiTarget x z ∧
      LowerObservation.ObsEq x ⟨0, x.initMem, x.hostState⟩ z :=
  multinode_inline_refines x _ (multinode_inline_source_halts x)

/-- The return-edge mutation retains valid links but fails independent node validation. -/
theorem multinode_inline_mutation_rejected :
    let ctx := LowerInline.multiBadCtx
    LowerCertificate.checkNodeLinks ctx = true ∧
      LowerEndToEnd.validateLowerProgram ctx.source ctx.rodata ctx.target ctx.cert = false := by
  decide

/-- Two real strict compilations of the production Noop entrypoint. -/
def noopData : CertifiedCompileResult × CertifiedCompileResult :=
  certificate_pair Examples.Noop.entrypoint

def noopResult : CertifiedCompileResult := noopData.1

def noopEvidence : LowerEvidence := noopResult.lowerEvidence?.getD checkedEvidence

/-- The smallest production ELF has the six-node inline certificate, with strict evidence. -/
theorem noop_shape :
    noopResult.elfBytes.size = 352 ∧ noopEvidence.lowerCert.nodes.size = 6 ∧
      noopResult.lowerEvidence? = some noopEvidence ∧ noopResult.translationValid = true := by
  constructor
  · decide +kernel
  · constructor
    · decide +kernel
    · exact ⟨rfl, rfl⟩

/-- Reified compiler data is accepted by each independent kernel checker. -/
theorem noop_checks :
    LowerEndToEnd.validateLowerProgram noopEvidence.monoProg noopEvidence.rodata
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

/-- Symbolic execution of the actual extracted entry, including the local helper call. -/
theorem noop_mono_halts (x : LowerObservation.Input) :
    LowerSemantics.MonoHalts noopEvidence.monoProg noopEvidence.rodata x
      ⟨0, x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.letCall rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.retFrame rfl) ?_
  exact .step (.retTop rfl) (.refl _)

/-- The real Solana handler corresponds for arbitrary pointers and runtime snapshots. -/
theorem noop_correspondence :
    EntrypointSemantics.SourceCorrespondence Examples.Noop.entrypoint
      noopEvidence.monoProg noopEvidence.rodata := by
  intro x s hi code s' hr
  rw [Examples.Noop.noop_always_succeeds] at hr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr.symm
  exact ⟨⟨0, x.initMem, x.hostState⟩, noop_mono_halts x,
    EntrypointSemantics.OutputRep.of_exact rfl hi.2.2 hi.1⟩

/-- Instantiate the public strict compiler theorem with concrete Noop source correspondence. -/
theorem noop_compile_refines (env : Lean.Environment) (opts : CompileOptions)
    (hc : compileEntrypointCertifiedStrict env ``Examples.Noop.entrypoint opts = .ok noopResult)
    {x : LowerObservation.Input} {s : SvmState}
    (ha : ProgramEndToEnd.MachineAdmissible noopResult.optProg noopResult.entryCert noopResult.helperCerts x)
    (hi : EntrypointSemantics.InputRep x s) :
    CertifiedElf.CertifiedImage noopResult.elfBytes noopResult.insns noopResult.optProg.rodata ∧
      ∃ z, ProgramMachine.MachineHalts noopResult.insns noopResult.optProg.rodata x z ∧
        EntrypointSemantics.OutputRep x z 0 s :=
  compileEntrypointCertified_refines env _ opts noopResult hc noop_shape.2.2.1 noop_correspondence
    (Or.inl noop_checks.1) ha (fun _ h => h) hi
    (Examples.Noop.noop_always_succeeds x.ptr s)

/-- Noop's exact production instruction sequence is the independently certified emission. -/
theorem noop_emits :
    noopResult.insns =
      CertifiedEmission.certifiedInsns noopResult.optProg noopResult.entryCert noopResult.helperCerts := by
  cbv

/-- Refinement of the reified strict output does not require a compiler-success hypothesis. -/
theorem noop_refines {x : LowerObservation.Input} {s : SvmState}
    (ha : ProgramEndToEnd.MachineAdmissible noopResult.optProg noopResult.entryCert noopResult.helperCerts x)
    (hi : EntrypointSemantics.InputRep x s) :
    CertifiedElf.CertifiedImage noopResult.elfBytes noopResult.insns noopResult.optProg.rodata ∧
      ∃ z, ProgramMachine.MachineHalts noopResult.insns noopResult.optProg.rodata x z ∧
        EntrypointSemantics.OutputRep x z 0 s := by
  rw [noop_emits]
  exact CertifiedIR.entrypoint_to_certifiedImage_refines noop_correspondence
    (LowerEndToEnd.validateLowerProgram_sound _ _ _ _ noop_checks.1)
    noop_checks.2.1 noop_checks.2.2.1 noop_checks.2.2.2 rfl noop_emits rfl ha hi
    (Examples.Noop.noop_always_succeeds x.ptr s)

/-- Opposite diagnostic settings preserve the complete strict result after normalization. -/
theorem noop_reproducible : noopData.2 = noopResult := rfl

/-- Noop's canonical sidecar may be issued only with all compiler evidence accepted. -/
theorem noop_accepted : canIssue noopResult = true := by
  simp only [canIssue, noop_shape.2.2.2, ↓reduceIte, noop_shape.2.2.1, ofResult]
  have hl : LowerABIEndToEnd.validateLowerProgramABI noopEvidence.monoProg noopEvidence.rodata
      noopResult.rawProg noopEvidence.lowerCert = true :=
    Bool.or_eq_true_iff.mpr (Or.inl noop_checks.1)
  rw [hl, noop_checks.2.1, noop_checks.2.2.1, noop_checks.2.2.2, ← noop_emits]
  decide +kernel

def noopSHA256 : ByteArray := certificate_digest Examples.Noop.entrypoint

/-- Independently verify the digest of the exact 352-byte ELF in the kernel. -/
theorem noop_sha256_verified : CertificateSHA256.sha256 noopResult.elfBytes = noopSHA256 := by
  decide +kernel

/-- Both real compilations reproduce the ELF, instructions, canonical sidecar and SHA-256. -/
theorem noop_sidecar_reproducible :
    noopData.1.elfBytes = noopData.2.elfBytes ∧ noopData.1.insns = noopData.2.insns ∧
      certificateBytes noopData.1 = certificateBytes noopData.2 ∧
      (mkManifest noopData.1).elfSHA256 = noopSHA256 ∧
      checkCertificate noopData.2 (certificateBytes noopData.1) = true := by
  rw [noop_reproducible]
  exact ⟨rfl, rfl, rfl, noop_sha256_verified, checkCertificate_self _ noop_accepted⟩

-- Re-export the universal compiler theorem alongside its production witnesses.
export LeanSVM.Compiler (compileEntrypointCertified_deterministic)

end Examples.CertificateRegression

#eval LeanSVM.Verify.Hygiene.auditNamespace "Examples.CertificateRegression."
