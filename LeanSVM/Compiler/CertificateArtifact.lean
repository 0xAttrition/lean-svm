import LeanSVM.Compiler.CertificateCanonical
import LeanSVM.Compiler.CertifyDriver

/-!
Version 2 sidecars bind compiled fields and the actual source-bound lowering evidence.
A fixed 16-byte header records the format, mode, evidence presence and validation flags,
followed by a version 2 canonical manifest. Compatibility artifacts explicitly mark source
translation as unverified. Diagnostic dumps and statistics never enter the artifact.
The `Legacy` namespace retains the version 1 external-payload format and its proofs.
-/

namespace LeanSVM.Compiler.CertificateArtifact.Legacy

open CertificateEncoding

/-- Bind the artifact payloads to their canonical SHA-256 digests. -/
def mkManifest (r : CertifiedCompileResult)
    (sourceBytes lowerCertBytes : ByteArray := ByteArray.empty) : CertificateManifest where
  version := 1
  entryName := r.entryName
  sourceSHA256 := CertificateSHA256.sha256 sourceBytes
  rawIRSHA256 := CertificateCanonical.hashProgram r.rawProg
  optIRSHA256 := CertificateCanonical.hashProgram r.optProg
  textSHA256 := CertificateCanonical.hashInsns r.insns
  rodataSHA256 := CertificateSHA256.sha256 r.optProg.rodata
  elfSHA256 := CertificateSHA256.sha256 r.elfBytes
  lowerCertHash := CertificateSHA256.sha256 lowerCertBytes
  optCertHash := CertificateCanonical.hashOptProgramCert r.optCert
  allocCertHash := CertificateCanonical.hashAllocCerts r.entryCert r.helperCerts

/-- Canonical bytes suitable for a certificate sidecar file. -/
def certificateBytes (r : CertifiedCompileResult)
    (sourceBytes lowerCertBytes : ByteArray := ByteArray.empty) : ByteArray :=
  encodeManifest (mkManifest r sourceBytes lowerCertBytes)

/-- Accept exactly the certificate bytes recomputed from the supplied artifacts. -/
def checkCertificate (r : CertifiedCompileResult) (bytes : ByteArray)
    (sourceBytes lowerCertBytes : ByteArray := ByteArray.empty) : Bool :=
  bytes.data == (certificateBytes r sourceBytes lowerCertBytes).data

/-- Write the same canonical bytes used by the checker. -/
def writeCertificate (path : System.FilePath) (r : CertifiedCompileResult)
    (sourceBytes lowerCertBytes : ByteArray := ByteArray.empty) : IO Unit :=
  IO.FS.writeBinFile path (certificateBytes r sourceBytes lowerCertBytes)

/-- Only the entry name needs a length hypothesis: every digest has size 32. -/
theorem mkManifest_wellFormed (r : CertifiedCompileResult) (s l : ByteArray)
    (hname : r.entryName.toUTF8.size < 2 ^ 32) : (mkManifest r s l).WellFormed := by
  change ∀ b ∈ [r.entryName.toUTF8, CertificateSHA256.sha256 s,
    CertificateCanonical.hashProgram r.rawProg, CertificateCanonical.hashProgram r.optProg,
    CertificateCanonical.hashInsns r.insns, CertificateSHA256.sha256 r.optProg.rodata,
    CertificateSHA256.sha256 r.elfBytes, CertificateSHA256.sha256 l,
    CertificateCanonical.hashOptProgramCert r.optCert,
    CertificateCanonical.hashAllocCerts r.entryCert r.helperCerts], b.size < 256 ^ 4
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with h | h | h | h | h | h | h | h | h | h
  all_goals subst b
  all_goals first
    | exact hname
    | simpa only [CertificateSHA256.sha256_size, CertificateCanonical.hashProgram_size,
        CertificateCanonical.hashInsns_size, CertificateCanonical.hashOptProgramCert_size,
        CertificateCanonical.hashAllocCerts_size] using (show 32 < 256 ^ 4 by decide)

/-- The sidecar decodes to precisely the manifest constructed from the artifacts. -/
theorem decode_certificateBytes (r : CertifiedCompileResult) (s l : ByteArray)
    (hname : r.entryName.toUTF8.size < 2 ^ 32) :
    decodeManifest (certificateBytes r s l) = some (mkManifest r s l) :=
  decode_encode _ (mkManifest_wellFormed r s l hname)

/-- A successful check implies equality of the entire sidecar, without length assumptions. -/
theorem checkCertificate_sound (r : CertifiedCompileResult) (bytes s l : ByteArray)
    (h : checkCertificate r bytes s l = true) : bytes = certificateBytes r s l := by
  have hd : bytes.data = (certificateBytes r s l).data := by
    exact beq_iff_eq.mp h
  exact congrArg ByteArray.mk hd

/-- Every generated certificate passes its own checker. -/
theorem checkCertificate_self (r : CertifiedCompileResult) (s l : ByteArray) :
    checkCertificate r (certificateBytes r s l) s l = true := by
  simp [checkCertificate]

/-- Only the entry identity and compiled fields affect the artifact, never diagnostics or statistics.
    Entry equality is necessary because the manifest explicitly records the inherited string name. -/
theorem certificateBytes_deterministic (r₁ r₂ : CertifiedCompileResult) (s l : ByteArray)
    (hname : r₁.entryName = r₂.entryName)
    (hraw : r₁.rawProg = r₂.rawProg) (hopt : r₁.optProg = r₂.optProg)
    (hcert : r₁.optCert = r₂.optCert) (hentry : r₁.entryCert = r₂.entryCert)
    (hhelpers : r₁.helperCerts = r₂.helperCerts) (hinsns : r₁.insns = r₂.insns)
    (helf : r₁.elfBytes = r₂.elfBytes) : certificateBytes r₁ s l = certificateBytes r₂ s l := by
  simp only [certificateBytes, mkManifest, hname, hraw, hopt, hcert, hentry, hhelpers, hinsns, helf]

/-- Equal options give equal successful results of the pure certified compiler.
    The options contain `dumpIR` and `dumpAsm`, so equality of full results is stated
    under equal options rather than claiming those diagnostic fields are ignored. -/
theorem compileEntrypointCertified_deterministic_of_eq
    (env : Lean.Environment) (entryName : Lean.Name) (o₁ o₂ : CompileOptions)
    (r₁ r₂ : CertifiedCompileResult) (ho : o₁ = o₂)
    (h₁ : compileEntrypointCertified env entryName o₁ = .ok r₁)
    (h₂ : compileEntrypointCertified env entryName o₂ = .ok r₂) : r₁ = r₂ := by
  subst o₂
  rw [h₁] at h₂
  exact Except.ok.inj h₂

/-- Concrete artifact fixture with terminating IR and explicit certificates.
    This is a serialization witness, not a claim that arbitrary records pass compilation validation. -/
def exampleResult : CertifiedCompileResult where
  entryName := "entry"
  elfBytes := ⟨#[0]⟩
  insns := #[.alu64Imm .mov LeanSVM.SBPF.Reg.r0 7, .exit]
  insnCount := 2
  textBytes := 16
  rodataBytes := 1
  stackBytes := 0
  spillCount := 0
  elfSize := 1
  rawIrDump := ""
  optIrDump := ""
  asmDump := ""
  rawProg := CertificateCanonical.exampleProgram 0
  optProg := CertificateCanonical.exampleProgram 0
  optCert := ⟨[], #[], []⟩
  entryCert := CertificateCanonical.exampleFuncCert LeanSVM.SBPF.Reg.r0
  helperCerts := []
  prePeepholeInsns := #[.alu64Imm .mov LeanSVM.SBPF.Reg.r0 7, .exit]
  prePeepholeElf := ⟨#[0]⟩

/-- The concrete fixture passes the actual byte checker. -/
theorem example_check : checkCertificate exampleResult (certificateBytes exampleResult) = true :=
  checkCertificate_self _ _ _

/-- The concrete fixture also passes the actual manifest decoder. -/
theorem example_roundtrip :
    decodeManifest (certificateBytes exampleResult) = some (mkManifest exampleResult) :=
  decode_certificateBytes _ _ _ (by decide)

/-- Flip the low bit of the only ELF payload byte, retaining every other result field. -/
def tamperedResult : CertifiedCompileResult :=
  { exampleResult with elfBytes := exampleResult.elfBytes.set! 0 1 }

/-- Concrete SHA-256 separation, checked by the kernel without a collision assumption. -/
private theorem example_elf_digest_ne :
    CertificateSHA256.sha256 tamperedResult.elfBytes ≠
      CertificateSHA256.sha256 exampleResult.elfBytes := by
  intro h
  have hbyte := congrArg (fun b : ByteArray => b[0]!) h
  change (75 : UInt8) = 110 at hbyte
  contradiction

/-- A single flipped ELF byte is rejected by the real checker. -/
theorem example_tamper_detected :
    checkCertificate tamperedResult (certificateBytes exampleResult) = false := by
  cases hc : checkCertificate tamperedResult (certificateBytes exampleResult) with
  | false => rfl
  | true =>
    have he := checkCertificate_sound _ _ _ _ hc
    have hm := encodeManifest_injective _ _
      (mkManifest_wellFormed exampleResult ByteArray.empty ByteArray.empty (by decide))
      (mkManifest_wellFormed tamperedResult ByteArray.empty ByteArray.empty (by decide)) he
    have hd := congrArg CertificateManifest.elfSHA256 hm
    exact False.elim (example_elf_digest_ne hd.symm)

end LeanSVM.Compiler.CertificateArtifact.Legacy

namespace LeanSVM.Compiler

/-- Version 2 sidecar metadata. Compatibility artifacts explicitly carry absent source evidence. -/
structure CertificateArtifact where
  manifest : CertificateEncoding.CertificateManifest
  mode : CertificationMode
  evidencePresent : Bool
  translationValid : Bool
  lowerValid : Bool
  optValid : Bool
  refinementValid : Bool
  machineValid : Bool
  imageValid : Bool

namespace CertificateArtifact

/-- Bind actual source and replay evidence, rather than caller-selected payloads. -/
def mkManifest (r : CertifiedCompileResult) : CertificateEncoding.CertificateManifest :=
  let source := r.lowerEvidence?.map fun ev =>
    CertificateCanonical.encodeMonoSource ev.monoProg ev.rodata
  let lower := r.lowerEvidence?.map fun ev => CertificateCanonical.encodeLowerCert ev.lowerCert
  { Legacy.mkManifest r (source.getD ByteArray.empty) (lower.getD ByteArray.empty) with version := 2 }

/-- Validation flags are explicit metadata, separate from the wire-format version. -/
def ofResult (r : CertifiedCompileResult) : CertificateArtifact where
  manifest := mkManifest r
  mode := if r.translationValid then .strict else .compat
  evidencePresent := r.lowerEvidence?.isSome
  translationValid := r.translationValid
  lowerValid := r.lowerValid
  optValid := r.optValid
  refinementValid := r.refinementValid
  machineValid := ProgramEndToEnd.validateMachineProgram r.optProg r.entryCert r.helperCerts
  imageValid := CertifiedElf.checkCertifiedImage r

private def flag (b : Bool) : UInt8 := if b then 1 else 0

/-- Fixed versioned policy header followed by the canonical manifest. No dumps enter either part. -/
def certificateBytes (r : CertifiedCompileResult) : ByteArray :=
  let a := ofResult r
  ByteArray.mk #[76, 83, 86, 77, 65, 82, 84, 2,
    (if a.mode == .strict then 1 else 0), flag a.evidencePresent, flag a.translationValid,
    flag a.lowerValid, flag a.optValid, flag a.refinementValid, flag a.machineValid, flag a.imageValid] ++
    CertificateEncoding.encodeManifest a.manifest

/-- A strict artifact can only be issued for accepted lowering, machine and image evidence. -/
def canIssue (r : CertifiedCompileResult) : Bool :=
  if r.translationValid then
    match r.lowerEvidence? with
    | none => false
    | some ev =>
      LowerABIEndToEnd.validateLowerProgramABI ev.monoProg ev.rodata r.rawProg ev.lowerCert &&
        r.lowerValid && r.optValid && r.refinementValid &&
        (ofResult r).machineValid && (ofResult r).imageValid &&
        OptimizeProofs.validateOptProgram r.rawProg r.optProg r.optCert &&
        r.insns == CertifiedEmission.certifiedInsns r.optProg r.entryCert r.helperCerts
  else r.lowerEvidence?.isNone

/-- Recompute every digest and policy flag and compare the entire byte stream. -/
def checkCertificate (r : CertifiedCompileResult) (bytes : ByteArray) : Bool :=
  canIssue r && bytes.data == (certificateBytes r).data

/-- Fail closed before writing a strict sidecar whose replay evidence was lost or corrupted. -/
def writeCertificate (path : System.FilePath) (r : CertifiedCompileResult) : IO Unit := do
  unless canIssue r do
    throw (IO.userError "certificate issuance rejected: invalid or inconsistent evidence")
  IO.FS.writeBinFile path (certificateBytes r)

theorem checkCertificate_self (r : CertifiedCompileResult) (h : canIssue r = true) :
    checkCertificate r (certificateBytes r) = true := by
  simp [checkCertificate, h]

/-- Acceptance binds every byte, including the policy header and end of input. -/
theorem checkCertificate_sound (r : CertifiedCompileResult) (bytes : ByteArray)
    (h : checkCertificate r bytes = true) : bytes = certificateBytes r := by
  have hd : bytes.data = (certificateBytes r).data :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
  exact congrArg ByteArray.mk hd

/-- Strict issuance always carries an independently accepted lowering certificate. -/
theorem strict_evidence_required (r : CertifiedCompileResult)
    (ht : r.translationValid = true) (h : canIssue r = true) :
    ∃ ev, r.lowerEvidence? = some ev ∧
      LowerABIEndToEnd.validateLowerProgramABI ev.monoProg ev.rodata r.rawProg ev.lowerCert = true := by
  unfold canIssue at h
  rw [ht] at h
  simp only [↓reduceIte] at h
  cases he : r.lowerEvidence? with
  | none => simp [he] at h
  | some ev =>
    rw [he] at h
    simp only [Bool.and_eq_true] at h
    exact ⟨ev, rfl, h.1.1.1.1.1.1.1⟩

/-- Presentation updates preserve all serialized fields and issuance checks. -/
theorem certificateBytes_withOptions (r : CertifiedCompileResult) (opts : CompileOptions) :
    certificateBytes (r.withOptions opts) = certificateBytes r := rfl

/-- Canonical artifact emission is independent of both presentation choices. -/
theorem certificateBytes_deterministic (r : CertifiedCompileResult) (o₁ o₂ : CompileOptions) :
    certificateBytes (r.withOptions o₁) = certificateBytes (r.withOptions o₂) := rfl

/-- The policy computation is common to all diagnostic options. -/
theorem compile_withOptions (mode : CertificationMode) (env : Lean.Environment) (entry : Lean.Name)
    (opts : CompileOptions) :
    compileEntrypointCertifiedWith mode env entry opts =
      (compileEntrypointCertifiedWith mode env entry {}).map (fun r => r.withOptions opts) := by
  unfold compileEntrypointCertifiedWith
  cases hc : compileEntrypointCertifiedCore env entry
      mode.checkStaticSpills with
  | error msg => rfl
  | ok c =>
    dsimp only [bind, Except.bind]
    cases mode with
    | compat => rfl
    | strict =>
      dsimp only [CertifiedCompileResult.withOptions]
      cases hev : LowerTrace.emit env entry c.rawProg with
      | error msg => rfl
      | ok ev =>
        dsimp only [Except.mapError, bind, Except.bind, pure, Except.pure]
        simp only [CertifiedElf.checkCertifiedImage]
        by_cases hm : (!ProgramEndToEnd.validateMachineProgram c.optProg c.entryCert c.helperCerts) = true
        all_goals simp only [hm, ↓reduceIte, Except.map, throw]
        · rfl
        · by_cases hg : (!CertifiedElf.checkElfImage c.elfBytes c.insns c.optProg.rodata) = true
          all_goals simp only [hg, ↓reduceIte]
          all_goals rfl

/-- Dump-independent reproducibility of the ELF, instructions and complete evidence sidecar. -/
theorem compileEntrypointCertified_deterministic
    (env : Lean.Environment) (entry : Lean.Name) (mode : CertificationMode)
    (o₁ o₂ : CompileOptions) (r₁ r₂ : CertifiedCompileResult)
    (h₁ : compileEntrypointCertifiedWith mode env entry o₁ = .ok r₁)
    (h₂ : compileEntrypointCertifiedWith mode env entry o₂ = .ok r₂) :
    r₁.elfBytes = r₂.elfBytes ∧ r₁.insns = r₂.insns ∧ certificateBytes r₁ = certificateBytes r₂ := by
  rw [compile_withOptions] at h₁ h₂
  cases hc : compileEntrypointCertifiedWith mode env entry {} with
  | error msg => simp [hc, Except.map] at h₁
  | ok c =>
    simp only [hc, Except.map, Except.ok.injEq] at h₁ h₂
    subst r₁
    subst r₂
    exact ⟨rfl, rfl, certificateBytes_deterministic c o₁ o₂⟩

end CertificateArtifact
export CertificateArtifact (compileEntrypointCertified_deterministic)
end LeanSVM.Compiler

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.CertificateArtifact.")
