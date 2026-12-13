import LeanSVM.Compiler.CertifiedAdmissibility
import LeanSVM.Compiler.CertificateArtifact
import LeanSVM.Compiler.LowerABIEndToEnd

namespace Examples.StrictFallibleReplay

open LeanSVM LeanSVM.Compiler LowerSource LowerCertificate LowerABIEndToEnd

/-- EvilMatcher's wrapper/helper shape over account and instruction pointers supplied in the input.
    The fixture header holds account count, account data pointer and instruction-data pointer. -/
@[noinline] def handleEvil (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  let d ← rawLoadU64 (input + 8)
  let ix ← rawLoadU64 (input + 16)
  SolanaM.require (n != 0) Err.invalidInstructionData
  let attackMode ← rawLoadU64 (d + 48)
  let reqSeq ← rawLoadU64 (ix + 24)
  let maxQty ← rawLoadU64 (ix + 48)
  let markP ← rawLoadU64 (ix + 64)
  if attackMode == 0 then
    rawStoreU32 d 0x5445524D
    rawStoreU32 (d + 4) 0
    rawStoreU64 (d + 8) reqSeq
    rawStoreU64 (d + 16) markP
    rawStoreU64 (d + 24) (maxQty + 1)
  else if attackMode == 2 then
    rawStoreU32 d 0x5445524D
    rawStoreU32 (d + 4) 7
    rawStoreU64 (d + 8) reqSeq
    rawStoreU64 (d + 16) markP
    rawStoreU64 (d + 24) maxQty
  else
    SolanaM.fail 123

def evilEntry (input : Ptr) : SolanaM Unit := handleEvil (input + 8)

@[noinline] def packedHelper (a b c d e f : UInt64) : UInt64 := a + b + c + d + e + f

def packedEntry (input : Ptr) : SolanaM Unit := fun s =>
  rawStoreU64 input (packedHelper (input + 8) input input input input input) s

/-- Six scalar inputs plus a hidden result slot exercise the combined packed, tagged ABI. -/
@[noinline] def packedFallibleHelper (a b c d e f : UInt64) : SolanaM UInt64 := fun s =>
  if a == 0 then .err 123 s else .ok (a + b + c + d + e + f) s

def packedFallibleEntry (input : Ptr) : SolanaM Unit := fun s =>
  match packedFallibleHelper (input + 8) input input input input input s with
  | .ok value t => rawStoreU64 input value t
  | .err e t => .err e t

/-- No arithmetic prefix separates the source entry nodes from the helper call location. -/
def directEvilEntry (input : Ptr) : SolanaM Unit := handleEvil input

/-- Every packed position refers to the same source register. -/
def duplicatePackedEntry (input : Ptr) : SolanaM Unit := fun s =>
  rawStoreU64 input (packedHelper input input input input input input) s

@[noinline] def zeroArgFallibleHelper : SolanaM UInt64 := do
  let value ← rawLoadU64 8
  if value == 0 then SolanaM.fail 123 else pure value

def zeroArgFallibleEntry (input : Ptr) : SolanaM Unit := fun s =>
  match zeroArgFallibleHelper s with
  | .ok value t => rawStoreU64 input value t
  | .err e t => .err e t

@[noinline] def packedBoolHelper (a b c d e f : UInt64) : Bool := a + b + c == d + e + f

/-- A scalar zero-test immediately after a packed call is ordinary source control flow. -/
def packedBoolEntry (input : Ptr) : SolanaM Unit := fun s =>
  if packedBoolHelper input input input input input input then
    rawStoreU64 input 7 s
  else
    rawStoreU64 input 9 s

open Lean Elab Term in
elab "strict_fallible_fixture" n:ident : term => do
  let env ← getEnv
  let name ← realizeGlobalConstNoOverloadWithInfo n
  let p ← match lowerEntrypoint env name with
    | .ok p => pure p
    | .error msg => throwError "production lowering: {msg}"
  let (m, ro) ← match LowerExtract.extractForLower env name with
    | .ok pair => pure pair
    | .error msg => throwError "production extraction: {msg}"
  match LowerTrace.emitRaw name p m ro with
  | .ok ev => return toExpr (p, ev)
  | .error msg => throwError "production replay: {msg}"

def evilResult : Program × LowerEvidence := strict_fallible_fixture evilEntry
def packedResult : Program × LowerEvidence := strict_fallible_fixture packedEntry

def packedFallibleResult : Program × LowerEvidence := strict_fallible_fixture packedFallibleEntry

def directEvilResult : Program × LowerEvidence := strict_fallible_fixture directEvilEntry
def duplicatePackedResult : Program × LowerEvidence := strict_fallible_fixture duplicatePackedEntry
def zeroArgFallibleResult : Program × LowerEvidence := strict_fallible_fixture zeroArgFallibleEntry
def packedBoolResult : Program × LowerEvidence := strict_fallible_fixture packedBoolEntry

theorem direct_evil_accepted :
    validateLowerProgramABI directEvilResult.2.monoProg directEvilResult.2.rodata
      directEvilResult.1 directEvilResult.2.lowerCert = true := by decide +kernel

theorem duplicate_packed_accepted :
    validateLowerProgramABI duplicatePackedResult.2.monoProg duplicatePackedResult.2.rodata
      duplicatePackedResult.1 duplicatePackedResult.2.lowerCert = true := by decide +kernel

theorem zero_arg_fallible_accepted :
    validateLowerProgramABI zeroArgFallibleResult.2.monoProg zeroArgFallibleResult.2.rodata
      zeroArgFallibleResult.1 zeroArgFallibleResult.2.lowerCert = true := by decide +kernel

theorem packed_bool_accepted :
    validateLowerProgramABI packedBoolResult.2.monoProg packedBoolResult.2.rodata
      packedBoolResult.1 packedBoolResult.2.lowerCert = true := by decide +kernel

/-- Guard against a fixture silently losing either the packed call or its immediate zero-test. -/
theorem packed_bool_shape :
    packedBoolResult.2.lowerCert.nodes.toList.any (fun n =>
      n.rule == .argPack && n.succs.length == 2 &&
        match LowerHelperABI.callSyntax?
            ⟨packedBoolResult.2.monoProg, packedBoolResult.2.rodata,
              packedBoolResult.1, packedBoolResult.2.lowerCert⟩ n with
        | some call => match call.dst, packedBoolResult.1.entry.blocks[0]?.map (·.term) with
          | some dst, some (LeanSVM.Compiler.Term.brCmpImm .eq tag 0 _ _ _ _) => dst == tag
          | _, _ => false
        | none => false) = true := by decide +kernel

theorem zero_arg_fallible_shape :
    zeroArgFallibleResult.2.lowerCert.nodes.toList.any (fun n =>
      n.rule == .helperCall && n.succs.length == 3) = true := by decide +kernel

theorem packed_fallible_accepted :
    validateLowerProgramABI packedFallibleResult.2.monoProg packedFallibleResult.2.rodata
      packedFallibleResult.1 packedFallibleResult.2.lowerCert = true := by decide +kernel

theorem packed_fallible_rules :
    packedFallibleResult.2.lowerCert.nodes.toList.any (fun n =>
      n.rule == .argPack && n.succs.length == 3) = true ∧
      packedFallibleResult.2.lowerCert.nodes.toList.any (fun n => n.rule == .fallibleRet) = true := by decide +kernel

theorem evil_accepted :
    validateLowerProgramABI evilResult.2.monoProg evilResult.2.rodata
      evilResult.1 evilResult.2.lowerCert = true := by decide +kernel

theorem packed_accepted :
    validateLowerProgramABI packedResult.2.monoProg packedResult.2.rodata
      packedResult.1 packedResult.2.lowerCert = true := by decide +kernel

/-- The helper call has independent success and error resumes and both return tags. -/
theorem evil_rules :
    evilResult.2.lowerCert.nodes.toList.any (fun n => n.rule == .helperCall && n.succs.length == 3) = true ∧
      evilResult.2.lowerCert.nodes.toList.any (fun n => n.rule == .fallibleRet &&
        match n.srcCode with
        | .ret v => match n.varMap.lookup? v with
          | some (.ctorTag 0 _) => true
          | _ => false
        | _ => false) = true ∧
      evilResult.2.lowerCert.nodes.toList.any (fun n => n.rule == .fallibleRet &&
        match n.srcCode with
        | .ret v => match n.varMap.lookup? v with
          | some (.ctorTag 1 _) => true
          | _ => false
        | _ => false) = true := by decide +kernel

theorem packed_rules :
    packedResult.2.lowerCert.nodes.toList.any (fun n => n.rule == .argPack) = true := by decide +kernel

open Lean Elab Term in
/-- Reify backend data separately so kernel normalization never traverses source replay syntax. -/
elab "strict_backend_fixture" n:ident : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo n
  let r ← match compileEntrypointCertifiedStrict (← getEnv) name {} with
    | .ok r => pure r
    | .error msg => throwError "strict backend fixture: {msg}"
  return toExpr (r.optProg, r.entryCert, r.helperCerts, r.insns)

deriving instance Lean.ToExpr for SBPF.AssembledText
deriving instance DecidableEq for SBPF.AssembledText
deriving instance DecidableEq for Except

open Lean Elab Term in
elab "strict_assembly_fixture" n:ident : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo n
  let r ← match compileEntrypointCertifiedStrict (← getEnv) name {} with
    | .ok r => pure r
    | .error msg => throwError "strict assembly fixture: {msg}"
  match SBPF.assemble r.insns (if r.optProg.rodata.size > 0 then 8 else 0) r.optProg.rodata.size with
  | .ok asm => return toExpr asm
  | .error msg => throwError "strict assembly fixture: {msg}"

abbrev StrictBackend :=
  Program × ProgramRefinement.FuncCert × List ProgramRefinement.FuncCert × Array SBPF.Insn

/-- Production strict compilation, including the machine checker and exact ELF checker. -/
def evilStrict : CertifiedCompileResult := strict_fixture evilEntry

def packedStrict : CertifiedCompileResult := strict_fixture packedEntry

def packedFallibleStrict : CertifiedCompileResult := strict_fixture packedFallibleEntry

def evilBackend : StrictBackend := strict_backend_fixture evilEntry

def evilAssembly : SBPF.AssembledText := strict_assembly_fixture evilEntry

def evilStrictEvidence : LowerEvidence :=
  evilStrict.lowerEvidence?.getD evilResult.2

theorem evil_strict_lower :
    validateLowerProgramABI evilStrictEvidence.monoProg evilStrictEvidence.rodata
      evilStrict.rawProg evilStrictEvidence.lowerCert = true := by
  decide +kernel

theorem evil_strict_machine :
    ProgramEndToEnd.validateMachineProgram evilStrict.optProg evilStrict.entryCert
      evilStrict.helperCerts = true := by
  change ProgramEndToEnd.validateMachineProgram evilBackend.1 evilBackend.2.1
    evilBackend.2.2.1 = true
  cbv

theorem evil_strict_assembly :
    SBPF.assemble evilStrict.insns (if evilStrict.optProg.rodata.size > 0 then 8 else 0)
      evilStrict.optProg.rodata.size = .ok evilAssembly := by
  decide +kernel

theorem evil_strict_readback :
    verifyCertifiedElfBytes evilStrict.elfBytes evilAssembly.bytes
      evilStrict.optProg.rodata = .ok () := by
  decide +kernel

theorem evil_strict_serialized :
    SBPF.emitElf evilStrict.insns evilStrict.optProg.rodata =
      .ok (evilStrict.elfBytes, evilAssembly) := by
  decide +kernel

theorem evil_strict_image :
    CertifiedElf.checkElfImage evilStrict.elfBytes evilStrict.insns evilStrict.optProg.rodata = true := by
  simp only [CertifiedElf.checkElfImage, evil_strict_assembly, evil_strict_readback,
    evil_strict_serialized, beq_self_eq_true]

/-- Independent kernel acceptance of all three strict validation stages. -/
theorem evil_strict_checks :
    validateLowerProgramABI evilStrictEvidence.monoProg evilStrictEvidence.rodata
      evilStrict.rawProg evilStrictEvidence.lowerCert = true ∧
    ProgramEndToEnd.validateMachineProgram evilStrict.optProg evilStrict.entryCert
      evilStrict.helperCerts = true ∧
    CertifiedElf.checkElfImage evilStrict.elfBytes evilStrict.insns evilStrict.optProg.rodata = true :=
  ⟨evil_strict_lower, evil_strict_machine, evil_strict_image⟩

/-- Complete ELF bytes and their SHA-256 identifier are bound together, without digest injectivity. -/
theorem evil_strict_artifact :
    ∃ a : CertifiedAdmissibility.LoadedArtifact, a.elfBytes = evilStrict.elfBytes ∧
      a.sha256Hex = CertifiedAdmissibility.sha256Hex evilStrict.elfBytes ∧
      CertifiedAdmissibility.ArtifactBinding a evilStrict.insns evilStrict.optProg.rodata := by
  obtain ⟨a, he, hb⟩ := CertifiedAdmissibility.artifact_of_certifiedImage
    (CertifiedElf.checkElfImage_sound _ _ _ evil_strict_checks.2.2)
  exact ⟨a, he, hb.1.trans (congrArg CertifiedAdmissibility.sha256Hex he), hb⟩

def packedBackend : StrictBackend := strict_backend_fixture packedEntry

def packedAssembly : SBPF.AssembledText := strict_assembly_fixture packedEntry

def packedStrictEvidence : LowerEvidence :=
  packedStrict.lowerEvidence?.getD packedResult.2

theorem packed_strict_lower :
    validateLowerProgramABI packedStrictEvidence.monoProg packedStrictEvidence.rodata
      packedStrict.rawProg packedStrictEvidence.lowerCert = true := by
  decide +kernel

theorem packed_strict_machine :
    ProgramEndToEnd.validateMachineProgram packedStrict.optProg packedStrict.entryCert
      packedStrict.helperCerts = true := by
  change ProgramEndToEnd.validateMachineProgram packedBackend.1 packedBackend.2.1
    packedBackend.2.2.1 = true
  cbv

theorem packed_strict_assembly :
    SBPF.assemble packedStrict.insns (if packedStrict.optProg.rodata.size > 0 then 8 else 0)
      packedStrict.optProg.rodata.size = .ok packedAssembly := by
  decide +kernel

theorem packed_strict_readback :
    verifyCertifiedElfBytes packedStrict.elfBytes packedAssembly.bytes
      packedStrict.optProg.rodata = .ok () := by
  decide +kernel

theorem packed_strict_serialized :
    SBPF.emitElf packedStrict.insns packedStrict.optProg.rodata =
      .ok (packedStrict.elfBytes, packedAssembly) := by
  decide +kernel

theorem packed_strict_image :
    CertifiedElf.checkElfImage packedStrict.elfBytes packedStrict.insns packedStrict.optProg.rodata = true := by
  simp only [CertifiedElf.checkElfImage, packed_strict_assembly, packed_strict_readback,
    packed_strict_serialized, beq_self_eq_true]

/-- Independent kernel acceptance of all three strict validation stages. -/
theorem packed_strict_checks :
    validateLowerProgramABI packedStrictEvidence.monoProg packedStrictEvidence.rodata
      packedStrict.rawProg packedStrictEvidence.lowerCert = true ∧
    ProgramEndToEnd.validateMachineProgram packedStrict.optProg packedStrict.entryCert
      packedStrict.helperCerts = true ∧
    CertifiedElf.checkElfImage packedStrict.elfBytes packedStrict.insns packedStrict.optProg.rodata = true :=
  ⟨packed_strict_lower, packed_strict_machine, packed_strict_image⟩

/-- Complete ELF bytes and their SHA-256 identifier are bound together, without digest injectivity. -/
theorem packed_strict_artifact :
    ∃ a : CertifiedAdmissibility.LoadedArtifact, a.elfBytes = packedStrict.elfBytes ∧
      a.sha256Hex = CertifiedAdmissibility.sha256Hex packedStrict.elfBytes ∧
      CertifiedAdmissibility.ArtifactBinding a packedStrict.insns packedStrict.optProg.rodata := by
  obtain ⟨a, he, hb⟩ := CertifiedAdmissibility.artifact_of_certifiedImage
    (CertifiedElf.checkElfImage_sound _ _ _ packed_strict_checks.2.2)
  exact ⟨a, he, hb.1.trans (congrArg CertifiedAdmissibility.sha256Hex he), hb⟩

def packedFallibleBackend : StrictBackend := strict_backend_fixture packedFallibleEntry

def packedFallibleAssembly : SBPF.AssembledText := strict_assembly_fixture packedFallibleEntry

def packedFallibleStrictEvidence : LowerEvidence :=
  packedFallibleStrict.lowerEvidence?.getD packedFallibleResult.2

theorem packedFallible_strict_lower :
    validateLowerProgramABI packedFallibleStrictEvidence.monoProg packedFallibleStrictEvidence.rodata
      packedFallibleStrict.rawProg packedFallibleStrictEvidence.lowerCert = true := by
  decide +kernel

theorem packedFallible_strict_machine :
    ProgramEndToEnd.validateMachineProgram packedFallibleStrict.optProg packedFallibleStrict.entryCert
      packedFallibleStrict.helperCerts = true := by
  change ProgramEndToEnd.validateMachineProgram packedFallibleBackend.1 packedFallibleBackend.2.1
    packedFallibleBackend.2.2.1 = true
  cbv

theorem packedFallible_strict_assembly :
    SBPF.assemble packedFallibleStrict.insns (if packedFallibleStrict.optProg.rodata.size > 0 then 8 else 0)
      packedFallibleStrict.optProg.rodata.size = .ok packedFallibleAssembly := by
  decide +kernel

theorem packedFallible_strict_readback :
    verifyCertifiedElfBytes packedFallibleStrict.elfBytes packedFallibleAssembly.bytes
      packedFallibleStrict.optProg.rodata = .ok () := by
  decide +kernel

theorem packedFallible_strict_serialized :
    SBPF.emitElf packedFallibleStrict.insns packedFallibleStrict.optProg.rodata =
      .ok (packedFallibleStrict.elfBytes, packedFallibleAssembly) := by
  decide +kernel

theorem packedFallible_strict_image :
    CertifiedElf.checkElfImage packedFallibleStrict.elfBytes packedFallibleStrict.insns
      packedFallibleStrict.optProg.rodata = true := by
  simp only [CertifiedElf.checkElfImage, packedFallible_strict_assembly, packedFallible_strict_readback,
    packedFallible_strict_serialized, beq_self_eq_true]

/-- Independent kernel acceptance of all three strict validation stages. -/
theorem packedFallible_strict_checks :
    validateLowerProgramABI packedFallibleStrictEvidence.monoProg packedFallibleStrictEvidence.rodata
      packedFallibleStrict.rawProg packedFallibleStrictEvidence.lowerCert = true ∧
    ProgramEndToEnd.validateMachineProgram packedFallibleStrict.optProg packedFallibleStrict.entryCert
      packedFallibleStrict.helperCerts = true ∧
    CertifiedElf.checkElfImage packedFallibleStrict.elfBytes packedFallibleStrict.insns
      packedFallibleStrict.optProg.rodata = true :=
  ⟨packedFallible_strict_lower, packedFallible_strict_machine, packedFallible_strict_image⟩

/-- Complete ELF bytes and their SHA-256 identifier are bound together, without digest injectivity. -/
theorem packedFallible_strict_artifact :
    ∃ a : CertifiedAdmissibility.LoadedArtifact, a.elfBytes = packedFallibleStrict.elfBytes ∧
      a.sha256Hex = CertifiedAdmissibility.sha256Hex packedFallibleStrict.elfBytes ∧
      CertifiedAdmissibility.ArtifactBinding a packedFallibleStrict.insns packedFallibleStrict.optProg.rodata := by
  obtain ⟨a, he, hb⟩ := CertifiedAdmissibility.artifact_of_certifiedImage
    (CertifiedElf.checkElfImage_sound _ _ _ packedFallible_strict_checks.2.2)
  exact ⟨a, he, hb.1.trans (congrArg CertifiedAdmissibility.sha256Hex he), hb⟩

/-- The canonical SHA-256 sidecar can be issued for the exact strict compiler output. -/
theorem evil_strict_issuance : CertificateArtifact.canIssue evilStrict = true := by
  have he : evilStrict.lowerEvidence? = some evilStrictEvidence := rfl
  have ht : evilStrict.translationValid = true := rfl
  have hf : evilStrict.lowerValid = true ∧ evilStrict.optValid = true ∧
      evilStrict.refinementValid = true := ⟨rfl, rfl, rfl⟩
  have ho : OptimizeProofs.validateOptProgram evilStrict.rawProg evilStrict.optProg
      evilStrict.optCert = true := by decide +kernel
  have hi : evilStrict.insns = CertifiedEmission.certifiedInsns evilStrict.optProg
      evilStrict.entryCert evilStrict.helperCerts := by
    change evilBackend.2.2.2 = CertifiedEmission.certifiedInsns evilBackend.1
      evilBackend.2.1 evilBackend.2.2.1
    cbv
  simp only [CertificateArtifact.canIssue, ht, he, ↓reduceIte, evil_strict_checks.1,
    hf.1, hf.2.1, hf.2.2, CertificateArtifact.ofResult, evil_strict_checks.2.1,
    CertifiedElf.checkCertifiedImage, evil_strict_checks.2.2, ho]
  change (evilStrict.insns == CertifiedEmission.certifiedInsns evilStrict.optProg
    evilStrict.entryCert evilStrict.helperCerts) = true
  rw [← hi]
  change (evilBackend.2.2.2 == evilBackend.2.2.2) = true
  cbv

theorem evil_strict_sidecar :
    CertificateArtifact.checkCertificate evilStrict (CertificateArtifact.certificateBytes evilStrict) = true :=
  CertificateArtifact.checkCertificate_self _ evil_strict_issuance

/-- The canonical SHA-256 sidecar can be issued for the exact strict compiler output. -/
theorem packed_strict_issuance : CertificateArtifact.canIssue packedStrict = true := by
  have he : packedStrict.lowerEvidence? = some packedStrictEvidence := rfl
  have ht : packedStrict.translationValid = true := rfl
  have hf : packedStrict.lowerValid = true ∧ packedStrict.optValid = true ∧
      packedStrict.refinementValid = true := ⟨rfl, rfl, rfl⟩
  have ho : OptimizeProofs.validateOptProgram packedStrict.rawProg packedStrict.optProg
      packedStrict.optCert = true := by decide +kernel
  have hi : packedStrict.insns = CertifiedEmission.certifiedInsns packedStrict.optProg
      packedStrict.entryCert packedStrict.helperCerts := by
    change packedBackend.2.2.2 = CertifiedEmission.certifiedInsns packedBackend.1
      packedBackend.2.1 packedBackend.2.2.1
    cbv
  simp only [CertificateArtifact.canIssue, ht, he, ↓reduceIte, packed_strict_checks.1,
    hf.1, hf.2.1, hf.2.2, CertificateArtifact.ofResult, packed_strict_checks.2.1,
    CertifiedElf.checkCertifiedImage, packed_strict_checks.2.2, ho]
  change (packedStrict.insns == CertifiedEmission.certifiedInsns packedStrict.optProg
    packedStrict.entryCert packedStrict.helperCerts) = true
  rw [← hi]
  change (packedBackend.2.2.2 == packedBackend.2.2.2) = true
  cbv

theorem packed_strict_sidecar :
    CertificateArtifact.checkCertificate packedStrict (CertificateArtifact.certificateBytes packedStrict) = true :=
  CertificateArtifact.checkCertificate_self _ packed_strict_issuance

/-- The canonical SHA-256 sidecar can be issued for the exact strict compiler output. -/
theorem packedFallible_strict_issuance : CertificateArtifact.canIssue packedFallibleStrict = true := by
  have he : packedFallibleStrict.lowerEvidence? = some packedFallibleStrictEvidence := rfl
  have ht : packedFallibleStrict.translationValid = true := rfl
  have hf : packedFallibleStrict.lowerValid = true ∧ packedFallibleStrict.optValid = true ∧
      packedFallibleStrict.refinementValid = true := ⟨rfl, rfl, rfl⟩
  have ho : OptimizeProofs.validateOptProgram packedFallibleStrict.rawProg packedFallibleStrict.optProg
      packedFallibleStrict.optCert = true := by decide +kernel
  have hi : packedFallibleStrict.insns = CertifiedEmission.certifiedInsns packedFallibleStrict.optProg
      packedFallibleStrict.entryCert packedFallibleStrict.helperCerts := by
    change packedFallibleBackend.2.2.2 = CertifiedEmission.certifiedInsns packedFallibleBackend.1
      packedFallibleBackend.2.1 packedFallibleBackend.2.2.1
    cbv
  simp only [CertificateArtifact.canIssue, ht, he, ↓reduceIte, packedFallible_strict_checks.1,
    hf.1, hf.2.1, hf.2.2, CertificateArtifact.ofResult, packedFallible_strict_checks.2.1,
    CertifiedElf.checkCertifiedImage, packedFallible_strict_checks.2.2, ho]
  change (packedFallibleStrict.insns == CertifiedEmission.certifiedInsns packedFallibleStrict.optProg
    packedFallibleStrict.entryCert packedFallibleStrict.helperCerts) = true
  rw [← hi]
  change (packedFallibleBackend.2.2.2 == packedFallibleBackend.2.2.2) = true
  cbv

theorem packedFallible_strict_sidecar :
    CertificateArtifact.checkCertificate packedFallibleStrict
      (CertificateArtifact.certificateBytes packedFallibleStrict) = true :=
  CertificateArtifact.checkCertificate_self _ packedFallible_strict_issuance

/-- Pinned SHA-256 of every byte of the strict ELF, independently reduced in the kernel. -/
theorem evil_strict_sha256 :
    CertifiedAdmissibility.sha256Hex evilStrict.elfBytes =
      "8acba9c883a51cb8476a7fa94fe77c357f49ab5743b5a80a5d49dca1c48eb2d9" := by
  decide +kernel

/-- Pinned SHA-256 of every byte of the strict ELF, independently reduced in the kernel. -/
theorem packed_strict_sha256 :
    CertifiedAdmissibility.sha256Hex packedStrict.elfBytes =
      "9f4ae597729aeeca20218ed0f2fde1be253f98330ca9d288fff6da4c498232ab" := by
  decide +kernel

/-- Pinned SHA-256 of every byte of the strict ELF, independently reduced in the kernel. -/
theorem packedFallible_strict_sha256 :
    CertifiedAdmissibility.sha256Hex packedFallibleStrict.elfBytes =
      "80a9dad7c42c14db5fb5fc7b50050d12fbcca378ad0cd8fd332d1f6550d6028b" := by
  decide +kernel

/-- Change only a helper's returned error tag, preserving its stored payload. -/
def wrongErrorTag : Program :=
  { evilResult.1 with helpers := (evilResult.1.helpers.toList.map fun f =>
      { f with blocks := (f.blocks.toList.map fun b =>
          { b with stmts := (b.stmts.toList.map fun stmt => match stmt with
              | .constImm r 1 =>
                if b.term == .ret r then .constImm r 2 else stmt
              | other => other).toArray }).toArray }).toArray }

/-- Move the caller's error reload away from the two-word result slot. -/
def wrongResultSlot : Program :=
  { evilResult.1 with entry.blocks := (evilResult.1.entry.blocks.toList.map fun b =>
      { b with stmts := (b.stmts.toList.map fun stmt => match stmt with
          | .loadStack .b8 r off => .loadStack .b8 r (Int16.ofInt (off.toInt - 8))
          | other => other).toArray }).toArray }

/-- Move a packed scalar word while keeping its value and the helper unchanged. -/
def wrongPackedSlot : Program :=
  { packedResult.1 with entry.blocks := (packedResult.1.entry.blocks.toList.map fun b =>
      { b with stmts := (b.stmts.toList.map fun stmt => match stmt with
          | .storeStack .b8 off r => .storeStack .b8 (Int16.ofInt (off.toInt - 8)) r
          | other => other).toArray }).toArray }

theorem error_tag_rejected :
    validateLowerProgramABI evilResult.2.monoProg evilResult.2.rodata
      wrongErrorTag evilResult.2.lowerCert = false := by decide +kernel

theorem result_slot_rejected :
    validateLowerProgramABI evilResult.2.monoProg evilResult.2.rodata
      wrongResultSlot evilResult.2.lowerCert = false := by decide +kernel

theorem packed_slot_rejected :
    validateLowerProgramABI packedResult.2.monoProg packedResult.2.rodata
      wrongPackedSlot packedResult.2.lowerCert = false := by decide +kernel

end Examples.StrictFallibleReplay

#eval LeanSVM.Verify.Hygiene.auditNamespace "Examples.StrictFallibleReplay."
