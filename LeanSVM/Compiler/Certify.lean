/-
  LeanSVM.Compiler.Certify
  Certified end-to-end compilation driver wiring `LeanSVM.Compiler.ProgramRefinement.validateProgramRefinement`
  directly to the **actually emitted** sBPF v3 ELF64 `.so` artifact!

  Key soundness invariant:
  Unlike `Driver.compileEntrypoint` (which applies `SBPF.peepholeOptimize` after
  `validateProgramRefinement` for maximum CU/size optimization), `compileEntrypointCertified`
  (and `lake exe lean-svm build ... --certify` / `lake exe lean-svm certify`) **skips the
  unverified whole-pass `SBPF.peepholeOptimize` rewrite** so the shipped `elfBytes` and `insns`
  ARE bit-for-bit identical to the certified `prePeepholeInsns` / `prePeepholeElf` covered by
  `validateProgramRefinement` and `EquivAsymmetricSvm.checkProgramBytesLoaded`!

  Explicit TCB boundaries for `compileEntrypointCertified`:
  - **Certified (removed from TCB)**:
    1. Post-lowering IR well-formedness & ABI discipline (`OptimizeProofs.certifyLoweredProg = true`).
    2. Whole-program SSA optimizer (`Optimize.lean`: `forwardOptPass`, `jumpThreadPass`, `dcePass`,
       `cfgCleanupPass`, `switchDispatchPass`, `removeDeadHelpers`) via
       `OptimizeProofs.validateOptProgram = true` + `validateOptProgram_solana_sound`.
    3. Register allocation & sBPF v3 code generation (`RegAlloc`, `CodeGen`) via
       `validateProgramRefinement = true` + `validateSbpfProgram` + `EquivAsymmetricSvm.checkProgramBytesLoaded`.
  - Strict mode additionally requires source-bound `LowerTrace.emit` acceptance, carrying
    `LowerEvidence` and `LowerRefines`. Compatibility leaves translation explicitly unverified.
  - **Remaining TCB**: Lean `MetaM` LCNF Mono extraction and its connection to source execution.
    Compatibility also trusts production lowering. ELF64 serialization is checked by reading
    back the loadable segments and text section. The external `Svm.Elf.load` and `Svm.verify`
    proofs remain in `equiv-asymmetric-svm`.
-/
import Lean
import LeanSVM.Compiler.Driver
import LeanSVM.Compiler.SpillSafe
import LeanSVM.Compiler.ProgramRefinement
import LeanSVM.Compiler.OptimizeEndToEnd
import LeanSVM.Compiler.LowerTrace

namespace LeanSVM.Compiler

open Lean
open LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.OptimizeProofs

/-- Result of certified compilation: extends `CompileResult` with the exact pre- and post-optimization
    `SbfIR.Program`s, the whole-program optimization certificate (`OptProgramCert`), register-allocation
    & liveness certificates (`FuncCert`), pre-peephole sBPF v3 instructions, and pre-peephole sBPF v3
    ELF bytes validated by `certifyLoweredProg`, `validateOptProgram`, and `validateProgramRefinement`. -/
structure CertifiedCompileResult extends CompileResult where
  rawProg          : Program
  optProg          : Program
  optCert          : OptProgramCert
  entryCert        : FuncCert
  helperCerts      : List FuncCert
  prePeepholeInsns : Array SBPF.Insn
  prePeepholeElf   : ByteArray
  /-- Fail-closed defaults: a result is only ever marked valid by `compileEntrypointCertified`
      after the corresponding checker actually returned `true`. -/
  lowerValid       : Bool := false
  optValid         : Bool := false
  optStepsCount    : Nat  := 0
  refinementValid  : Bool := false
  /-- Source-bound evidence, present only after strict replay acceptance. -/
  lowerEvidence?   : Option LowerEvidence := none
  /-- Independent source-to-raw-IR validation, separate from structural `lowerValid`. -/
  translationValid : Bool := false

private def elfReadLE (bytes : ByteArray) (offset count : Nat) : Nat :=
  (List.range count).foldl
    (fun value i => value + (bytes[offset + i]?.getD 0).toNat * 256 ^ i) 0

/-- Read back the strict sBPF v3 ELF profile produced by the certified compiler.
    Check the executable segment and named text section against the assembled instructions,
    and check the read-only load segment against the certified program's constants. -/
def verifyCertifiedElfBytes (elf text rodata : ByteArray)
    (tables : Array RodataTable := #[]) : Except String Unit := do
  -- lean-svm#47: every recorded table `(roOff, byteLen, align)` is `align`-aligned and its whole
  -- span lies inside the certified pool (whose bytes are compared with the ELF segment below).
  if !(tables.toList.all (checkRodataTable rodata.size)) then
    throw "read-only table certificate does not fit the certified rodata"
  let read := elfReadLE elf
  let hasRodata := rodata.size != 0
  let phCount := if hasRodata then 2 else 1
  let shCount := if hasRodata then 4 else 3
  let entry := 0x100000000
  let sectionTable := read 40 8
  let phEnd := 64 + 56 * phCount
  if elf.size < phEnd || read 0 8 != 0x00010102464c457f ||
      read 8 8 != 0 || read 16 2 != 3 || read 18 2 != 247 || read 20 4 != 1 ||
      read 24 8 != entry || read 32 8 != 64 || read 48 4 != 3 ||
      read 52 2 != 64 || read 54 2 != 56 || read 56 2 != phCount ||
      read 58 2 != 64 || read 60 2 != shCount || read 62 2 != shCount - 1 ||
      sectionTable < phEnd || sectionTable % 8 != 0 || sectionTable + 64 * shCount != elf.size then
    throw "invalid sBPF v3 ELF header or header table bounds"

  let checkSegment := fun offset flags fileOffset address size =>
    read offset 4 == 1 && read (offset + 4) 4 == flags &&
    read (offset + 8) 8 == fileOffset && read (offset + 16) 8 == address &&
    read (offset + 24) 8 == address && read (offset + 32) 8 == size &&
    read (offset + 40) 8 == size && read (offset + 48) 8 == 8
  let roSize := if hasRodata then (rodata.size + 15) / 8 * 8 else 0
  let textOffset := phEnd + roSize
  let textEnd := textOffset + text.size
  if text.size == 0 || text.size % 8 != 0 || textEnd > sectionTable ||
      !checkSegment (phEnd - 56) 1 textOffset entry text.size ||
      (elf.extract textOffset textEnd).data != text.data then
    throw "executable segment does not match certified sBPF text"
  if hasRodata then
    let roPrefix := elf.extract phEnd (phEnd + 8)
    let suffix := elf.extract (phEnd + 8 + rodata.size) textOffset
    if !checkSegment 64 4 phEnd 0 roSize ||
        (elf.extract (phEnd + 8) (phEnd + 8 + rodata.size)).data != rodata.data ||
        !(roPrefix.data.all (· == 0)) || !(suffix.data.all (· == 0)) then
      throw "read-only segment does not match certified rodata"

  let strings := sectionTable + 64 * (shCount - 1)
  let stringsOffset := read (strings + 24) 8
  let stringsSize := read (strings + 32) 8
  let textSection := strings - 64
  let textName := read textSection 4
  if read (strings + 4) 4 != 3 || stringsOffset < textEnd ||
      stringsOffset + stringsSize > sectionTable || textName + 6 > stringsSize ||
      (elf.extract (stringsOffset + textName) (stringsOffset + textName + 6)).data !=
        (".text".toUTF8.push 0).data ||
      read (textSection + 4) 4 != 1 || read (textSection + 8) 8 != 6 ||
      read (textSection + 16) 8 != entry || read (textSection + 24) 8 != textOffset ||
      read (textSection + 32) 8 != text.size || read (textSection + 48) 8 != 8 then
    throw "ELF text section does not match the executable segment"

/-- Final certified read-only data check (lean-svm#47): the optimized program's `.rodataLoad`s are
    all bound to the table certificate recorded by `Lower` (`checkRodataCert`), and the shipped ELF
    carries exactly the certified pool with every table span aligned and in bounds. -/
def verifyCertifiedRodata (elf text : ByteArray) (optProg : Program)
    (tables : Array RodataTable) : Except String Unit := do
  validateRodataCert optProg.entry.name optProg tables
  verifyCertifiedElfBytes elf text optProg.rodata tables

/-- Diagnostic helper: find first failing optimization step in a trace for clear error reporting. -/
private def firstFailingStepDiag (funcName : String) (trace : List (OptStep × OptStepCert)) : String :=
  let rec go (idx : Nat) : List (OptStep × OptStepCert) → String
    | [] => s!"{funcName}: trace endpoint/label mismatch"
    | (s, c) :: rest =>
      if !validateOptStepWithCert s c then
        s!"{funcName} step #{idx} ({repr s.kind})"
      else go (idx + 1) rest
  go 0 trace

/-- Compile a Lean 4 Solana entrypoint and enforce the full formally verified certificate chain:
    1. `OptimizeProofs.certifyLoweredProg = true` (post-lowering IR/ABI well-formedness)
    2. `OptimizeProofs.validateOptProgram = true` (whole-program SSA optimizer soundness)
    3. `ProgramRefinement.validateProgramRefinement = true` (RegAlloc + CodeGen soundness)
    4. ELF header, loadable segment, and `.text` check against an independent re-assembly of the
       certified instruction stream (`SBPF.assemble`, not `emitElf`'s own output) before returning. -/
def compileEntrypointCertifiedCore (env : Environment) (entryName : Name) :
    Except String CertifiedCompileResult := do
  -- Stage 1: LCNF Mono → SbfIR
  let prog ← lowerEntrypoint env entryName
  if let some err := validateTraceSpillSafe prog then
    throw err

  -- Stage 1b: Post-Lowering Structural & ABI Certification (`certifyLoweredProg`)
  let lowerValid := certifyLoweredProg prog
  if !lowerValid then
    let bad := (prog.entry :: prog.helpers.toList).findSome? fun f =>
      (reachableUnreachBlock? f).map fun id => s!"{f.name}: reachable .unreach in block {id}"
    let diag := bad.getD "certifyLoweredProg = false"
    throw s!"[lean-svm] Post-lowering IR certification failed for {entryName} ({diag})"

  -- Stage 2: Certified SSA IR Optimization + Interprocedural Dead Helper Elimination
  let (optProg, optCert) := optimizeProgramWithCert prog
  let optValid := validateOptProgram prog optProg optCert
  if !optValid then
    let diag :=
      if !validateFuncOptTrace prog.entry optProg.entry optCert.entryTrace then
        firstFailingStepDiag prog.entry.name optCert.entryTrace
      else
        let badHelper := (List.zip (prog.helpers.toList.zip optCert.optHelpers.toList) optCert.helperTraces).findSome?
          fun ((hRaw, hOpt), tr) =>
            if !validateFuncOptTrace hRaw hOpt tr then some (firstFailingStepDiag hRaw.name tr) else none
        badHelper.getD "removeDeadHelpers mismatch"
    throw s!"[lean-svm] Whole-program optimizer validation failed for {entryName} ({diag})"
  let optStepsCount :=
    optCert.entryTrace.length + optCert.helperTraces.foldl (fun acc tr => acc + tr.length) 0

  -- Stage 3: Certified Translation Validation (`validateProgramCFG` + `validateProgramRefinement`)
  validateProgramCFG optProg
  let entryCert := buildFuncCert optProg.entry
  validateFuncAlloc optProg.entry entryCert.alloc
  let helperCerts := optProg.helpers.toList.map buildFuncCert
  for (hc, hf) in List.zip helperCerts optProg.helpers.toList do
    validateFuncAlloc hf hc.alloc

  let refinementValid := validateProgramRefinement optProg entryCert helperCerts
  if !refinementValid then
    throw s!"[lean-svm] Whole-program refinement validation failed for {entryName} (validateProgramRefinement = false)"

  -- Stage 3b: Certified sBPF v3 CodeGen (directly covered by `validateProgramRefinement` & `StaticProgramEquiv`)
  -- NOTE: Intentionally skips unverified whole-pass `SBPF.peepholeOptimize` so the shipped `.so`
  -- is bit-for-bit identical to the certified instruction stream (`elfBytes = prePeepholeElf`).
  let mut allInsns := generateFuncCodeWithAlloc optProg.entry entryCert.alloc
  let mut maxStack := entryCert.alloc.totalStackBytes
  let mut totalSpills := entryCert.alloc.spillCount
  for (hc, hf) in List.zip helperCerts optProg.helpers.toList do
    allInsns := allInsns ++ generateFuncCodeWithAlloc hf hc.alloc
    maxStack := max maxStack hc.alloc.totalStackBytes
    totalSpills := totalSpills + hc.alloc.spillCount
  validateSbpfProgram entryName.toString allInsns optProg.rodata.size
  let helperCount := optProg.helpers.size
  let (elfBytes, _) ← SBPF.emitElf allInsns optProg.rodata
  -- Re-assemble the certified instruction stream independently of `emitElf` (whose own
  -- `AssembledText` is NOT trusted) and check the ELF's executable segment and `.text` section
  -- byte-for-byte against it (rodata lives at VA `0x8` when present, see `SBPF.emitElf`).
  let text ← SBPF.assemble allInsns (if optProg.rodata.size > 0 then 8 else 0) optProg.rodata.size
  (verifyCertifiedRodata elfBytes text.bytes optProg prog.rodataTables).mapError
    fun err => s!"[lean-svm] ELF verification failed for {entryName}: {err}"

  return {
    entryName        := entryName.toString
    elfBytes         := elfBytes
    insns            := allInsns
    insnCount        := text.insnCount
    textBytes        := text.bytes.size
    rodataBytes      := optProg.rodata.size
    stackBytes       := maxStack
    spillCount       := totalSpills
    helperCount      := helperCount
    heapBytes        := 0
    elfSize          := elfBytes.size
    rawIrDump        := ""
    optIrDump        := ""
    asmDump          := ""
    rawProg          := prog
    optProg          := optProg
    optCert          := optCert
    entryCert        := entryCert
    helperCerts      := helperCerts
    prePeepholeInsns := allInsns
    prePeepholeElf   := elfBytes
    lowerValid       := lowerValid
    optValid         := optValid
    optStepsCount    := optStepsCount
    refinementValid  := refinementValid
  }

/-- Compatibility preserves structural certification. Strict mode also requires source-bound replay. -/
inductive CertificationMode where
  | compat
  | strict
  deriving BEq, DecidableEq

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
  let r := r.withOptions opts
  match mode with
  | .compat => return r
  | .strict =>
    let ev ← (LowerTrace.emit env entry r.rawProg).mapError
      (fun msg => s!"[lean-svm] Strict lowering certification failed for {entry}: {msg}")
    return { r with lowerEvidence? := some ev, translationValid := true }

/-- Original three-argument API and certification policy. -/
def compileEntrypointCertified (env : Environment) (entryName : Name) (opts : CompileOptions := {}) :
    Except String CertifiedCompileResult :=
  compileEntrypointCertifiedWith .compat env entryName opts

/-- Require source extraction and independent lowering validation, without fallback. -/
def compileEntrypointCertifiedStrict (env : Environment) (entry : Name) (opts : CompileOptions := {}) :
    Except String CertifiedCompileResult :=
  compileEntrypointCertifiedWith .strict env entry opts

def CertifiedCompileResult.formatCertStats (r : CertifiedCompileResult) : String :=
  r.toCompileResult.formatStats ++
  "\n  ELF verify   : PASSED (sBPF v3 headers, load segments, and .text roundtrip)" ++
  (if r.translationValid then "\n  translation  : CERTIFIED (validateLowerProgram = true)"
    else "\n  translation  : UNVERIFIED (compatibility mode)") ++
  s!"\n  lower cert   : CERTIFIED (certifyLoweredProg = {r.lowerValid})" ++
  s!"\n  opt cert     : CERTIFIED (validateOptProgram = {r.optValid}, {r.optStepsCount} verified pass steps)" ++
  s!"\n  refinement   : CERTIFIED (validateProgramRefinement = {r.refinementValid}," ++
    s!" shipped ELF = certified pre-peephole ELF = {r.elfBytes.size} B, 0 unverified peephole rewrites)"

end LeanSVM.Compiler

namespace LeanSVM.Compiler.CertifiedEmission

open LeanSVM.Compiler.ProgramRefinement

/-- Instruction emission in certificate order: entry first, then each helper (paired with its
    certificate), concatenated. No peephole pass. -/
def certifiedInsns (p : Program) (entryCert : FuncCert) (helperCerts : List FuncCert) :
    Array SBPF.Insn :=
  (List.zip helperCerts p.helpers.toList).foldl
    (fun acc (hc, hf) => acc ++ generateFuncCodeWithAlloc hf hc.alloc)
    (generateFuncCodeWithAlloc p.entry entryCert.alloc)

/-- Non-vacuity witness: with one entry and two helpers, emission is the entry code followed by
    helper 1 then helper 2, in certificate order. -/
theorem certifiedInsns_entry_two_helpers (p : Program) (ec c1 c2 : FuncCert) (f1 f2 : Func)
    (hp : p.helpers.toList = [f1, f2]) :
    certifiedInsns p ec [c1, c2] =
      generateFuncCodeWithAlloc p.entry ec.alloc ++ generateFuncCodeWithAlloc f1 c1.alloc ++
        generateFuncCodeWithAlloc f2 c2.alloc := by
  unfold certifiedInsns
  rw [hp]
  rfl

/-- The emission loop of `compileEntrypointCertified` (state: instructions, max stack, spills)
    computes the instruction `foldl` of `certifiedInsns`. -/
theorem emission_loop_eq_foldl (l : List (FuncCert × Func)) (s : Array SBPF.Insn × Nat × Nat)
    (v : Array SBPF.Insn × Nat × Nat)
    (h : (forIn l s fun x (st : Array SBPF.Insn × Nat × Nat) =>
        (Except.ok (ForInStep.yield
          (st.fst ++ generateFuncCodeWithAlloc x.snd x.fst.alloc,
            max st.snd.fst x.fst.alloc.totalStackBytes,
            st.snd.snd + x.fst.alloc.spillCount)) : Except String _)) = Except.ok v) :
    v.fst = l.foldl (fun acc x => acc ++ generateFuncCodeWithAlloc x.snd x.fst.alloc) s.fst := by
  induction l generalizing s with
  | nil =>
    simp only [List.forIn_nil, List.foldl_nil] at h ⊢
    cases h
    rfl
  | cons x xs ih =>
    simp only [List.forIn_cons, List.foldl_cons] at h ⊢
    exact ih _ h

end LeanSVM.Compiler.CertifiedEmission

namespace LeanSVM.Compiler.Proofs

open LeanSVM.Compiler
open LeanSVM.Compiler.ProgramRefinement
open LeanSVM.SBPF

/-- **THEOREM (`Driver.compileEntrypoint` Bit-for-Bit Deterministic / Reproducible Builds)**:
    Because the ENTIRE `lean-svm` pipeline (`Lower → Optimize → Validate → RegAlloc →
    validateProgramRefinement → CodeGen → Peephole → ValidateSbpf → ELF`) is 100% pure,
    ANY two compilations of the same `(env, entryName)` — even with different debug/dump
    `CompileOptions` (`opts1`, `opts2`) — either BOTH fail identically or produce **BIT-FOR-BIT
    IDENTICAL `elfBytes`, `insns`, `insnCount`, `textBytes`, `rodataBytes`, `stackBytes`,
    `spillCount`, `helperCount`, and `elfSize`**! -/
theorem compileEntrypoint_deterministic (env : Lean.Environment) (entryName : Lean.Name)
    (opts1 opts2 : CompileOptions) (r1 r2 : CompileResult)
    (h1 : compileEntrypoint env entryName opts1 = .ok r1)
    (h2 : compileEntrypoint env entryName opts2 = .ok r2) :
    r1.elfBytes = r2.elfBytes ∧
    r1.insns = r2.insns ∧
    r1.insnCount = r2.insnCount ∧
    r1.textBytes = r2.textBytes ∧
    r1.rodataBytes = r2.rodataBytes ∧
    r1.stackBytes = r2.stackBytes ∧
    r1.spillCount = r2.spillCount ∧
    r1.helperCount = r2.helperCount ∧
    r1.elfSize = r2.elfSize := by
  unfold compileEntrypoint at h1 h2
  dsimp only [bind, Except.bind, pure, Except.pure] at h1 h2
  cases hLow : lowerEntrypoint env entryName with
  | error e =>
    rw [hLow] at h1
    cases h1
  | ok prog =>
    rw [hLow] at h1 h2
    dsimp only at h1 h2
    have hSafe : validateTraceSpillSafe prog = none := by
      cases hs : validateTraceSpillSafe prog with
      | some e =>
        rw [hs] at h1
        cases h1
      | none => rfl
    rw [hSafe] at h1 h2
    dsimp only at h1 h2
    generalize removeDeadHelpers
      { entry := optimizeFunc prog.entry,
        helpers := prog.helpers.map optimizeFunc, rodata := prog.rodata } = optProg at h1 h2
    cases hCfg : validateProgramCFG optProg with
    | error e =>
      rw [hCfg] at h1
      cases h1
    | ok _ =>
      rw [hCfg] at h1 h2
      dsimp only at h1 h2
      cases hValE : validateFuncAlloc optProg.entry (buildFuncCert optProg.entry).alloc with
      | error e =>
        rw [hValE] at h1
        cases h1
      | ok _ =>
        rw [hValE] at h1 h2
        dsimp only at h1 h2
        split at h1
        · cases h1
        · rename_i u hLoop1
          rw [hLoop1] at h2
          dsimp only at h1 h2
          split at h1
          · cases h1
          · rename_i hRefF
            rw [ite_eq_right_iff.mpr (fun h => absurd h hRefF)] at h2
            split at h1
            · cases h1
            · rename_i v hLoop2
              rw [hLoop2] at h2
              dsimp only at h1 h2
              cases hValS : validateSbpfProgram entryName.toString (peepholeOptimize v.fst) prog.rodata.size with
              | error e =>
                rw [hValS] at h1
                cases h1
              | ok _ =>
                rw [hValS] at h1 h2
                dsimp only at h1 h2
                cases hElf : emitElf (peepholeOptimize v.fst) prog.rodata with
                | error e =>
                  rw [hElf] at h1
                  cases h1
                | ok pair =>
                  rw [hElf] at h1 h2
                  cases h1
                  cases h2
                  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **THEOREM (`compileEntrypointCertified` Enforces All 3 Kernel-Verified Certificates)**:
    Whenever `compileEntrypointCertified env entryName opts = .ok r`:
    1. `OptimizeProofs.certifyLoweredProg r.rawProg = true` (post-lowering IR/ABI well-formedness),
    2. `OptimizeProofs.validateOptProgram r.rawProg r.optProg r.optCert = true` (whole-program SSA optimizer),
    3. `ProgramRefinement.validateProgramRefinement r.optProg r.entryCert r.helperCerts = true`
       (RegAlloc + sBPF v3 CodeGen), and
    4. `r.rawProg` and `r.optProg` are **bidirectionally semantically equivalent** under
       `CompileProofs.solanaSyscallSem` (`evalIRProg`)! -/
theorem compileEntrypointCertifiedCore_facts
    (env : Lean.Environment) (entryName : Lean.Name)
    (r : CertifiedCompileResult)
    (h : compileEntrypointCertifiedCore env entryName = .ok r) :
    (OptimizeProofs.certifyLoweredProg r.rawProg = true ∧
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
     r.rawProg.entry.stackAllocBytes = r.optProg.entry.stackAllocBytes)) ∧
    checkRodataCert r.optProg r.rawProg.rodataTables = true ∧
    (r.insns = r.prePeepholeInsns ∧ r.elfBytes = r.prePeepholeElf ∧ r.lowerValid = true ∧
      r.optValid = true ∧ r.refinementValid = true ∧
      r.insns = CertifiedEmission.certifiedInsns r.optProg r.entryCert r.helperCerts) := by
  unfold compileEntrypointCertifiedCore at h
  dsimp only [bind, Except.bind, pure, Except.pure] at h
  cases hLow : lowerEntrypoint env entryName with
  | error _ =>
    rw [hLow] at h
    cases h
  | ok prog =>
    rw [hLow] at h
    dsimp only at h
    have hSafe : validateTraceSpillSafe prog = none := by
      cases hs : validateTraceSpillSafe prog with
      | some _ =>
        rw [hs] at h
        cases h
      | none => rfl
    rw [hSafe] at h
    dsimp only at h
    cases hLC : OptimizeProofs.certifyLoweredProg prog with
    | false =>
      rw [hLC] at h
      simp at h
    | true =>
      rw [hLC] at h
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hOC : OptimizeProofs.validateOptProgram prog
          (OptimizeProofs.optimizeProgramWithCert prog).1
          (OptimizeProofs.optimizeProgramWithCert prog).2 with
      | false =>
        rw [hOC] at h
        simp at h
      | true =>
        rw [hOC] at h
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hCfg : validateProgramCFG (OptimizeProofs.optimizeProgramWithCert prog).1 with
        | error _ =>
          rw [hCfg] at h
          cases h
        | ok _ =>
          rw [hCfg] at h
          dsimp only at h
          cases hValE : validateFuncAlloc (OptimizeProofs.optimizeProgramWithCert prog).1.entry
              (buildFuncCert (OptimizeProofs.optimizeProgramWithCert prog).1.entry).alloc with
          | error _ =>
            rw [hValE] at h
            cases h
          | ok _ =>
            rw [hValE] at h
            dsimp only at h
            split at h
            · cases h
            · cases hRef : validateProgramRefinement (OptimizeProofs.optimizeProgramWithCert prog).1
                  (buildFuncCert (OptimizeProofs.optimizeProgramWithCert prog).1.entry)
                  ((OptimizeProofs.optimizeProgramWithCert prog).1.helpers.toList.map buildFuncCert) with
              | false =>
                rw [hRef] at h
                simp at h
              | true =>
                rw [hRef] at h
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                split at h
                · cases h
                · cases hValS : validateSbpfProgram entryName.toString _
                    (OptimizeProofs.optimizeProgramWithCert prog).1.rodata.size with
                  | error _ =>
                    rw [hValS] at h
                    cases h
                  | ok _ =>
                    rw [hValS] at h
                    dsimp only at h
                    cases hElf : emitElf _ (OptimizeProofs.optimizeProgramWithCert prog).1.rodata with
                    | error _ =>
                      rw [hElf] at h
                      cases h
                    | ok elfPair =>
                      rw [hElf] at h
                      dsimp only at h
                      split at h
                      · cases h
                      · rename_i text _
                        cases hCheck : verifyCertifiedRodata elfPair.1 text.bytes
                            (OptimizeProofs.optimizeProgramWithCert prog).1 prog.rodataTables with
                        | error _ => simp [hCheck, Except.mapError] at h
                        | ok _ =>
                          rw [hCheck] at h
                          have hRo : checkRodataCert
                              (OptimizeProofs.optimizeProgramWithCert prog).1 prog.rodataTables = true := by
                            unfold verifyCertifiedRodata validateRodataCert at hCheck
                            cases hrc : checkRodataCert
                                (OptimizeProofs.optimizeProgramWithCert prog).1 prog.rodataTables with
                            | false =>
                              rw [hrc] at hCheck
                              cases hCheck
                            | true => rfl
                          cases h
                          refine ⟨⟨hLC, hOC, hRef,
                            OptimizeProofs.validateOptProgram_solana_sound prog _ _ hOC⟩, hRo,
                            rfl, rfl, rfl, rfl, rfl, ?_⟩
                          exact CertifiedEmission.emission_loop_eq_foldl _ _ _ ‹_›

/-- All existing guarantees survive policy and presentation changes. -/
theorem compileEntrypointCertifiedWith_facts
    (mode : CertificationMode) (env : Lean.Environment) (entry : Lean.Name) (opts : CompileOptions)
    (r : CertifiedCompileResult) (h : compileEntrypointCertifiedWith mode env entry opts = .ok r) :
    ∃ c, compileEntrypointCertifiedCore env entry = .ok c ∧
      r.rawProg = c.rawProg ∧ r.optProg = c.optProg ∧ r.optCert = c.optCert ∧
      r.entryCert = c.entryCert ∧ r.helperCerts = c.helperCerts ∧
      r.insns = c.insns ∧ r.elfBytes = c.elfBytes ∧
      r.prePeepholeInsns = c.prePeepholeInsns ∧ r.prePeepholeElf = c.prePeepholeElf ∧
      r.lowerValid = c.lowerValid ∧ r.optValid = c.optValid ∧ r.refinementValid = c.refinementValid := by
  unfold compileEntrypointCertifiedWith at h
  cases hc : compileEntrypointCertifiedCore env entry with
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
        cases h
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
      LowerEndToEnd.validateLowerProgram ev.monoProg ev.rodata r.rawProg ev.lowerCert = true ∧
      LowerSemantics.LowerRefines ev.monoProg ev.rodata r.rawProg := by
  unfold compileEntrypointCertifiedStrict compileEntrypointCertifiedWith at h
  cases hc : compileEntrypointCertifiedCore env entry with
  | error msg => simp [hc, bind, Except.bind] at h
  | ok c =>
    simp only [hc, bind, Except.bind] at h
    cases hev : LowerTrace.emit env entry (c.withOptions opts).rawProg with
    | error msg => simp [hev, Except.mapError] at h
    | ok ev =>
      simp only [hev, Except.mapError] at h
      cases h
      have hv := LowerTrace.emit_valid env entry _ ev hev
      exact ⟨ev, rfl, rfl, LowerTrace.emit_extracted env entry _ ev hev, hv,
        LowerEndToEnd.validateLowerProgram_sound _ _ _ _ hv⟩

end LeanSVM.Compiler.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.Proofs.compileEntrypoint"

#print axioms LeanSVM.Compiler.Proofs.compileEntrypointCertified_certifies_lower
