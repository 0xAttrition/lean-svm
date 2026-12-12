import LeanSVM.Compiler.Certify
import LeanSVM.Verify.Hygiene

/-!
# Step 23: Certified emission is exact

`compileEntrypointCertified` ships the instruction stream produced by `generateFuncCodeWithAlloc`
for the entry function followed by every helper in certificate order, with no unverified peephole
pass. This file proves that `r.insns`, `r.elfBytes` equal the certified pre-peephole artifacts, that
all three validity flags are set, and that `r.insns` is exactly `certifiedInsns` of the certified
optimized program and its certificates.
-/

namespace LeanSVM.Compiler.CertifiedEmission

open Lean
open LeanSVM.Compiler.ProgramRefinement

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

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.CertifiedEmission."
