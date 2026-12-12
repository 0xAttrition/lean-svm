/- Public certified compilation API and end-to-end refinement.
The driver lives below this facade so the headline theorem can use its enforcement facts.
-/
import LeanSVM.Compiler.CertifiedEndToEnd

namespace LeanSVM.Compiler
export CertifiedEndToEnd (compileEntrypointCertified_refines)
end LeanSVM.Compiler
