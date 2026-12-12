import LeanSVM.Compiler.CertifyBase
import LeanSVM.Verify.Hygiene

/-!
Certificate-ordered instruction emission and its core equality proofs live in `CertifyBase`.
The public-driver corollary `certified_emission_exact` is re-exported by `Certify` to keep
machine and image validators below the strict driver in the import graph.
-/

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.CertifiedEmission."
