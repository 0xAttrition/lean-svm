import LeanSVM.Compiler.LowerABIEndToEnd
import LeanSVM.Verify.Hygiene

/-!
Modular leaf lemmas for suspended trivial tail frames under `ABIFramesScoped`
(Step 98f3b, Ref #69, #70).
-/

namespace LeanSVM.Compiler.LowerTailTaggedWait

open LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerIRBridge
open LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerABIEndToEnd

theorem abiFramesScoped_tail_lift {ctx x m ic label i ds dst env k ks cs}
    (hdst : dst ∈ ds)
    (hk : ABIFramesScoped ctx x m ic label (.direct i) k ks cs) :
    ABIFramesScoped ctx x m ic label (.loop i ds) (.call dst (.ret dst) env :: k) ks cs := by
  exact ABIFramesScoped.tail hdst (ABIFramesScoped.lift hk)

theorem abiFramesScoped_tail_stack {ctx x m ic label i ds k ks cs}
    (frames : List (MonoVar × MonoEnv))
    (hds : ∀ f ∈ frames, f.1 ∈ ds)
    (hk : ABIFramesScoped ctx x m ic label (.loop i ds) k ks cs) :
    ABIFramesScoped ctx x m ic label (.loop i ds)
      (frames.map (fun f => MonoFrame.call f.1 (.ret f.1) f.2) ++ k) ks cs := by
  induction frames with
  | nil => exact hk
  | cons f rest ih =>
    have h1 : ABIFramesScoped ctx x m ic label (.loop i ds)
        (rest.map (fun f => MonoFrame.call f.1 (.ret f.1) f.2) ++ k) ks cs := by
      apply ih
      intro g hg
      exact hds g (List.mem_cons_of_mem f hg)
    have h2 : ABIFramesScoped ctx x m ic label (.loop i ds)
        ((MonoFrame.call f.1 (.ret f.1) f.2 ::
          rest.map (fun f => MonoFrame.call f.1 (.ret f.1) f.2)) ++ k) ks cs := by
      apply ABIFramesScoped.tail (hds f (List.mem_cons_self ..)) h1
    simpa using h2

end LeanSVM.Compiler.LowerTailTaggedWait

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerTailTaggedWait."

#print axioms LeanSVM.Compiler.LowerTailTaggedWait.abiFramesScoped_tail_lift
#print axioms LeanSVM.Compiler.LowerTailTaggedWait.abiFramesScoped_tail_stack
