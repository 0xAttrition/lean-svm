import LeanSVM.Compiler.LowerABIEndToEnd
import LeanSVM.Compiler.LowerCursorScratch
import LeanSVM.Verify.Hygiene

/-!
Modular leaf lemma generalizing `Cursor.ordinary` to arbitrary continuation specs `K`
(Step 98e3d, Ref #69, #70).
-/

namespace LeanSVM.Compiler.LowerCursorABILift

open LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerIRBridge
open LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerStackAlloc LeanSVM.Compiler.LowerStackAlloc.Cursor
open LeanSVM.Compiler.LowerABIEndToEnd.Cursor

theorem cursor_ordinary_with_kont {K : KontSpec} {ctx n}
    (hsim : NodeSimulationWith K LowerEndToEnd.EmptyPrivate ctx n)
    (hsafe : SafeCode n.srcCode) :
    SimulationWith K ctx n := by
  intro ks x ms ic cs hr _
  obtain ⟨code, env, k, mc, hms, hc, hr⟩ := hr
  have hcode : code = n.srcCode := by
    obtain ⟨c, e, kont, mach, he, hc, _⟩ := hr
    cases he
    exact hc
  subst ms
  obtain ⟨hh, hn⟩ := hsim ks { x with privateRegion := fun _ => False } _ ic cs hr (fun _ h => h)
  constructor
  · intro y hstep
    obtain ⟨ic', z, hseg, hret, ho⟩ := hh (rebaseOutput ic.env.stackSp y)
      (step_rebase _ (hcode ▸ hsafe) hstep)
    refine ⟨ic', z, hseg, hret, ho.1, ?_, fun addr _ => ho.2.2 addr (fun h => h)⟩
    have hh := congrArg observeHost ho.2.1
    exact hh
  · intro code' env' k' mc' hstep
    obtain ⟨j, hj, n', ks', ic', cs', hnode, hseg, hr'⟩ :=
      hn code' env' k' (rebaseMach ic.env.stackSp mc') (step_rebase _ (hcode ▸ hsafe) hstep)
    have hsp : ic'.env.stackSp = ic.env.stackSp := by
      obtain ⟨c, e, kont, mach, he, _, _, _, _, _, _, _, hh, _⟩ := hr'
      cases he
      have hs := congrArg LeanSVM.Compiler.CompileProofs.SvmMeta.stackSp hh
      exact hs
    refine ⟨j, hj, n', ks', ic', cs', hnode, hseg, ?_⟩
    apply rel_of_rebased
    rw [hsp]
    exact hr'

end LeanSVM.Compiler.LowerCursorABILift

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerCursorABILift."

#print axioms LeanSVM.Compiler.LowerCursorABILift.cursor_ordinary_with_kont
