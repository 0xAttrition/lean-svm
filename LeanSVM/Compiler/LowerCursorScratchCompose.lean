import LeanSVM.Compiler.LowerCursorScratch
import LeanSVM.Compiler.LowerCursorABILift
import LeanSVM.Compiler.LowerScratchCore
import LeanSVM.Verify.Hygiene

/-!
Modular leaf lemmas for composing scratch-aware cursor observations and monotonicity
(Step 98e3d, Ref #69, #70).
-/

namespace LeanSVM.Compiler.LowerCursorScratchCompose

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerIRBridge
open LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerStackAlloc LeanSVM.Compiler.LowerStackAlloc.Cursor
open LeanSVM.Compiler.LowerABIEndToEnd.Cursor LeanSVM.Compiler.LowerScratchObs
open LeanSVM.Compiler.LowerCursorScratch LeanSVM.Compiler.LowerCursorABILift

theorem cursor_obs_weaken_empty (priv : Input → Ptr → Prop) (x : Input) (y z : Output)
    (h : CursorObsEq { x with privateRegion := fun _ => False } y z) :
    CursorObsEqOutside priv x y z := by
  exact ⟨h.1, h.2.1,
    LeanSVM.Compiler.ProgramRefinement.MemAgreeOutside.mono h.2.2
      (fun _ hF => False.elim hF)⟩

theorem lowerRefinesCursorAt_mono {P Q : Input → Ptr → Prop}
    {m : MonoProgram} {ro : MonoRodata} {p : Program} {x : Input}
    (h : LowerRefinesCursorAt P m ro p x)
    (hsub : ∀ addr, P x addr → Q x addr) :
    LowerRefinesCursorAt Q m ro p x := by
  intro y hy
  obtain ⟨z, hz, ho⟩ := h y hy
  exact ⟨z, hz, ObsEqOutside.weaken ho hsub⟩

theorem lowerRefinesCursorAt_combined_lower {P Q : Input → Ptr → Prop}
    {m : MonoProgram} {ro : MonoRodata} {p : Program} {x : Input}
    (h : LowerRefinesCursorAt P m ro p x) :
    LowerRefinesCursorAt (CombinedPrivate P Q) m ro p x := by
  intro y hy
  obtain ⟨z, hz, ho⟩ := h y hy
  exact ⟨z, hz, ObsEqOutside.weaken_lower ho⟩

end LeanSVM.Compiler.LowerCursorScratchCompose

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerCursorScratchCompose."

#print axioms LeanSVM.Compiler.LowerCursorScratchCompose.cursor_obs_weaken_empty
#print axioms LeanSVM.Compiler.LowerCursorScratchCompose.lowerRefinesCursorAt_mono
#print axioms LeanSVM.Compiler.LowerCursorScratchCompose.lowerRefinesCursorAt_combined_lower
