import LeanSVM.Compiler.LowerABIEndToEnd
import LeanSVM.Verify.Hygiene

/-!
Modular leaf lemmas lifting ABI scratch invariants and safe traces across allocation-cursor rebasing
(Step 98e3d, Ref #69, #70).
-/

namespace LeanSVM.Compiler.LowerCursorScratch

open LeanSVM LeanSVM.Compiler LowerSource LowerSemantics LowerObservation LowerCertificate
open LowerScratchObs LowerStackAlloc LowerStackAlloc.Cursor LowerABIEndToEnd

theorem cursor_abiInvariant_rebase (ctx : LowerCtx) (x : Input) (sp : UInt64)
    (code : MonoCode) (env : MonoEnv) (k : MonoKont) (mc : MonoMach) :
    ABIInvariant ctx x (.running code env k mc) ↔
      ABIInvariant ctx x (rebaseState sp (.running code env k mc)) := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro code env k mc hEq
        cases hEq
        exact h.1 code env k mc rfl
      · intro dst fn args body env k mc w addr hEq
        cases hEq
        exact h.2 dst fn args body env k mc w addr rfl
    · intro h
      refine ⟨?_, ?_⟩
      · intro code env k mc hEq
        cases hEq
        exact h.1 code env k (rebaseMach sp mc) rfl
      · intro dst fn args body env k mc w addr hEq
        cases hEq
        exact h.2 dst fn args body env k (rebaseMach sp mc) w addr rfl

theorem rebase_preserves_safe_star (m : MonoProgram) (ro : MonoRodata) (sp : UInt64)
    (s t : MonoState) (hs : MonoStepStar m ro s t)
    (hsafe : ∀ c env k mc, MonoStepStar m ro s (.running c env k mc) → SafeCode c) :
    MonoStepStar m ro (rebaseState sp s) (rebaseState sp t) := by
  induction hs with
      | refl s => exact MonoStepStar.refl _
      | step hstep hreach ih =>
        cases hstep with
        | letVal he =>
          exact MonoStepStar.step
            (step_rebase sp (hsafe _ _ _ _ (.refl _)) (MonoStep.letVal he))
            (ih (fun c' env' k' mc' hreach' =>
              hsafe c' env' k' mc' (.step (MonoStep.letVal he) hreach')))
        | letCall he =>
          exact MonoStepStar.step
            (step_rebase sp (hsafe _ _ _ _ (.refl _)) (MonoStep.letCall he))
            (ih (fun c' env' k' mc' hreach' =>
              hsafe c' env' k' mc' (.step (MonoStep.letCall he) hreach')))
        | letTrap he =>
          exact MonoStepStar.step
            (step_rebase sp (hsafe _ _ _ _ (.refl _)) (MonoStep.letTrap he))
            (ih (fun c' env' k' mc' hreach' =>
              hsafe c' env' k' mc' (.step (MonoStep.letTrap he) hreach')))
        | jpDef =>
          exact MonoStepStar.step
            (step_rebase sp (hsafe _ _ _ _ (.refl _)) (MonoStep.jpDef))
            (ih (fun c' env' k' mc' hreach' =>
              hsafe c' env' k' mc' (.step MonoStep.jpDef hreach')))
        | jmp he =>
          exact MonoStepStar.step
            (step_rebase sp (hsafe _ _ _ _ (.refl _)) (MonoStep.jmp he))
            (ih (fun c' env' k' mc' hreach' =>
              hsafe c' env' k' mc' (.step (MonoStep.jmp he) hreach')))
        | jmpTrap he =>
          exact MonoStepStar.step
            (step_rebase sp (hsafe _ _ _ _ (.refl _)) (MonoStep.jmpTrap he))
            (ih (fun c' env' k' mc' hreach' =>
              hsafe c' env' k' mc' (.step (MonoStep.jmpTrap he) hreach')))
        | casesTake he =>
          exact MonoStepStar.step
            (step_rebase sp (hsafe _ _ _ _ (.refl _)) (MonoStep.casesTake he))
            (ih (fun c' env' k' mc' hreach' =>
              hsafe c' env' k' mc' (.step (MonoStep.casesTake he) hreach')))
        | casesTrap he =>
          exact MonoStepStar.step
            (step_rebase sp (hsafe _ _ _ _ (.refl _)) (MonoStep.casesTrap he))
            (ih (fun c' env' k' mc' hreach' =>
              hsafe c' env' k' mc' (.step (MonoStep.casesTrap he) hreach')))
        | retTop he =>
          exact MonoStepStar.step
            (step_rebase sp (hsafe _ _ _ _ (.refl _)) (MonoStep.retTop he))
            (ih (fun c' env' k' mc' hreach' =>
              hsafe c' env' k' mc' (.step (MonoStep.retTop he) hreach')))
        | retTopBad he =>
          exact MonoStepStar.step
            (step_rebase sp (hsafe _ _ _ _ (.refl _)) (MonoStep.retTopBad he))
            (ih (fun c' env' k' mc' hreach' =>
              hsafe c' env' k' mc' (.step (MonoStep.retTopBad he) hreach')))
        | retFrame he =>
          exact MonoStepStar.step
            (step_rebase sp (hsafe _ _ _ _ (.refl _)) (MonoStep.retFrame he))
            (ih (fun c' env' k' mc' hreach' =>
              hsafe c' env' k' mc' (.step (MonoStep.retFrame he) hreach')))
        | retFrameBad he =>
          exact MonoStepStar.step
            (step_rebase sp (hsafe _ _ _ _ (.refl _)) (MonoStep.retFrameBad he))
            (ih (fun c' env' k' mc' hreach' =>
              hsafe c' env' k' mc' (.step (MonoStep.retFrameBad he) hreach')))
        | unreach =>
          exact MonoStepStar.step
            (step_rebase sp (hsafe _ _ _ _ (.refl _)) MonoStep.unreach)
            (ih (fun c' env' k' mc' hreach' =>
              hsafe c' env' k' mc' (.step MonoStep.unreach hreach')))

theorem cursor_safe_rebase_halted (m : MonoProgram) (ro : MonoRodata) (sp : UInt64)
    (code : MonoCode) (env : MonoEnv) (k : MonoKont) (mc : MonoMach) (y : Output)
    (hs : MonoStepStar m ro (.running code env k mc) (.halted y))
    (hsafe : ∀ c e k' m', MonoStepStar m ro (.running code env k mc) (.running c e k' m') → SafeCode c) :
    MonoStepStar m ro (.running code env k (rebaseMach sp mc)) (.halted (rebaseOutput sp y)) := by
    exact rebase_preserves_safe_star m ro sp (.running code env k mc) (.halted y) hs hsafe

theorem cursor_obs_outside_of_rebase (priv : Input → Ptr → Prop) (x : Input)
    (sp : UInt64) (y z : Output)
    (h : ObsEqOutside priv x (rebaseOutput sp y) z) :
    CursorObsEqOutside priv x y z := by
    exact ⟨h.1, congrArg (fun host => { host with stackSp := 0 }) h.2.1, h.2.2⟩

end LeanSVM.Compiler.LowerCursorScratch

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerCursorScratch."

#print axioms LeanSVM.Compiler.LowerCursorScratch.cursor_abiInvariant_rebase
#print axioms LeanSVM.Compiler.LowerCursorScratch.rebase_preserves_safe_star
#print axioms LeanSVM.Compiler.LowerCursorScratch.cursor_safe_rebase_halted
#print axioms LeanSVM.Compiler.LowerCursorScratch.cursor_obs_outside_of_rebase
