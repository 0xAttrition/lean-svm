import LeanSVM.Compiler.LowerHelperABI

namespace LeanSVM.Compiler.LowerScratchObs

open LeanSVM LeanSVM.Compiler LowerObservation LowerSemantics LowerSource ProgramRefinement

/-- An input-dependent memory privacy policy, independent of `Input.privateRegion`. -/
def ObsEqOutside (priv : Input → Ptr → Prop) (x : Input) (a b : Output) : Prop :=
  a.retCode = b.retCode ∧ a.finalHost = b.finalHost ∧
    MemAgreeOutside (priv x) a.finalMem b.finalMem

/-- Input-dependent memory privacy together with the terminal allocation-cursor policy. -/
def CursorObsEqOutside (priv : Input → Ptr → Prop) (x : Input) (a b : Output) : Prop :=
  ObsEqOutside priv x (LowerObservation.observe a) (LowerObservation.observe b)

/-- Source-to-IR refinement with explicit terminal cursor and memory observations. -/
def LowerRefinesCursorAt (priv : Input → Ptr → Prop)
    (m : MonoProgram) (ro : MonoRodata) (p : Program) (x : Input) : Prop :=
  ∀ y, MonoHalts m ro x y → ∃ z, IRHalts p x z ∧ CursorObsEqOutside priv x y z

/-- Lowering ABI scratch and backend spill bytes have distinct owners. -/
def CombinedPrivate (lowerPriv spillPriv : Input → Ptr → Prop) (x : Input) (a : Ptr) : Prop :=
  lowerPriv x a ∨ spillPriv x a

/-- The empty memory policy used by the current lowering composition. -/
def EmptyPrivate (_ : Input) (_ : Ptr) : Prop := False

theorem obsEqOutside_iff (priv : Input → Ptr → Prop) (x : Input) (a b : Output) :
    ObsEqOutside priv x a b ↔ ObsEq { x with privateRegion := priv x } a b :=
  Iff.rfl

theorem ObsEqOutside.refl (priv : Input → Ptr → Prop) (x : Input) (a : Output) :
    ObsEqOutside priv x a a :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

theorem ObsEqOutside.symm {priv : Input → Ptr → Prop} {x : Input} {a b : Output}
    (h : ObsEqOutside priv x a b) : ObsEqOutside priv x b a :=
  ⟨h.1.symm, h.2.1.symm, MemAgreeOutside.symm h.2.2⟩

theorem ObsEqOutside.trans {priv : Input → Ptr → Prop} {x : Input} {a b c : Output}
    (hab : ObsEqOutside priv x a b) (hbc : ObsEqOutside priv x b c) :
    ObsEqOutside priv x a c :=
  ⟨hab.1.trans hbc.1, hab.2.1.trans hbc.2.1, MemAgreeOutside.trans hab.2.2 hbc.2.2⟩

/-- Widening privacy weakens the memory equality obligation. -/
theorem ObsEqOutside.weaken {P Q : Input → Ptr → Prop} {x : Input} {a b : Output}
    (h : ObsEqOutside P x a b) (hsub : ∀ addr, P x addr → Q x addr) :
    ObsEqOutside Q x a b :=
  ⟨h.1, h.2.1, MemAgreeOutside.mono h.2.2 hsub⟩

theorem ObsEqOutside.weaken_lower {P Q : Input → Ptr → Prop} {x : Input} {a b : Output}
    (h : ObsEqOutside P x a b) : ObsEqOutside (CombinedPrivate P Q) x a b :=
  h.weaken (fun _ hp => Or.inl hp)

theorem ObsEqOutside.weaken_spill {P Q : Input → Ptr → Prop} {x : Input} {a b : Output}
    (h : ObsEqOutside Q x a b) : ObsEqOutside (CombinedPrivate P Q) x a b :=
  h.weaken (fun _ hq => Or.inr hq)

/-- Transitivity across independently hidden regions requires only their union. -/
theorem ObsEqOutside.trans_union {P Q : Input → Ptr → Prop} {x : Input} {a b c : Output}
    (hab : ObsEqOutside P x a b) (hbc : ObsEqOutside Q x b c) :
    ObsEqOutside (CombinedPrivate P Q) x a c :=
  hab.weaken_lower.trans hbc.weaken_spill

theorem obsEq_empty_weaken (priv : Input → Ptr → Prop) {x : Input} {a b : Output}
    (h : ObsEq { x with privateRegion := fun _ => False } a b) : ObsEqOutside priv x a b :=
  ObsEqOutside.weaken (P := EmptyPrivate) h (fun _ hp => False.elim hp)

/-- Direct bridge from an input satisfying the legacy empty-private invariant. -/
theorem obsEq_of_empty_private (priv : Input → Ptr → Prop) {x : Input} {a b : Output}
    (he : ∀ addr, ¬ x.privateRegion addr) (h : ObsEq x a b) : ObsEqOutside priv x a b := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro addr _
  exact h.2.2 addr (he addr)

theorem obsEq_empty_combined (P Q : Input → Ptr → Prop) {x : Input} {a b : Output}
    (h : ObsEq { x with privateRegion := fun _ => False } a b) :
    ObsEqOutside (CombinedPrivate P Q) x a b :=
  obsEq_empty_weaken _ h

theorem ObsEqOutside.cursor {P : Input → Ptr → Prop} {x : Input} {a b : Output}
    (h : ObsEqOutside P x a b) : CursorObsEqOutside P x a b :=
  ⟨h.1, congrArg observeHost h.2.1, h.2.2⟩

theorem CursorObsEqOutside.trans_union {P Q : Input → Ptr → Prop} {x : Input} {a b c : Output}
    (h : CursorObsEqOutside P x a b) (h' : CursorObsEqOutside Q x b c) :
    CursorObsEqOutside (CombinedPrivate P Q) x a c := ObsEqOutside.trans_union h h'

/-- Every byte outside both private regions is preserved, whether user memory or otherwise. -/
theorem ObsEqOutside.byte_eq {P Q : Input → Ptr → Prop} {x : Input} {a b : Output}
    (h : ObsEqOutside (CombinedPrivate P Q) x a b) (addr : Ptr)
    (hp : ¬ P x addr) (hq : ¬ Q x addr) : a.finalMem addr = b.finalMem addr :=
  h.2.2 addr (fun hor => hor.elim hp hq)

/-- Geometry premises only. No execution or refinement conclusion is hidden in separation. -/
structure Separated (lowerPriv spillPriv visible : Input → Ptr → Prop) (x : Input) : Prop where
  lower_spill : ∀ addr, lowerPriv x addr → ¬ spillPriv x addr
  lower_visible : ∀ addr, visible x addr → ¬ lowerPriv x addr
  spill_visible : ∀ addr, visible x addr → ¬ spillPriv x addr

theorem Separated.visible_outside {P Q V : Input → Ptr → Prop} {x : Input}
    (h : Separated P Q V x) {addr : Ptr} (hv : V x addr) : ¬ CombinedPrivate P Q x addr :=
  fun hor => hor.elim (h.lower_visible addr hv) (h.spill_visible addr hv)

/-- Source-to-IR refinement for one input, with an explicit lowering scratch policy. -/
def LowerRefinesOutsideAt (priv : Input → Ptr → Prop)
    (m : MonoProgram) (ro : MonoRodata) (p : Program) (x : Input) : Prop :=
  ∀ y, MonoHalts m ro x y → ∃ z, IRHalts p x z ∧ ObsEqOutside priv x y z

/-- Source-to-IR refinement parameterized by lowering scratch over all inputs. -/
def LowerRefinesOutside (priv : Input → Ptr → Prop)
    (m : MonoProgram) (ro : MonoRodata) (p : Program) : Prop :=
  ∀ x, LowerRefinesOutsideAt priv m ro p x

/-- Legacy lowering can always be instantiated at empty privacy and then weakened.
Changing the privacy annotation changes neither source nor IR execution. -/
theorem lowerRefines_weaken {m : MonoProgram} {ro : MonoRodata} {p : Program}
    (h : LowerRefines m ro p) (priv : Input → Ptr → Prop) :
    LowerRefinesOutside priv m ro p := by
  intro x y hy
  obtain ⟨z, hz, heq⟩ := h { x with privateRegion := fun _ => False } y hy
  exact ⟨z, hz, obsEq_empty_weaken priv heq⟩


end LeanSVM.Compiler.LowerScratchObs

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerScratchObs."
