import LeanSVM.Compiler.LowerValue
import LeanSVM.Verify.Hygiene

/-!
Modular leaf lemmas for fact-checked zero-instruction widening (`UInt8/16/32.toUInt*`)
(Step 98e2e+, Ref #69, #70).
-/

namespace LeanSVM.Compiler.LowerWidenZeroStep

open LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.LowerRegFacts
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.LowerCertificate

theorem widen_zero_step_evalPrim (ro : MonoRodata) (mc : MonoMach)
    (fn : Lean.Name) (w : UInt64)
    (h : (fn = `UInt8.toUInt16 ∧ w &&& 255 = w) ∨
      (fn = `UInt8.toUInt32 ∧ w &&& 255 = w) ∨
      (fn = `UInt8.toUInt64 ∧ w &&& 255 = w) ∨
      (fn = `UInt16.toUInt32 ∧ w &&& 65535 = w) ∨
      (fn = `UInt16.toUInt64 ∧ w &&& 65535 = w) ∨
      (fn = `UInt32.toUInt64 ∧ w &&& 4294967295 = w)) :
    evalPrim ro fn [.scalar w] mc = .val (.scalar w) mc := by
  rcases h with ⟨rfl, hw⟩ | ⟨rfl, hw⟩ | ⟨rfl, hw⟩ | ⟨rfl, hw⟩ | ⟨rfl, hw⟩ | ⟨rfl, hw⟩
  · change RhsOut.val (.scalar ((w &&& 255) &&& 65535)) mc = RhsOut.val (.scalar w) mc
    rw [UInt64.and_assoc]
    change RhsOut.val (.scalar (w &&& 255)) mc = RhsOut.val (.scalar w) mc
    rw [hw]
  · change RhsOut.val (.scalar ((w &&& 255) &&& 4294967295)) mc = RhsOut.val (.scalar w) mc
    rw [UInt64.and_assoc]
    change RhsOut.val (.scalar (w &&& 255)) mc = RhsOut.val (.scalar w) mc
    rw [hw]
  · change RhsOut.val (.scalar ((w &&& 255) &&& 18446744073709551615)) mc = RhsOut.val (.scalar w) mc
    rw [UInt64.and_assoc]
    change RhsOut.val (.scalar (w &&& 255)) mc = RhsOut.val (.scalar w) mc
    rw [hw]
  · change RhsOut.val (.scalar ((w &&& 65535) &&& 4294967295)) mc = RhsOut.val (.scalar w) mc
    rw [UInt64.and_assoc]
    change RhsOut.val (.scalar (w &&& 65535)) mc = RhsOut.val (.scalar w) mc
    rw [hw]
  · change RhsOut.val (.scalar ((w &&& 65535) &&& 18446744073709551615)) mc = RhsOut.val (.scalar w) mc
    rw [UInt64.and_assoc]
    change RhsOut.val (.scalar (w &&& 65535)) mc = RhsOut.val (.scalar w) mc
    rw [hw]
  · change RhsOut.val (.scalar ((w &&& 4294967295) &&& 18446744073709551615)) mc = RhsOut.val (.scalar w) mc
    rw [UInt64.and_assoc]
    change RhsOut.val (.scalar (w &&& 4294967295)) mc = RhsOut.val (.scalar w) mc
    rw [hw]

def widenMask? : Lean.Name → Option UInt64
  | `UInt8.toUInt16 | `UInt8.toUInt32 | `UInt8.toUInt64 => some 255
  | `UInt16.toUInt32 | `UInt16.toUInt64 => some 65535
  | `UInt32.toUInt64 => some 4294967295
  | _ => none

theorem widen_zero_step_hasMask (ro : MonoRodata) (mc : MonoMach)
    (fs : List RegFact) (r : LeanSVM.Compiler.VReg) (st : IRState)
    (fn : Lean.Name) (m : UInt64)
    (hw : widenMask? fn = some m) (hm : hasMask fs r m = true)
    (hf : FactsHold fs st) :
    evalPrim ro fn [.scalar (st.vregs r)] mc = .val (.scalar (st.vregs r)) mc := by
  have hmask : st.vregs r &&& m = st.vregs r := hasMask_sound hf hm
  apply widen_zero_step_evalPrim ro mc fn (st.vregs r)
  unfold widenMask? at hw
  split at hw
  · injection hw with h
    subst h
    exact Or.inl ⟨rfl, hmask⟩
  · injection hw with h
    subst h
    exact Or.inr (Or.inl ⟨rfl, hmask⟩)
  · injection hw with h
    subst h
    exact Or.inr (Or.inr (Or.inl ⟨rfl, hmask⟩))
  · injection hw with h
    subst h
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hmask⟩)))
  · injection hw with h
    subst h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hmask⟩))))
  · injection hw with h
    subst h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hmask⟩))))
  · cases hw

theorem widen_zero_step_matches_self (fs : List RegFact) (r : LeanSVM.Compiler.VReg)
    (st : IRState) (m : UInt64) (v : MonoVal)
    (hm : hasMask fs r m = true) (hf : FactsHold fs st)
    (hr : (VarRep.reg r).Matches st v) :
    ∃ w : UInt64, v = .scalar w ∧ w &&& m = w ∧ (VarRep.reg r).Matches st (.scalar w) := by
  match v, hr with
  | .scalar w, hr =>
    have h1 : st.vregs r &&& m = st.vregs r := hasMask_sound hf hm
    have h2 : st.vregs r = w := hr
    refine ⟨w, rfl, ?_, hr⟩
    rw [← h2]
    exact h1

end LeanSVM.Compiler.LowerWidenZeroStep

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerWidenZeroStep."

#print axioms LeanSVM.Compiler.LowerWidenZeroStep.widen_zero_step_evalPrim
#print axioms LeanSVM.Compiler.LowerWidenZeroStep.widen_zero_step_hasMask
#print axioms LeanSVM.Compiler.LowerWidenZeroStep.widen_zero_step_matches_self
