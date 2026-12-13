import LeanSVM.Compiler.LowerDisplacedLayout
import LeanSVM.Compiler.LowerClockRelocate
import LeanSVM.Compiler.LowerClockNoEscape
import LeanSVM.Verify.Hygiene

/-!
Modular leaf lemmas composing displaced clock relocation with pointer non-escape
(Step 98e3c, Ref #69, #70).
-/

namespace LeanSVM.Compiler.LowerClockRegionSim

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerStackAlloc LeanSVM.Compiler.LowerDisplacedLayout
open LeanSVM.Compiler.LowerClockRelocate LeanSVM.Compiler.LowerClockNoEscape
open LeanSVM.Verify

theorem clock_region_bind_slot_matches (vm : VarMap) (env : MonoEnv)
    (st : LeanSVM.Compiler.LowerProofs.IRState)
    (ptrVar slotVar : MonoVar) (rSlot : VReg) (ptr ts : UInt64)
    (hdead : varMapAvoids ptrVar vm = true)
    (hslot : st.vregs rSlot = ts)
    (hv : ∀ p ∈ vm, p.1 ≠ slotVar → ∃ w, env.vars p.1 = some w ∧ p.2.Matches st w)
    (hslotRep : ∀ p ∈ vm, p.1 = slotVar → p.2 = .reg rSlot) :
    ∀ p ∈ vm, ∃ w, ((env.bind ptrVar (.scalar ptr)).bind slotVar (.scalar ts)).vars p.1 = some w ∧
      p.2.Matches st w := by
  intro p hp
  by_cases hs : p.1 = slotVar
  · refine ⟨.scalar ts, ?_, ?_⟩
    · simp [MonoEnv.bind, hs]
    · have hrep : p.2 = .reg rSlot := hslotRep p hp hs
      rw [hrep]
      simp [VarRep.Matches, hslot]
  · have hne : p.1 ≠ ptrVar := (varMapAvoids_iff ptrVar vm).mp hdead p hp
    obtain ⟨w, hw, hm⟩ := hv p hp hs
    refine ⟨w, ?_, hm⟩
    simp [MonoEnv.bind, hs, hne, hw]

theorem clock_region_mem_and_slot (P : Ptr → Prop) (a b : Ptr) (s1 s2 : SvmState)
    (hslot : s1.slot = s2.slot)
    (hmem : ∀ x, ¬ P x → s1.mem x = s2.mem x)
    (ha : a ≠ 0 ∧ a.toNat < ACC_MEM_LO.toNat ∧ a.toNat % 8 = 0 ∧ a.toNat + 40 ≤ 2 ^ 64)
    (hb : b ≠ 0 ∧ b.toNat < ACC_MEM_LO.toNat ∧ b.toNat % 8 = 0 ∧ b.toNat + 40 ≤ 2 ^ 64)
    (hPa : ∀ x, inSpan a 40 x → P x) (hPb : ∀ x, inSpan b 40 x → P x) :
    ∃ t1 t2, sysGetClock a s1 = .ok 0 t1 ∧ sysGetClock b s2 = .ok 0 t2 ∧
      rawLoadU64 a t1 = .ok s1.slot t1 ∧ rawLoadU64 b t2 = .ok s1.slot t2 ∧
      (∀ x, ¬ P x → t1.mem x = t2.mem x) ∧
      t1.toMeta = s1.toMeta ∧ t2.toMeta = s2.toMeta := by
  have hag := clock_relocate_agree_outside P a b s1 s2 hmem hslot ha hb hPa hPb
  refine ⟨clockWrite a s1, clockWrite b s2,
    clock_runs a s1 ha.1 ha.2.1 ha.2.2.1,
    clock_runs b s2 hb.1 hb.2.1 hb.2.2.1,
    hag.2.1, hag.2.2, hag.1,
    clock_write_preserves_meta a s1, clock_write_preserves_meta b s2⟩

end LeanSVM.Compiler.LowerClockRegionSim

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerClockRegionSim."

#print axioms LeanSVM.Compiler.LowerClockRegionSim.clock_region_bind_slot_matches
#print axioms LeanSVM.Compiler.LowerClockRegionSim.clock_region_mem_and_slot
