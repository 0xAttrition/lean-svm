import LeanSVM.Compiler.LowerStackAlloc
import LeanSVM.Verify.Hygiene

/-!
Modular leaf correspondence lemmas for relocated private clock-buffer syscalls and slot/timestamp loads
(Step 98e3c, Ref #69, #70).
-/

namespace LeanSVM.Compiler.LowerClockRelocate

open LeanSVM LeanSVM.Verify LeanSVM.Compiler.LowerStackAlloc

theorem clock_relocate_agree_outside (P : Ptr → Prop) (a b : Ptr) (s1 s2 : SvmState)
    (hmem : ∀ x, ¬ P x → s1.mem x = s2.mem x) (hslot : s1.slot = s2.slot)
    (ha : a ≠ 0 ∧ a.toNat < ACC_MEM_LO.toNat ∧ a.toNat % 8 = 0 ∧ a.toNat + 40 ≤ 2 ^ 64)
    (hb : b ≠ 0 ∧ b.toNat < ACC_MEM_LO.toNat ∧ b.toNat % 8 = 0 ∧ b.toNat + 40 ≤ 2 ^ 64)
    (hPa : ∀ x, inSpan a 40 x → P x) (hPb : ∀ x, inSpan b 40 x → P x) :
    (∀ x, ¬ P x → (clockWrite a s1).mem x = (clockWrite b s2).mem x) ∧
    rawLoadU64 a (clockWrite a s1) = .ok s1.slot (clockWrite a s1) ∧
    rawLoadU64 b (clockWrite b s2) = .ok s1.slot (clockWrite b s2) := by
    have hfa := clock_frame a s1 ha.2.2.2
    have hfb := clock_frame b s2 hb.2.2.2
    have h1 : ∀ x, ¬ P x → (clockWrite a s1).mem x = (clockWrite b s2).mem x := by
      intro x hx
      have hna : ¬ inSpan a 40 x := fun h => hx (hPa x h)
      have hnb : ¬ inSpan b 40 x := fun h => hx (hPb x h)
      rw [hfa.1 x hna, hfb.1 x hnb, hmem x hx]
    refine ⟨h1, (clock_reads a s1 ha.1 ha.2.1 ha.2.2.1).1, ?_⟩
    rw [hslot]
    exact (clock_reads b s2 hb.1 hb.2.1 hb.2.2.1).1

theorem clock_relocate_load_ts (a b : Ptr) (s1 s2 : SvmState)
    (hts : s1.unixTimestamp = s2.unixTimestamp)
    (ha : a ≠ 0 ∧ a.toNat < ACC_MEM_LO.toNat ∧ a.toNat % 8 = 0)
    (hb : b ≠ 0 ∧ b.toNat < ACC_MEM_LO.toNat ∧ b.toNat % 8 = 0) :
    rawLoadU64 (a + 32) (clockWrite a s1) = .ok s1.unixTimestamp (clockWrite a s1) ∧
    rawLoadU64 (b + 32) (clockWrite b s2) = .ok s1.unixTimestamp (clockWrite b s2) := by
    have ha' := (clock_reads a s1 ha.1 ha.2.1 ha.2.2).2
    have hb' := (clock_reads b s2 hb.1 hb.2.1 hb.2.2).2
    have hb'' : rawLoadU64 (b + 32) (clockWrite b s2) = .ok s1.unixTimestamp (clockWrite b s2) := by
      rw [hts]
      exact hb'
    exact ⟨ha', hb''⟩

theorem clock_write_preserves_meta (p : Ptr) (s : SvmState) :
    (clockWrite p s).toMeta = s.toMeta := by
  rfl

theorem clock_relocate_syscall_equiv (P : Ptr → Prop) (a b : Ptr) (s1 s2 : SvmState)
    (hmem : ∀ x, ¬ P x → s1.mem x = s2.mem x)
    (ha : a ≠ 0 ∧ a.toNat < ACC_MEM_LO.toNat ∧ a.toNat % 8 = 0 ∧ a.toNat + 40 ≤ 2 ^ 64)
    (hb : b ≠ 0 ∧ b.toNat < ACC_MEM_LO.toNat ∧ b.toNat % 8 = 0 ∧ b.toNat + 40 ≤ 2 ^ 64)
    (hPa : ∀ x, inSpan a 40 x → P x) (hPb : ∀ x, inSpan b 40 x → P x) :
    ∃ t1 t2, sysGetClock a s1 = .ok 0 t1 ∧ sysGetClock b s2 = .ok 0 t2 ∧
      (∀ x, ¬ P x → t1.mem x = t2.mem x) ∧ t1.toMeta = s1.toMeta ∧ t2.toMeta = s2.toMeta := by
    have hne : a ≠ 0 := ha.1
    have hacc : a.toNat < ACC_MEM_LO.toNat := ha.2.1
    have hmod : a.toNat % 8 = 0 := ha.2.2.1
    have hw : a.toNat + 40 ≤ 2 ^ 64 := ha.2.2.2
    have hne2 : b ≠ 0 := hb.1
    have hacc2 : b.toNat < ACC_MEM_LO.toNat := hb.2.1
    have hmod2 : b.toNat % 8 = 0 := hb.2.2.1
    have hw2 : b.toNat + 40 ≤ 2 ^ 64 := hb.2.2.2
    refine ⟨clockWrite a s1, clockWrite b s2, clock_runs a s1 hne hacc hmod,
      clock_runs b s2 hne2 hacc2 hmod2, ?_, (clock_frame a s1 hw).2,
      (clock_frame b s2 hw2).2⟩
    intro x hx
    have h1 := (clock_frame a s1 hw).1 x
    have h2 := (clock_frame b s2 hw2).1 x
    have hxa : ¬ inSpan a 40 x := fun h => hx (hPa x h)
    have hxb : ¬ inSpan b 40 x := fun h => hx (hPb x h)
    rw [h1 hxa, h2 hxb, hmem x hx]

end LeanSVM.Compiler.LowerClockRelocate

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerClockRelocate."

#print axioms LeanSVM.Compiler.LowerClockRelocate.clock_relocate_agree_outside
#print axioms LeanSVM.Compiler.LowerClockRelocate.clock_relocate_load_ts
#print axioms LeanSVM.Compiler.LowerClockRelocate.clock_write_preserves_meta
#print axioms LeanSVM.Compiler.LowerClockRelocate.clock_relocate_syscall_equiv
