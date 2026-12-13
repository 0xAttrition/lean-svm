import LeanSVM.Compiler.LowerStackAlloc
import LeanSVM.Verify.Hygiene

/-!
Modular leaf geometry lemmas for displaced private stack buffers below ABI reservations
(Step 98e3c, Ref #69, #70).
-/

namespace LeanSVM.Compiler.LowerDisplacedLayout

open LeanSVM.Compiler LeanSVM.Compiler.LowerStackAlloc

theorem displaced_buffer_avoids_abi16 (off : Int16) (bytes : Nat)
    (hfit : off.toInt + (align8 bytes : Int) ≤ -16) (hb : bytes ≤ align8 bytes)
    (i j : Nat) (hi : i < bytes) (hj : j < 16) :
    off.toInt + (i : Int) ≠ (-16 : Int) + (j : Int) := by
    omega

theorem displaced_layout_inFrame (f : Func) (site : Site)
    (hl : Layout f site) (hdisp : site.off.toInt + (align8 site.bytes : Int) ≤ -16) :
    site.bytes ≤ 4096 ∧
    ∀ k : Nat, k < align8 site.bytes →
      -(f.stackAllocBytes : Int) ≤ site.off.toInt + (k : Int) ∧
      site.off.toInt + (k : Int) < -16 := by
    have hsb := hl.size_bound
    obtain ⟨hpos, halign, hslot, htop, hsep⟩ := hl
    obtain ⟨hmod, hlo, hneg, h8⟩ := hslot
    refine ⟨hsb, fun k hk => ?_⟩
    have hk' : (k : Int) < (align8 site.bytes : Int) := by exact_mod_cast hk
    have hA : (align8 site.bytes : Int) ≤ site.off.toInt + (align8 site.bytes : Int) - site.off.toInt := by
      omega
    have hB : site.off.toInt + (align8 site.bytes : Int) - site.off.toInt ≤ -16 - site.off.toInt := by
      omega
    have hC : (k : Int) ≤ -16 - site.off.toInt - 1 := by omega
    have hD : site.off.toInt + (k : Int) ≤ -17 := by omega
    have hE : site.off.toInt + (k : Int) < -16 := by omega
    have hF : -(f.stackAllocBytes : Int) ≤ site.off.toInt := by omega
    have hG : site.off.toInt + (k : Int) ≥ -(f.stackAllocBytes : Int) := by omega
    exact ⟨hG, hE⟩

theorem displaced_buffer_avoids_reservations (f : Func) (site : Site)
    (hl : Layout f site) (r : Int16) (hr : r ∈ reservations f site)
    (i j : Nat) (hi : i < align8 site.bytes) (hj : j < 8) :
    site.off.toInt + (i : Int) ≠ r.toInt + (j : Int) := by
    have hsep := hl.2.2.2.2 r hr
    rcases hsep with hlo | hhi
    · omega
    · omega

end LeanSVM.Compiler.LowerDisplacedLayout

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerDisplacedLayout."

#print axioms LeanSVM.Compiler.LowerDisplacedLayout.displaced_buffer_avoids_abi16
#print axioms LeanSVM.Compiler.LowerDisplacedLayout.displaced_layout_inFrame
#print axioms LeanSVM.Compiler.LowerDisplacedLayout.displaced_buffer_avoids_reservations
