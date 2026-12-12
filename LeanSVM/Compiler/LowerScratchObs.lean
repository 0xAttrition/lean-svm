import LeanSVM.Compiler.LowerHelperABI
import LeanSVM.Compiler.CertifiedIR

/-!
Step 57: compose lowering scratch and machine spill observations.
Only memory is quotiented. Return codes and all host metadata remain exact.
The machine premise uses spill privacy alone, so IR may still access ABI scratch.
This module supplies composition, not the ABI-aware lowering validator of Step 65.
-/

namespace LeanSVM.Compiler.LowerScratchObs

open LeanSVM LeanSVM.Compiler
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.LowerSource LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.ProgramMachine LeanSVM.Compiler.ProgramEndToEnd
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.OptimizeProofs LeanSVM.Compiler.CertifiedEmission

/-- An input-dependent memory privacy policy, independent of `Input.privateRegion`. -/
def ObsEqOutside (priv : Input → Ptr → Prop) (x : Input) (a b : Output) : Prop :=
  a.retCode = b.retCode ∧ a.finalHost = b.finalHost ∧
    MemAgreeOutside (priv x) a.finalMem b.finalMem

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

/-- Source-to-IR refinement parameterized by lowering scratch, for the future ABI validator. -/
def LowerRefinesOutside (priv : Input → Ptr → Prop)
    (m : MonoProgram) (ro : MonoRodata) (p : Program) : Prop :=
  ∀ x y, MonoHalts m ro x y → ∃ z, IRHalts p x z ∧ ObsEqOutside priv x y z

/-- Legacy lowering can always be instantiated at empty privacy and then weakened.
Changing the privacy annotation changes neither source nor IR execution. -/
theorem lowerRefines_weaken {m : MonoProgram} {ro : MonoRodata} {p : Program}
    (h : LowerRefines m ro p) (priv : Input → Ptr → Prop) :
    LowerRefinesOutside priv m ro p := by
  intro x y hy
  obtain ⟨z, hz, heq⟩ := h { x with privateRegion := fun _ => False } y hy
  exact ⟨z, hz, obsEq_empty_weaken priv heq⟩

/-- Compose operational source, optimizer, and machine refinements at a fixed input.
The optimizer transports the exact output. Separation ensures that every visible byte
is outside the union, so the conclusion includes equality on all visible addresses.
Union transitivity itself does not require the two private regions to be disjoint. -/
theorem compose_lower_and_machine_obs
    {lowerPriv spillPriv visible : Input → Ptr → Prop}
    {m : MonoProgram} {ro : MonoRodata} {raw opt : Program}
    {insns : Array SBPF.Insn} {x : Input} {source : Output}
    (hsep : Separated lowerPriv spillPriv visible x)
    (hlower : LowerRefinesOutside lowerPriv m ro raw)
    (hopt : ∀ y, IRHalts raw x y → IRHalts opt x y)
    (hmachine : ∀ y, IRHalts opt x y →
      ∃ z, MachineHalts insns opt.rodata x z ∧ ObsEqOutside spillPriv x y z)
    (hsource : MonoHalts m ro x source) :
    ∃ machine, MachineHalts insns opt.rodata x machine ∧
      ObsEqOutside (CombinedPrivate lowerPriv spillPriv) x source machine ∧
      (∀ addr, ¬ lowerPriv x addr → ¬ spillPriv x addr →
        source.finalMem addr = machine.finalMem addr) ∧
      (∀ addr, visible x addr → source.finalMem addr = machine.finalMem addr) := by
  obtain ⟨ir, hir, hl⟩ := hlower x source hsource
  obtain ⟨machine, hm, hs⟩ := hmachine ir (hopt ir hir)
  have hcombined := hl.trans_union hs
  exact ⟨machine, hm, hcombined, hcombined.byte_eq,
    fun addr hv => hcombined.2.2 addr (hsep.visible_outside hv)⟩

/-- Instantiate composition with the existing checked optimizer and machine soundness.
Admissibility is deliberately checked with `spillPriv x`, never with the union:
ABI result and packed-argument words remain accessible to the IR evaluator. -/
theorem compose_validated_lower_and_machine_obs
    {lowerPriv spillPriv visible : Input → Ptr → Prop}
    {m : MonoProgram} {ro : MonoRodata} {raw opt : Program} {cert : OptProgramCert}
    {ec : FuncCert} {hs : List FuncCert} {x : Input} {source : Output}
    (hsep : Separated lowerPriv spillPriv visible x)
    (hlower : LowerRefinesOutside lowerPriv m ro raw)
    (hopt : validateOptProgram raw opt cert = true)
    (hmac : validateMachineProgram opt ec hs = true)
    (hadm : MachineAdmissible opt ec hs { x with privateRegion := spillPriv x })
    (hsource : MonoHalts m ro x source) :
    ∃ machine, MachineHalts (certifiedInsns opt ec hs) opt.rodata x machine ∧
      ObsEqOutside (CombinedPrivate lowerPriv spillPriv) x source machine ∧
      (∀ addr, ¬ lowerPriv x addr → ¬ spillPriv x addr →
        source.finalMem addr = machine.finalMem addr) ∧
      (∀ addr, visible x addr → source.finalMem addr = machine.finalMem addr) := by
  apply compose_lower_and_machine_obs hsep hlower ?_ ?_ hsource
  · intro y hy
    exact (CertifiedIR.IRHalts.opt_of_raw hopt hy).1
  · intro y hy
    obtain ⟨z, hz, hobs⟩ := validateMachineProgram_sound opt ec hs
      { x with privateRegion := spillPriv x } y hmac hadm hy
    exact ⟨z, hz, hobs⟩

/-! Concrete caller frame: one packed word, a 16-byte result pair, and backend spills.
The interval definitions use natural addresses to make absence of wrapping explicit.
-/

/-- Caller-owned ABI bytes `[r10 - 24, r10)`, including one packed argument. -/
def callerScratch (_ : Input) (addr : Ptr) : Prop :=
  0x200000fe8 ≤ addr.toNat ∧ addr.toNat < 0x200001000

/-- Backend spill bytes immediately below the 24 bytes allocated by the IR. -/
def callerSpill (_ : Input) (addr : Ptr) : Prop :=
  inFrameSpill 0x200001000 24 40 addr

/-- All serialized input and account bytes, without a finite upper-bound restriction. -/
def accountInput (_ : Input) (addr : Ptr) : Prop :=
  ACC_MEM_LO.toNat ≤ addr.toNat

/-- Every backend spill byte lies below the caller's allocated ABI slots. -/
theorem callerSpill_bounds {x : Input} {addr : Ptr} (h : callerSpill x addr) :
    0x200000fd8 ≤ addr.toNat ∧ addr.toNat < 0x200000fe8 := by
  obtain ⟨off, k, hlo, hhi, hk, rfl⟩ := h
  rw [LowerHelperABI.signExt16_ofInt]
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat]
  change 0x200000fd8 ≤
      ((8589938688 + (off.toInt % 18446744073709551616).toNat % 2 ^ 64) % 2 ^ 64 +
        k % 2 ^ 64) % 2 ^ 64 ∧
    ((8589938688 + (off.toInt % 18446744073709551616).toNat % 2 ^ 64) % 2 ^ 64 +
        k % 2 ^ 64) % 2 ^ 64 < 0x200000fe8
  have ho : -40 ≤ off.toInt ∧ off.toInt ≤ -32 := ⟨hlo, hhi⟩
  omega

/-- Kernel-checked separation of real ABI, spill, and serialized user-memory regions. -/
theorem caller_separated (x : Input) : Separated callerScratch callerSpill accountInput x := by
  constructor
  · intro addr hl hs
    have hb := callerSpill_bounds hs
    unfold callerScratch at hl
    omega
  · intro addr hv hl
    change 0x400000000 ≤ addr.toNat at hv
    unfold callerScratch at hl
    omega
  · intro addr hv hs
    have hb := callerSpill_bounds hs
    change 0x400000000 ≤ addr.toNat at hv
    omega

/-- The example frame pointer and user input lie in their actual runtime regions. -/
def callerInput : Input where
  ptr := ACC_MEM_LO
  initMem := fun _ => 0
  initStackSp := 0x200001000
  hostState := {}
  privateRegion := callerScratch LowerObservation.witnessInput

/-- The two words of the helper's 16-byte result buffer are lowering-private. -/
theorem caller_result_words :
    LowerHelperABI.PrivateWord callerInput callerInput.initStackSp (-16) ∧
    LowerHelperABI.PrivateWord callerInput callerInput.initStackSp (-8) := by
  constructor
  · intro i hi
    change 0x200000fe8 ≤ (0x200000ff0 + UInt64.ofNat i).toNat ∧
      (0x200000ff0 + UInt64.ofNat i).toNat < 0x200001000
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, UInt64.toNat_ofNat']
    omega
  · intro i hi
    change 0x200000fe8 ≤ (0x200000ff8 + UInt64.ofNat i).toNat ∧
      (0x200000ff8 + UInt64.ofNat i).toNat < 0x200001000
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, UInt64.toNat_ofNat']
    omega

/-- The packed argument word is also private, separate from both result words. -/
theorem caller_packed_word :
    LowerHelperABI.PrivateWord callerInput callerInput.initStackSp (-24) := by
  intro i hi
  change 0x200000fe8 ≤ (0x200000fe8 + UInt64.ofNat i).toNat ∧
    (0x200000fe8 + UInt64.ofNat i).toNat < 0x200001000
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat, UInt64.toNat_ofNat']
  omega

/-- These are valid caller-frame slots and their signed offsets are pairwise separated. -/
theorem caller_slot_layout :
    LowerHelperABI.slotInFrame { name := "caller", params := #[], blocks := #[], stackAllocBytes := 24 } (-24) ∧
    LowerHelperABI.slotInFrame { name := "caller", params := #[], blocks := #[], stackAllocBytes := 24 } (-16) ∧
    LowerHelperABI.slotInFrame { name := "caller", params := #[], blocks := #[], stackAllocBytes := 24 } (-8) ∧
    LowerHelperABI.separated (-24) (-16) ∧
    LowerHelperABI.separated (-24) (-8) ∧
    LowerHelperABI.separated (-16) (-8) := by
  decide

/-- The concrete machine spill word is nonempty and excluded from the user-visible region. -/
theorem caller_spill_word (i : Nat) (hi : i < 8) :
    callerSpill callerInput (callerInput.initStackSp + signExt16 (-32) + UInt64.ofNat i) :=
  ⟨-32, i, by decide, by decide, hi, rfl⟩

/-- In particular no serialized account/input byte is hidden by either policy. -/
theorem caller_user_bytes {a b : Output}
    (h : ObsEqOutside (CombinedPrivate callerScratch callerSpill) callerInput a b)
    (addr : Ptr) (hv : ACC_MEM_LO.toNat ≤ addr.toNat) : a.finalMem addr = b.finalMem addr :=
  h.2.2 addr ((caller_separated callerInput).visible_outside hv)

/-- Symbolic non-vacuity witness: arbitrary packed argument and both result words,
followed by an arbitrary backend spill store, preserve every visible byte.
The proof uses the Step 19 pack footprint and the actual backend spill footprint. -/
theorem caller_scratch_and_spill_stores (mem : Ptr → UInt8) (host : Host)
    (code packed ok err spill : UInt64) :
    let abiMem := LowerHelperABI.packMemory mem callerInput.initStackSp
      [(-24, packed), (-16, ok), (-8, err)]
    let machineMem := storeBytes abiMem (callerInput.initStackSp + signExt16 (-32)) .b8 spill
    ObsEqOutside (CombinedPrivate callerScratch callerSpill) callerInput
      ⟨code, mem, host⟩ ⟨code, machineMem, host⟩ := by
  dsimp only
  have hwords : ∀ w ∈ ([(-24, packed), (-16, ok), (-8, err)] : List (Int16 × UInt64)),
      LowerHelperABI.PrivateWord callerInput callerInput.initStackSp w.1 := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact caller_packed_word
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact caller_result_words.1
      · have he := List.mem_singleton.mp hw
        subst w
        exact caller_result_words.2
  have hl : ObsEqOutside callerScratch callerInput
      ⟨code, mem, host⟩
      ⟨code, LowerHelperABI.packMemory mem callerInput.initStackSp
        [(-24, packed), (-16, ok), (-8, err)], host⟩ :=
    ⟨rfl, rfl, LowerHelperABI.packMemory_private (x := callerInput)
      (fun _ _ => rfl) _ hwords⟩
  apply hl.trans_union
  refine ⟨rfl, rfl, MemAgreeOutside.symm ?_⟩
  exact storeBytes_spill_preserves_outside _ callerInput.initStackSp 24 40 (-32) spill
    (by decide) (by decide)

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerScratchObs."

end LeanSVM.Compiler.LowerScratchObs
