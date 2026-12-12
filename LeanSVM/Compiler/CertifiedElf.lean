import LeanSVM.Compiler.CertifiedEmission
import LeanSVM.Verify.Hygiene

/-!
# Step 29: Certified ELF images

Bind the shipped bytes to the certified instruction stream and constant pool. The existing
assembler resolves labels and rodata addresses. The existing ELF readback checks the strict
sBPF v3 header, entrypoint, load segments, padding, and named text section. Finally, equality
with the complete builder output fixes every byte, including the rodata section header and
string table that the load-segment readback alone does not fully constrain.

This certificate concerns the compiler's ELF profile. It does not assert acceptance by an
external loader or execution semantics. No second ELF parser is introduced here.
-/

namespace LeanSVM.Compiler.CertifiedElf

open CertifiedEmission

/-- Exact image correspondence for the compiler's strict ELF profile.

`text` binds the executable segment and named `.text` section to the assembled instructions,
with the same rodata base address used by certified compilation.
The readback also fixes `e_entry = 0x100000000`, segment offsets, permissions, sizes, and the
non-empty rodata pool at virtual address eight, surrounded by the required zero padding.
`serialized` fixes the entire section layout and every byte to the real ELF builder output,
including `.rodata` section metadata. These are equations about the existing implementations,
independent of the Boolean validator below.
-/
structure CertifiedImage (elfBytes : ByteArray) (insns : Array SBPF.Insn)
    (rodata : ByteArray) : Prop where
  /-- A successfully assembled stream whose bytes pass the ELF readback. -/
  text : ∃ asm, SBPF.assemble insns (if rodata.size > 0 then 8 else 0) rodata.size = .ok asm ∧
    verifyCertifiedElfBytes elfBytes asm.bytes rodata = .ok ()
  /-- The complete image, including section headers, is exactly the builder output. -/
  serialized : ∃ asm, SBPF.emitElf insns rodata = .ok (elfBytes, asm)

/-- Pure, fail-closed image validation. Full byte equality supplements the existing load-segment
readback with exact section metadata, without duplicating any ELF parsing or offset arithmetic.
The explicit assembly check also rejects instruction streams that cannot be encoded.
-/
def checkElfImage (elfBytes : ByteArray) (insns : Array SBPF.Insn) (rodata : ByteArray) : Bool :=
  match SBPF.assemble insns (if rodata.size > 0 then 8 else 0) rodata.size with
  | .error _ => false
  | .ok asm =>
    match verifyCertifiedElfBytes elfBytes asm.bytes rodata with
    | .error _ => false
    | .ok () =>
      match SBPF.emitElf insns rodata with
      | .error _ => false
      | .ok (expected, _) => expected.data == elfBytes.data

/-- Validate the artifacts actually shipped by certified compilation. Validity flags and cached
pre-peephole fields are not substitutes for reading and comparing the ELF bytes.
-/
def checkCertifiedImage (r : CertifiedCompileResult) : Bool :=
  checkElfImage r.elfBytes r.insns r.optProg.rodata

/-- Every accepted byte array has exact assembly, readback, and serialization witnesses. -/
theorem checkElfImage_sound (elf : ByteArray) (insns : Array SBPF.Insn) (rodata : ByteArray)
    (h : checkElfImage elf insns rodata = true) : CertifiedImage elf insns rodata := by
  unfold checkElfImage at h
  cases ha : SBPF.assemble insns (if rodata.size > 0 then 8 else 0) rodata.size with
  | error err =>
    simp [ha] at h
  | ok asm =>
    simp only [ha] at h
    cases hv : verifyCertifiedElfBytes elf asm.bytes rodata with
    | error err =>
      simp [hv] at h
    | ok u =>
      cases u
      simp only [hv] at h
      cases he : SBPF.emitElf insns rodata with
      | error err =>
        simp [he] at h
      | ok pair =>
        rcases pair with ⟨expected, builtText⟩
        simp only [he] at h
        have heq : expected = elf := ByteArray.ext (beq_iff_eq.mp h)
        subst expected
        exact ⟨⟨asm, ha, hv⟩, ⟨builtText, he⟩⟩

/-- Acceptance certifies the final bytes and instructions, with the optimized constant pool. -/
theorem checkCertifiedImage_sound (r : CertifiedCompileResult)
    (h : checkCertifiedImage r = true) : CertifiedImage r.elfBytes r.insns r.optProg.rodata := by
  exact checkElfImage_sound _ _ _ h

/-! ## Concrete kernel-checked non-vacuity and mutation witnesses

The fixture uses the real assembler and ELF builder, two executable instructions, and a
non-empty constant pool. With two program headers, the padded rodata segment starts at 176,
its actual payload starts at 184, and text starts at 192. The header's entrypoint starts at 24.
Each mutation replaces just one byte in this same emitted image.
-/

/-- Return seven from a concrete two-instruction program. -/
def witnessInsns : Array SBPF.Insn := #[.alu64Imm .mov .r0 7, .exit]

/-- Three concrete constants exercise prefix and suffix padding in the ELF rodata segment. -/
def witnessRodata : ByteArray := ⟨#[11, 22, 33]⟩

/-- Extract the actual builder result. The theorem below rules out the error fallback. -/
def witnessElf : ByteArray :=
  match SBPF.emitElf witnessInsns witnessRodata with
  | .ok (elf, _) => elf
  | .error _ => ByteArray.empty

/-- The fixture really is emitted by the ELF builder, with the expected instruction bytes. -/
theorem witness_emitted :
    SBPF.emitElf witnessInsns witnessRodata =
      .ok (witnessElf, {
        bytes := ⟨#[0xb7, 0, 0, 0, 7, 0, 0, 0, 0x95, 0, 0, 0, 0, 0, 0, 0]⟩
        insnCount := 2 }) := by
  rfl

/-- Acceptance is inhabited by a real emitted ELF with non-empty rodata. -/
theorem witness_passes : checkElfImage witnessElf witnessInsns witnessRodata = true := by
  decide +kernel

/-- A concrete exact image certificate, obtained through validator soundness. -/
theorem witness_certified : CertifiedImage witnessElf witnessInsns witnessRodata := by
  exact checkElfImage_sound _ _ _ witness_passes

/-- Change the immediate's low byte from seven to eight inside `.text`. -/
def witnessTextMutation : ByteArray := witnessElf.set! 196 8

/-- Change the first actual constant from eleven to twelve inside the rodata load segment. -/
def witnessRodataMutation : ByteArray := witnessElf.set! 184 12

/-- Change the low byte of `e_entry` from zero to eight. -/
def witnessEntryMutation : ByteArray := witnessElf.set! 24 8

/-- Check the fixture offsets against its actual bytes, rather than assuming them in the tests. -/
theorem witness_offsets :
    witnessElf[192]? = some 0xb7 ∧ witnessElf[196]? = some 7 ∧
    witnessElf[184]? = some 11 ∧ witnessElf[24]? = some 0 ∧
    witnessRodata.size = 3 := by
  decide +kernel

/-- Each replacement changes a byte in bounds and preserves the complete image length. -/
theorem witness_mutations_change_bytes :
    witnessTextMutation[196]? = some 8 ∧
    witnessRodataMutation[184]? = some 12 ∧
    witnessEntryMutation[24]? = some 8 ∧
    witnessTextMutation.size = witnessElf.size ∧
    witnessRodataMutation.size = witnessElf.size ∧
    witnessEntryMutation.size = witnessElf.size := by
  decide +kernel

/-- A one-byte text corruption is rejected against the original instruction array. -/
theorem witness_text_rejected :
    checkElfImage witnessTextMutation witnessInsns witnessRodata = false := by
  decide +kernel

/-- A one-byte rodata corruption is rejected against the original constant pool. -/
theorem witness_rodata_rejected :
    checkElfImage witnessRodataMutation witnessInsns witnessRodata = false := by
  decide +kernel

/-- A one-byte entrypoint corruption is rejected even though code and constants are intact. -/
theorem witness_entry_rejected :
    checkElfImage witnessEntryMutation witnessInsns witnessRodata = false := by
  decide +kernel

end LeanSVM.Compiler.CertifiedElf

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.CertifiedElf."
