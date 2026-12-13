import LeanSVM.Compiler.CertificateEncoding
import LeanSVM.Compiler.OptimizeEndToEnd
import LeanSVM.Compiler.LowerCertificate

/-!
Version 1 canonical binary compiler artifacts. Record fields follow declaration order,
arrays and lists retain their order, and constructors have explicit byte tags.
Natural numbers and lengths use unsigned base-128 continuation bytes, without truncation.
Fixed-width machine values use little-endian bytes, including signed two's-complement bits.
Strings are length-prefixed UTF-8. Every top-level encoding starts with a domain and version.
-/

namespace LeanSVM.Compiler.CertificateCanonical

open LeanSVM
open ProgramRefinement OptimizeProofs

private abbrev Bytes := List UInt8

private def nat (n : Nat) : Bytes :=
  if n < 128 then [UInt8.ofNat n]
  else UInt8.ofNat (n % 128 + 128) :: nat (n / 128)
termination_by n

private def fixed : Nat → Nat → Bytes
  | 0, _ => []
  | w + 1, n => UInt8.ofNat n :: fixed w (n / 256)

private def u64 (v : UInt64) : Bytes := fixed 8 v.toNat
private def u32 (v : UInt32) : Bytes := fixed 4 v.toNat
private def i32 (v : Int32) : Bytes := u32 v.toUInt32
private def i16 (v : Int16) : Bytes := fixed 2 v.toUInt16.toNat
private def boolean (b : Bool) : Bytes := [if b then 1 else 0]

private def list (enc : α → Bytes) (xs : List α) : Bytes :=
  nat xs.length ++ xs.flatMap enc

private def array (enc : α → Bytes) (xs : Array α) : Bytes := list enc xs.toList
private def blob (b : ByteArray) : Bytes := list (fun x => [x]) b.data.toList
private def string (s : String) : Bytes := blob s.toUTF8

private def option (enc : α → Bytes) : Option α → Bytes
  | none => [0]
  | some x => 1 :: enc x

private def pair (a : α → Bytes) (b : β → Bytes) (p : α × β) : Bytes := a p.1 ++ b p.2
private def tagged (tag : UInt8) (fields : List Bytes) : Bytes := tag :: fields.flatten
private def artifact (domain : UInt8) (payload : Bytes) : ByteArray :=
  ⟨([76, 83, 86, 77, domain, 1] ++ payload).toArray⟩

private def bin : BinOp → Bytes
  | .add64 => [0] | .sub64 => [1] | .mul64 => [2] | .div64 => [3] | .mod64 => [4]
  | .or64 => [5] | .and64 => [6] | .xor64 => [7] | .lsh64 => [8] | .rsh64 => [9]
  | .arsh64 => [10] | .add32 => [11] | .sub32 => [12] | .mul32 => [13] | .div32 => [14]
  | .mod32 => [15] | .or32 => [16] | .and32 => [17] | .xor32 => [18] | .lsh32 => [19]
  | .rsh32 => [20]

private def cmp : CmpOp → Bytes
  | .eq => [0] | .ne => [1] | .ult => [2] | .ule => [3] | .ugt => [4]
  | .uge => [5] | .slt => [6] | .sle => [7] | .sgt => [8] | .sge => [9]

private def mem : SBPF.MemSize → Bytes
  | .b1 => [0] | .b2 => [1] | .b4 => [2] | .b8 => [3]

private def stmt : Stmt → Bytes
  | .constImm d v => tagged 0 [nat d, u64 v]
  | .constRodata d o => tagged 1 [nat d, u32 o]
  | .mov d s => tagged 2 [nat d, nat s]
  | .binOp op d l r => tagged 3 [bin op, nat d, nat l, nat r]
  | .binImm op d l v => tagged 4 [bin op, nat d, nat l, i32 v]
  | .neg64 d s => tagged 5 [nat d, nat s]
  | .cmp op d l r => tagged 6 [cmp op, nat d, nat l, nat r]
  | .load sz d b o => tagged 7 [mem sz, nat d, nat b, i16 o]
  | .store sz b o v => tagged 8 [mem sz, nat b, i16 o, nat v]
  | .storeImm sz b o v => tagged 9 [mem sz, nat b, i16 o, i32 v]
  | .loadStack sz d o => tagged 10 [mem sz, nat d, i16 o]
  | .storeStack sz o v => tagged 11 [mem sz, i16 o, nat v]
  | .storeStackImm sz o v => tagged 12 [mem sz, i16 o, i32 v]
  | .stackAddr d o => tagged 13 [nat d, i16 o]
  | .syscall d s a => tagged 14 [option nat d, string s, array nat a]
  | .call d s a => tagged 15 [option nat d, string s, array nat a]
  | .rodataLoad sz d i o n => tagged 16 [mem sz, nat d, nat i, u32 o, nat n]

private def term : Term → Bytes
  | .jmp t a => tagged 0 [nat t, array nat a]
  | .br c t ta e ea => tagged 1 [nat c, nat t, array nat ta, nat e, array nat ea]
  | .brCmp op l r t ta e ea => tagged 2 [cmp op, nat l, nat r, nat t, array nat ta, nat e, array nat ea]
  | .brCmpImm op l v t ta e ea =>
    tagged 3 [cmp op, nat l, i32 v, nat t, array nat ta, nat e, array nat ea]
  | .ret v => tagged 4 [nat v]
  | .unreach => [5]

private def block (b : Block) : Bytes :=
  nat b.id ++ array nat b.params ++ array stmt b.stmts ++ term b.term

private def func (f : Func) : Bytes :=
  string f.name ++ string f.labelPrefix ++ boolean f.isEntry ++ array nat f.params ++
    array block f.blocks ++ nat f.stackAllocBytes ++ nat f.nextVReg

private def table (t : RodataTable) : Bytes := u32 t.roOff ++ nat t.byteLen ++ nat t.align

/-- Serialize every IR field, including helper order and read-only table certificates. -/
def encodeProgram (p : Program) : ByteArray :=
  artifact 0 (func p.entry ++ array func p.helpers ++ blob p.rodata ++ array table p.rodataTables)

private def alu : SBPF.AluOp → Bytes
  | .add => [0] | .sub => [1] | .mul => [2] | .div => [3] | .or => [4] | .and => [5]
  | .lsh => [6] | .rsh => [7] | .mod => [8] | .xor => [9] | .mov => [10] | .arsh => [11]

private def cond : SBPF.JmpCond → Bytes
  | .eq => [0] | .gt => [1] | .ge => [2] | .set => [3] | .ne => [4] | .sgt => [5]
  | .sge => [6] | .lt => [7] | .le => [8] | .slt => [9] | .sle => [10]

/- Each constructor has a distinct tag and self-delimiting fields. Registers retain
   all eight index bits, and labels and symbols retain their full spelling. -/
private def insn : SBPF.Insn → Bytes
  | .label s => tagged 0 [string s]
  | .alu64Reg op d s => tagged 1 [alu op, [d.idx, s.idx]]
  | .alu64Imm op d v => tagged 2 [alu op, [d.idx], i32 v]
  | .alu32Reg op d s => tagged 3 [alu op, [d.idx, s.idx]]
  | .alu32Imm op d v => tagged 4 [alu op, [d.idx], i32 v]
  | .neg64 d => tagged 5 [[d.idx]]
  | .lddw d v => tagged 6 [[d.idx], u64 v]
  | .lddwRodata d o => tagged 7 [[d.idx], u32 o]
  | .ldx sz d s o => tagged 8 [mem sz, [d.idx, s.idx], i16 o]
  | .stx sz d s o => tagged 9 [mem sz, [d.idx, s.idx], i16 o]
  | .stImm sz d o v => tagged 10 [mem sz, [d.idx], i16 o, i32 v]
  | .ja s => tagged 11 [string s]
  | .jccReg c d s t => tagged 12 [cond c, [d.idx, s.idx], string t]
  | .jccImm c d v t => tagged 13 [cond c, [d.idx], i32 v, string t]
  | .callLocal s => tagged 14 [string s]
  | .callSyscall s => tagged 15 [string s]
  | .exit => [16]

/-- Serialize every instruction structurally, including full unmasked register indices. -/
def encodeInsns (insns : Array SBPF.Insn) : ByteArray := artifact 1 (array insn insns)

private def fact : SymFact → Bytes
  | .isConst r v => tagged 0 [nat r, u64 v]
  | .isAlias r s => tagged 1 [nat r, nat s]
  | .isAddOff r b o => tagged 2 [nat r, nat b, i32 o]
  | .isStackOff r o => tagged 3 [nat r, i16 o]
  | .isCmp r op l s => tagged 4 [nat r, cmp op, nat l, nat s]
  | .inRange r rng => tagged 5 [nat r, nat rng.lo, nat rng.hi]

private def pass : OptPassKind → Bytes
  | .forwardOpt => [0] | .jumpThread => [1] | .dce => [2]
  | .cfgCleanup => [3] | .switchDispatch => [4]

private def step (s : OptStep) : Bytes := pass s.kind ++ func s.before ++ func s.after

private def stepCert : OptStepCert → Bytes
  | .forwardOpt fm reach => tagged 0 [list (pair nat (list fact)) fm, list nat reach]
  | .jumpThread cm dp => tagged 1 [list (pair nat (list (pair nat u64))) cm, list nat dp]
  | .dce live => tagged 2 [list nat live]
  | .cfgCleanup dead => tagged 3 [list nat dead]
  | .switchDispatch => [4]

private def trace (t : List (OptStep × OptStepCert)) : Bytes := list (pair step stepCert) t

/-- Serialize every optimization step, side certificate, and pre-pruning helper. -/
def encodeOptProgramCert (c : OptProgramCert) : ByteArray :=
  artifact 2 (trace c.entryTrace ++ array func c.optHelpers ++ list trace c.helperTraces)

private def loc : Loc → Bytes
  | .reg r => tagged 0 [[r.idx]]
  | .stack o => tagged 1 [i16 o]
  | .imm v => tagged 2 [u64 v]

private def live (c : List (BlockId × List VReg)) : Bytes := list (pair nat (list nat)) c

/-- Pure insertion sort by virtual register, independent of hash-map bucket order.
    Hash-map keys are unique, so the resulting keys are strictly ascending. -/
private def insertAlloc (entry : VReg × Loc) : List (VReg × Loc) → List (VReg × Loc)
  | [] => [entry]
  | head :: tail =>
    if entry.1 < head.1 then entry :: head :: tail
    else head :: insertAlloc entry tail

private def sortAlloc : List (VReg × Loc) → List (VReg × Loc)
  | [] => []
  | head :: tail => insertAlloc head (sortAlloc tail)

private def funcCert (fc : FuncCert) : Bytes :=
  func fc.func ++ list (pair nat loc) (sortAlloc fc.alloc.locs.toList) ++
    array block fc.alloc.orderedBlocks ++ nat fc.alloc.totalStackBytes ++ nat fc.alloc.spillCount ++
    boolean fc.alloc.usesScratch ++ live fc.inCert ++ live fc.outCert

/-- Serialize every allocation map entry in ascending VReg order and every other certificate field. -/
def encodeFuncCert (fc : FuncCert) : ByteArray := artifact 3 (funcCert fc)

/-- Entry certificate first, followed by helper certificates in their supplied order. -/
def encodeAllocCerts (entryCert : FuncCert) (helperCerts : List FuncCert) : ByteArray :=
  artifact 4 (funcCert entryCert ++ list funcCert helperCerts)

open LowerSource LowerSemantics LowerCertificate

private def name : Lean.Name → Bytes
  | .anonymous => [0]
  | .str p s => tagged 1 [name p, string s]
  | .num p n => tagged 2 [name p, nat n]

private def lit : MonoLit → Bytes
  | .nat n => tagged 0 [nat n]
  | .uint8 v => tagged 1 [[v]]
  | .uint16 v => tagged 2 [fixed 2 v.toNat]
  | .uint32 v => tagged 3 [u32 v]
  | .uint64 v => tagged 4 [u64 v]
  | .bool b => tagged 5 [boolean b]
  | .unit => [6]

private def atom : MonoAtom → Bytes
  | .var v => tagged 0 [nat v]
  | .lit v => tagged 1 [lit v]
  | .erased => [2]

private def rhs : MonoRhs → Bytes
  | .atom a => tagged 0 [atom a]
  | .ctor t args => tagged 1 [nat t, list atom args]
  | .proj i v => tagged 2 [nat i, nat v]
  | .app f args => tagged 3 [name f, list atom args]
  | .externCall s args => tagged 4 [string s, list atom args]

mutual
private def code : MonoCode → Bytes
  | .letBind v r b => tagged 0 [nat v, rhs r, code b]
  | .jp j ps jb b => tagged 1 [nat j, list nat ps, code jb, code b]
  | .jmp j args => tagged 2 [nat j, list atom args]
  | .cases v alts d => tagged 3 [nat v, alternatives alts, defaultCode d]
  | .ret v => tagged 4 [nat v]
  | .unreach => [5]
private def alternatives : List (Nat × List MonoVar × MonoCode) → Bytes
  | [] => [0]
  | (t, ps, b) :: rest => tagged 1 [nat t, list nat ps, code b, alternatives rest]
private def defaultCode : Option MonoCode → Bytes
  | none => [0]
  | some b => tagged 1 [code b]
end

private def decl (d : MonoDecl) : Bytes := name d.name ++ list nat d.params ++ code d.body

/-- Versioned structural source and immutable rodata, retaining declaration and table order. -/
def encodeMonoSource (p : MonoProgram) (ro : MonoRodata) : ByteArray :=
  artifact 5 (name p.entry ++ list decl p.decls ++ list (pair u64 blob) ro)

mutual
private def varRep : VarRep → Bytes
  | .reg r => tagged 0 [nat r]
  | .boolReg r => tagged 6 [nat r]
  | .constScalar v => tagged 1 [u64 v]
  | .constNat n => tagged 2 [nat n]
  | .erased => [3]
  | .ctorTag t fs => tagged 4 [nat t, varReps fs]
  | .joinedStep t p => tagged 5 [nat t, nat p]
  | .joinedPair t x y => tagged 7 [nat t, nat x, nat y]
private def varReps : List VarRep → Bytes
  | [] => [0]
  | f :: fs => tagged 1 [varRep f, varReps fs]
end

private def decodeNat : Bytes → Nat
  | [] => 0
  | b :: bs => if b.toNat < 128 then b.toNat else b.toNat - 128 + 128 * decodeNat bs

private theorem decodeNat_nat (n : Nat) : decodeNat (nat n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [nat]
    split
    next hn =>
      have hsmall : n < 256 := by omega
      simp [decodeNat, Nat.mod_eq_of_lt hsmall, hn]
    next hn =>
      have hmod : n % 128 < 128 := Nat.mod_lt _ (by decide)
      have hsmall : n % 128 + 128 < 256 := by omega
      have hlarge : ¬n % 128 + 128 < 128 := by omega
      have hdiv : n / 128 < n := Nat.div_lt_self (by omega) (by decide)
      simp only [decodeNat, UInt8.toNat_ofNat_of_lt' hsmall, ite_eq_right hlarge]
      rw [ih (n / 128) hdiv]
      omega

/-- The Bool encoding retains the complete virtual register number. -/
theorem boolReg_encoding_injective (r s : VReg) :
    varRep (.boolReg r) = varRep (.boolReg s) ↔ r = s := by
  constructor
  · intro h
    have he : nat r = nat s := by simpa [varRep, tagged] using h
    have hd := congrArg decodeNat he
    simpa only [decodeNat_nat] using hd
  · intro h
    rw [h]

/-- Bool and scalar representations have distinct canonical constructor tags. -/
theorem boolReg_encoding_ne_reg (r s : VReg) : varRep (.boolReg r) ≠ varRep (.reg s) := by
  intro h
  have hh := congrArg List.head? h
  simp [varRep, tagged] at hh

private def rule : LowerRule → Bytes
  | .val => [0] | .layout => [1] | .scalar => [2] | .arith => [3]
  | .mem => [4] | .syscall => [5] | .rodata => [6] | .control => [7] | .ret => [8]
  | .zeroFold => [9] | .inline => [10] | .helperCall => [11] | .helperRet => [12]
  | .argPack => [13] | .fallibleRet => [14] | .arithDiamond => [15]

private def kont : KontMode → Bytes
  | .direct site => tagged 0 [option (pair nat nat) site]
  | .loop site dsts => tagged 1 [option (pair nat nat) site, list nat dsts]

private def node (n : LowerNode) : Bytes :=
  nat n.id ++ code n.srcCode ++ option string n.irLoc.helperLabel? ++
    nat n.irLoc.blockId ++ nat n.irLoc.stmtIdx ++ list (pair nat varRep) n.varMap ++
    list (pair nat nat) n.jpMap ++ option nat n.callDepth? ++ rule n.rule ++
    list nat n.succs ++ kont n.kont

private def helper (h : HelperBinding) : Bytes := name h.declName ++ string h.helperLabel ++ nat h.entryNode

/-- Versioned structural lowering graph, including source code, representations and continuations. -/
def encodeLowerCert (c : LowerCert) : ByteArray :=
  artifact 6 (array node c.nodes ++ nat c.entry ++ array helper c.helpers)

/-- SHA-256 of canonical instruction bytes. -/
def hashInsns (insns : Array SBPF.Insn) : ByteArray := CertificateSHA256.sha256 (encodeInsns insns)

/-- SHA-256 of canonical IR bytes. -/
def hashProgram (p : Program) : ByteArray := CertificateSHA256.sha256 (encodeProgram p)

/-- SHA-256 of the canonical optimization certificate. -/
def hashOptProgramCert (c : OptProgramCert) : ByteArray := CertificateSHA256.sha256 (encodeOptProgramCert c)

/-- SHA-256 of canonical allocation certificates, in entry/helper order. -/
def hashAllocCerts (entryCert : FuncCert) (helperCerts : List FuncCert) : ByteArray :=
  CertificateSHA256.sha256 (encodeAllocCerts entryCert helperCerts)

theorem hashInsns_size (insns : Array SBPF.Insn) : (hashInsns insns).size = 32 :=
  CertificateSHA256.sha256_size _

theorem hashProgram_size (p : Program) : (hashProgram p).size = 32 :=
  CertificateSHA256.sha256_size _

theorem hashOptProgramCert_size (c : OptProgramCert) : (hashOptProgramCert c).size = 32 :=
  CertificateSHA256.sha256_size _

theorem hashAllocCerts_size (entryCert : FuncCert) (helperCerts : List FuncCert) :
    (hashAllocCerts entryCert helperCerts).size = 32 := CertificateSHA256.sha256_size _

/-- Small terminating IR function used by the kernel witnesses. -/
def exampleFunc : Func :=
  { name := "entry", params := #[], nextVReg := 1,
    blocks := #[{ id := 0, stmts := #[.constImm 0 7], term := .ret 0 }] }

/-- Concrete programs differing in exactly one read-only byte. -/
def exampleProgram (b : UInt8) : Program :=
  { entry := exampleFunc, rodata := ⟨#[b]⟩ }

/-- Changing one IR payload byte changes the actual serialized bytes. -/
theorem encodeProgram_sensitive : encodeProgram (exampleProgram 0) ≠ encodeProgram (exampleProgram 1) := by
  decide +kernel

/-- Changing one instruction immediate changes the actual serialized bytes. -/
theorem encodeInsns_sensitive :
    encodeInsns #[.alu64Imm .mov SBPF.Reg.r0 7] ≠ encodeInsns #[.alu64Imm .mov SBPF.Reg.r0 8] := by
  decide +kernel

/-- Full register indices remain distinct even when assembly would mask them to four bits. -/
theorem encodeInsns_unmasked_reg_sensitive :
    encodeInsns #[.neg64 ⟨0⟩] ≠ encodeInsns #[.neg64 ⟨16⟩] := by
  decide +kernel

/-- Allocation witnesses differ only in the assigned physical register. -/
def exampleFuncCert (r : SBPF.Reg) : FuncCert :=
  { func := exampleFunc
    alloc := {
      locs := ({} : Std.HashMap VReg Loc).insert 0 (.reg r)
      orderedBlocks := exampleFunc.blocks
      totalStackBytes := 0
      spillCount := 0
      usesScratch := false }
    inCert := [(0, [])]
    outCert := [(0, [])] }

/-- Register assignments participate in the allocation certificate encoding. -/
theorem encodeFuncCert_sensitive :
    encodeFuncCert (exampleFuncCert SBPF.Reg.r0) ≠ encodeFuncCert (exampleFuncCert SBPF.Reg.r1) := by
  decide +kernel

private theorem perm_two {xs : List α} {a b : α} (h : xs.Perm [a, b]) :
    xs = [a, b] ∨ xs = [b, a] := by
  cases xs with
  | nil =>
    have hn := h.length_eq
    contradiction
  | cons x xs =>
    have hx : x = a ∨ x = b := by
      simpa using h.subset (List.mem_cons_self ..)
    rcases hx with hx | hx
    · subst x
      left
      exact congrArg (a :: ·) ((List.perm_cons a).mp h).eq_singleton
    · subst x
      right
      have h' := h.trans (List.Perm.swap b a [])
      exact congrArg (b :: ·) ((List.perm_cons b).mp h').eq_singleton

/-- Extra allocation keys participate even when the function never mentions them. -/
theorem encodeFuncCert_extra_key_sensitive :
    let fc := exampleFuncCert SBPF.Reg.r0
    encodeFuncCert fc ≠
      encodeFuncCert { fc with alloc.locs := fc.alloc.locs.insert 1 (.reg SBPF.Reg.r1) } := by
  -- Resolve bucket order symbolically before the final platform-independent kernel reduction.
  have hbase : (exampleFuncCert SBPF.Reg.r0).alloc.locs.toList = [(0, .reg SBPF.Reg.r0)] := by
    apply List.Perm.eq_singleton
    simpa [exampleFuncCert] using (Std.HashMap.toList_insert_perm
      (m := ({} : Std.HashMap VReg Loc)) (k := 0) (v := Loc.reg SBPF.Reg.r0))
  have hp := Std.HashMap.toList_insert_perm
    (m := (exampleFuncCert SBPF.Reg.r0).alloc.locs) (k := 1) (v := Loc.reg SBPF.Reg.r1)
  rw [hbase] at hp
  dsimp only [List.filter, BEq.beq, Nat.beq, Bool.not] at hp
  rcases perm_two hp with h | h
  all_goals
    dsimp only
    unfold encodeFuncCert funcCert
    simp only [hbase, h]
    decide +kernel

end LeanSVM.Compiler.CertificateCanonical

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.CertificateCanonical.")

#print axioms LeanSVM.Compiler.CertificateCanonical.boolReg_encoding_injective
#print axioms LeanSVM.Compiler.CertificateCanonical.boolReg_encoding_ne_reg
