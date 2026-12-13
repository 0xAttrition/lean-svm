import LeanSVM.Compiler.LowerWidenZeroStep
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler.LowerScalar

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.LowerCertificate LeanSVM.Compiler.LowerValue

deriving instance DecidableEq for Stmt

/-- Width masks: `m1` is `Bool`, the others are `UInt8/16/32`. -/
inductive Mk where
  | m1 | m8 | m16 | m32
  deriving DecidableEq

def Mk.val : Mk → UInt64
  | .m1 => 1 | .m8 => 0xFF | .m16 => 0xFFFF | .m32 => 0xFFFFFFFF

def Mk.shv : Mk → UInt64
  | .m1 => 0 | .m8 => 7 | .m16 => 15 | .m32 => 31

def Mk.sh : Mk → Int32
  | .m1 => 0 | .m8 => 7 | .m16 => 15 | .m32 => 31

/-- Masking statement. `0xFFFFFFFF` is `-1` as an `Int32` immediate under `and64`, so use `and32 -1`. -/
def Mk.stmt : Mk → VReg → VReg → Stmt
  | .m1, d, s => .binImm .and64 d s 1
  | .m8, d, s => .binImm .and64 d s 0xFF
  | .m16, d, s => .binImm .and64 d s 0xFFFF
  | .m32, d, s => .binImm .and32 d s (-1)

/-- Accepted IR slice shapes. -/
inductive Shape where
  | bin64 (op : BinOp)
  | binM (m : Mk) (op : BinOp)
  | shl64 | shr64
  | shlM (m : Mk) | shrM (m : Mk)
  | cmp64 (op : CmpOp)
  | cmpM (m : Mk) (op : CmpOp)
  | conv (m : Mk)
  | bnot
  | binReg (m : Mk) (op : BinOp)
  | shlReg (m : Mk) | shrReg (m : Mk)
  | convReg (m : Mk)

def Shape.stmts : Shape → (a b w1 w2 w3 w4 rd : VReg) → List Stmt
  | .bin64 op, a, b, _, _, _, _, rd => [.binOp op rd a b]
  | .binM m op, a, b, w1, _, _, _, rd => [.binOp op w1 a b, m.stmt rd w1]
  | .shl64, a, b, w1, _, _, _, rd => [.binImm .and64 w1 b 63, .binOp .lsh64 rd a w1]
  | .shr64, a, b, w1, _, _, _, rd => [.binImm .and64 w1 b 63, .binOp .rsh64 rd a w1]
  | .shlM m, a, b, w1, w2, _, _, rd => [.binImm .and64 w1 b m.sh, .binOp .lsh64 w2 a w1, m.stmt rd w2]
  | .shrM m, a, b, w1, w2, _, _, rd => [.binImm .and64 w1 b m.sh, m.stmt w2 a, .binOp .rsh64 rd w2 w1]
  | .cmp64 op, a, b, _, _, _, _, rd => [.cmp op rd a b]
  | .cmpM m op, a, b, w1, w2, _, _, rd => [m.stmt w1 a, m.stmt w2 b, .cmp op rd w1 w2]
  | .conv m, a, _, _, _, _, _, rd => [m.stmt rd a]
  | .bnot, a, _, w1, _, _, _, rd => [Mk.m1.stmt w1 a, .binImm .xor64 rd w1 1]
  | .binReg m op, a, b, w1, w2, _, _, rd =>
    [.binOp op w1 a b, .constImm w2 m.val, .binOp .and64 rd w1 w2]
  | .shlReg m, a, b, w1, w2, w3, w4, rd =>
    [.constImm w1 m.shv, .binOp .and64 w2 b w1, .binOp .lsh64 w3 a w2,
     .constImm w4 m.val, .binOp .and64 rd w3 w4]
  | .shrReg m, a, b, w1, w2, w3, w4, rd =>
    [.constImm w1 m.shv, .binOp .and64 w2 b w1, .constImm w3 m.val,
     .binOp .and64 w4 a w3, .binOp .rsh64 rd w4 w2]
  | .convReg m, a, _, w1, _, _, _, rd => [.constImm w1 m.val, .binOp .and64 rd a w1]

def Shape.out : Shape → UInt64 → UInt64 → UInt64
  | .bin64 op, a, b => evalBinOp op a b
  | .binM m op, a, b | .binReg m op, a, b => evalBinOp op a b &&& m.val
  | .shl64, a, b => evalBinOp .lsh64 a (b &&& 63)
  | .shr64, a, b => evalBinOp .rsh64 a (b &&& 63)
  | .shlM m, a, b | .shlReg m, a, b => evalBinOp .lsh64 a (b &&& m.shv) &&& m.val
  | .shrM m, a, b | .shrReg m, a, b => evalBinOp .rsh64 (a &&& m.val) (b &&& m.shv)
  | .cmp64 op, a, b => if op.evalU64 a b then 1 else 0
  | .cmpM m op, a, b => if op.evalU64 (a &&& m.val) (b &&& m.val) then 1 else 0
  | .conv m, a, _ | .convReg m, a, _ => a &&& m.val
  | .bnot, a, _ => evalBinOp .xor64 (a &&& 1) 1

def Shape.unary : Shape → Bool
  | .conv _ | .convReg _ | .bnot => true
  | _ => false

def isSafe (op : BinOp) : Bool := !(op == .div64 || op == .mod64 || op == .div32 || op == .mod32)

def Shape.safe : Shape → Bool
  | .bin64 op | .binM _ op | .binReg _ op => isSafe op
  | .shlM m | .shrM m | .shlReg m | .shrReg m => m != .m1
  | _ => true

def narrowRows (t : String) (m : Mk) : List (Lean.Name × Shape) :=
  [(wn t "add", .binM m .add64), (wn t "sub", .binM m .sub64), (wn t "mul", .binM m .mul64),
   (wn t "land", .binM m .and64), (wn t "lor", .binM m .or64), (wn t "xor", .binM m .xor64),
   (wn t "shiftLeft", .shlM m), (wn t "shiftRight", .shrM m),
   (wn t "lt", .cmpM m .ult), (wn t "decLt", .cmpM m .ult),
   (wn t "le", .cmpM m .ule), (wn t "decLe", .cmpM m .ule),
   (wn t "eq", .cmpM m .eq), (wn t "beq", .cmpM m .eq), (wn t "decEq", .cmpM m .eq)]

def legacyBinSpecs : List (Lean.Name × Shape) :=
  [(wn "UInt64" "add", .bin64 .add64), (wn "UInt64" "sub", .bin64 .sub64),
   (wn "UInt64" "mul", .bin64 .mul64), (wn "UInt64" "land", .bin64 .and64),
   (wn "UInt64" "lor", .bin64 .or64), (wn "UInt64" "xor", .bin64 .xor64),
   (wn "UInt64" "shiftLeft", .shl64), (wn "UInt64" "shiftRight", .shr64),
   (wn "UInt64" "lt", .cmp64 .ult), (wn "UInt64" "decLt", .cmp64 .ult),
   (wn "UInt64" "le", .cmp64 .ule), (wn "UInt64" "decLe", .cmp64 .ule),
   (wn "UInt64" "eq", .cmp64 .eq), (wn "UInt64" "beq", .cmp64 .eq),
   (wn "UInt64" "decEq", .cmp64 .eq),
   (wn "Bool" "and", .binM .m1 .and64), (wn "Bool" "or", .binM .m1 .or64),
   (wn "Bool" "xor", .binM .m1 .xor64),
   (wn "Bool" "beq", .cmpM .m1 .eq), (wn "Bool" "decEq", .cmpM .m1 .eq)] ++
  narrowRows "UInt8" .m8 ++ narrowRows "UInt16" .m16 ++ narrowRows "UInt32" .m32

def legacyUnSpecs : List (Lean.Name × Shape) :=
  [(wn "Bool" "not", .bnot),
   (wn "UInt16" "toUInt8", .conv .m8), (wn "UInt32" "toUInt8", .conv .m8),
   (wn "UInt64" "toUInt8", .conv .m8), (wn "UInt8" "toUInt16", .conv .m8),
   (wn "UInt32" "toUInt16", .conv .m16), (wn "UInt64" "toUInt16", .conv .m16),
   (wn "UInt8" "toUInt32", .conv .m8), (wn "UInt16" "toUInt32", .conv .m16),
   (wn "UInt64" "toUInt32", .conv .m32), (wn "UInt8" "toUInt64", .conv .m8),
   (wn "UInt16" "toUInt64", .conv .m16), (wn "UInt32" "toUInt64", .conv .m32)]

/-- Exact register-producing templates from `Lower.tryLowerPrimitive`, without range assumptions. -/
def productionNarrowRows (t : String) (m : Mk) : List (Lean.Name × Shape) :=
  [(wn t "add", .binReg m .add64), (wn t "sub", .binReg m .sub64),
   (wn t "mul", .binReg m .mul64),
   (wn t "shiftLeft", .shlReg m), (wn t "shiftRight", .shrReg m)]

def productionBinSpecs : List (Lean.Name × Shape) :=
  [(wn "UInt64" "shiftLeft", .bin64 .lsh64), (wn "UInt64" "shiftRight", .bin64 .rsh64),
   (wn "UInt32" "add", .bin64 .add32), (wn "UInt32" "sub", .bin64 .sub32),
   (wn "UInt32" "mul", .bin64 .mul32), (wn "UInt32" "land", .bin64 .and32),
   (wn "UInt32" "lor", .bin64 .or32), (wn "UInt32" "xor", .bin64 .xor32),
   (wn "UInt32" "shiftLeft", .bin64 .lsh32), (wn "UInt32" "shiftRight", .bin64 .rsh32)] ++
  productionNarrowRows "UInt8" .m8 ++ productionNarrowRows "UInt16" .m16

def productionUnSpecs : List (Lean.Name × Shape) :=
  [(wn "UInt64" "toUInt32", .convReg .m32),
   (wn "UInt64" "toUInt16", .convReg .m16), (wn "UInt32" "toUInt16", .convReg .m16),
   (wn "UInt64" "toUInt8", .convReg .m8), (wn "UInt32" "toUInt8", .convReg .m8),
   (wn "UInt16" "toUInt8", .convReg .m8)]

def binSpecs (production : Bool) : List (Lean.Name × Shape) :=
  if production then productionBinSpecs else legacyBinSpecs

def unSpecs (production : Bool) : List (Lean.Name × Shape) :=
  if production then productionUnSpecs else legacyUnSpecs

theorem and_and (b s : UInt64) (h : s &&& 63 = s) : (b &&& s) &&& 63 = b &&& s := by
  rw [UInt64.and_assoc, h]

theorem and_mod (x : UInt64) (k : Nat) (hk : k ≤ 64) :
    (x &&& UInt64.ofNat (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  have h : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hk
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  have hs : UInt64.size = 2 ^ 64 := rfl
  rw [UInt64.toNat_and, UInt64.toNat_ofNat_of_lt' (by omega), Nat.and_two_pow_sub_one_eq_mod]

theorem shl_mask (a b : UInt64) (k : Nat) (hk : k ≤ 64) :
    ((a &&& UInt64.ofNat (2 ^ k - 1)) <<< b) &&& UInt64.ofNat (2 ^ k - 1) =
      (a <<< b) &&& UInt64.ofNat (2 ^ k - 1) := by
  apply UInt64.toNat_inj.mp
  rw [and_mod _ k hk, and_mod _ k hk, UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft, and_mod _ k hk]
  have hd : 2 ^ k ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hk
  rw [Nat.mod_mod_of_dvd _ hd, Nat.mod_mod_of_dvd _ hd, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem and32_neg1 (x : UInt64) : evalBinImm .and32 x (-1) = x &&& 0xFFFFFFFF := by
  simp only [evalBinImm, BinOp.is32, BinOp.toAluOp, evalAlu32, zeroExt32, ite_true]
  have e : (-1 : Int32).toUInt32 = 0xFFFFFFFF := by decide
  rw [e]
  apply UInt64.toNat_inj.mp
  have := and_mod x 32 (by decide)
  simp at this
  have h2 : x.toNat % 4294967296 &&& 4294967295 = x.toNat % 4294967296 % 4294967296 :=
    Nat.and_two_pow_sub_one_eq_mod _ 32
  simp [this]
  rw [h2, Nat.mod_mod]

theorem and_ones (x : UInt64) : x &&& 18446744073709551615 = x := by
  apply UInt64.toNat_inj.mp
  have h := and_mod x 64 (Nat.le_refl _)
  rw [Nat.mod_eq_of_lt x.toNat_lt] at h
  exact h

theorem shl8 (a b : UInt64) : (a &&& 255) <<< b &&& 255 = a <<< b &&& 255 :=
  shl_mask a b 8 (by decide)

theorem shl16 (a b : UInt64) : (a &&& 65535) <<< b &&& 65535 = a <<< b &&& 65535 :=
  shl_mask a b 16 (by decide)

theorem shl32 (a b : UInt64) : (a &&& 4294967295) <<< b &&& 4294967295 = a <<< b &&& 4294967295 :=
  shl_mask a b 32 (by decide)

theorem legacyBinSpecs_ok : ∀ r ∈ legacyBinSpecs, ∃ f, scalarBinOps.lookup r.1 = some f ∧
    ∀ a b, f a b = r.2.out a b := by
  simp only [legacyBinSpecs, narrowRows, List.forall_mem_append, List.forall_mem_cons,
    List.not_mem_nil, false_imp_iff, implies_true, and_true]
  and_intros
  all_goals refine ⟨_, rfl, fun a b => ?_⟩
  all_goals first | rfl | skip
  all_goals simp [Shape.out, Mk.val, Mk.shv, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, boolW,
    CmpOp.evalU64, UInt64.and_assoc, and_ones, shl8, shl16, shl32]
theorem legacyUnSpecs_ok : ∀ r ∈ legacyUnSpecs, ∃ f, scalarUnOps.lookup r.1 = some f ∧
    ∀ a b, f a = r.2.out a b := by
  simp only [legacyUnSpecs, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  and_intros
  all_goals refine ⟨_, rfl, fun a b => ?_⟩
  all_goals simp [Shape.out, Mk.val, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64,
    UInt64.and_assoc, and_ones]

theorem cast32_mask (a : UInt64) : a.toUInt32.toUInt64 = a &&& 0xFFFFFFFF := by
  apply UInt64.toNat_inj.mp
  simpa using (and_mod a 32 (by decide)).symm

theorem native_add32 (a b : UInt64) : evalBinOp .add32 a b = (a + b) &&& 0xFFFFFFFF := by
  simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu32, ↓reduceIte,
    ← UInt64.toUInt32_add, cast32_mask]

theorem native_sub32 (a b : UInt64) : evalBinOp .sub32 a b = (a - b) &&& 0xFFFFFFFF := by
  simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu32, ↓reduceIte,
    ← UInt64.toUInt32_sub, cast32_mask]

theorem native_mul32 (a b : UInt64) : evalBinOp .mul32 a b = (a * b) &&& 0xFFFFFFFF := by
  simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu32, ↓reduceIte,
    ← UInt64.toUInt32_mul, cast32_mask]

theorem native_and32 (a b : UInt64) : evalBinOp .and32 a b = (a &&& b) &&& 0xFFFFFFFF := by
  simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu32, ↓reduceIte,
    ← UInt64.toUInt32_and, cast32_mask]

theorem native_or32 (a b : UInt64) : evalBinOp .or32 a b = (a ||| b) &&& 0xFFFFFFFF := by
  simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu32, ↓reduceIte,
    ← UInt64.toUInt32_or, cast32_mask]

theorem native_xor32 (a b : UInt64) : evalBinOp .xor32 a b = (a ^^^ b) &&& 0xFFFFFFFF := by
  simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu32, ↓reduceIte,
    ← UInt64.toUInt32_xor, cast32_mask]

theorem native_shl32 (a b : UInt64) : evalBinOp .lsh32 a b =
    ((a &&& 0xFFFFFFFF) <<< (b &&& 31)) &&& 0xFFFFFFFF := by
  simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu32, ↓reduceIte]
  have hb : b.toUInt32 &&& 31 < 32 := by
    change (b.toUInt32 &&& 31).toNat < 32
    simp only [UInt32.toNat_and]
    change b.toUInt32.toNat &&& 31 < 32
    have := Nat.and_two_pow_sub_one_eq_mod b.toUInt32.toNat 5
    simp only [Nat.reducePow, Nat.add_one_sub_one] at this
    rw [this]
    exact Nat.mod_lt _ (by decide)
  rw [UInt32.toUInt64_shiftLeft_of_lt _ _ hb, UInt32.toUInt64_and, cast32_mask, cast32_mask]
  change ((a &&& 0xFFFFFFFF) <<< ((b &&& 0xFFFFFFFF) &&& 31)) % 4294967296 = _
  have hm : (4294967295 : UInt64) &&& 31 = 31 := by decide
  rw [UInt64.and_assoc, hm]
  apply UInt64.toNat_inj.mp
  exact (and_mod _ 32 (by decide)).symm

theorem native_shr32 (a b : UInt64) : evalBinOp .rsh32 a b =
    (a &&& 0xFFFFFFFF) >>> (b &&& 31) := by
  simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu32, ↓reduceIte]
  rw [UInt32.toUInt64_shiftRight, UInt32.toUInt64_and, cast32_mask, cast32_mask]
  change (a &&& 0xFFFFFFFF) >>> (((b &&& 0xFFFFFFFF) &&& 31) % 32) = _
  have hm : (4294967295 : UInt64) &&& 31 = 31 := by decide
  rw [UInt64.and_assoc, hm]
  congr 1
  apply UInt64.toNat_inj.mp
  have h := and_mod b 5 (by decide)
  simp at h
  simp [h]

theorem productionBinSpecs_ok : ∀ r ∈ productionBinSpecs,
    ∃ f, scalarBinOps.lookup r.1 = some f ∧ ∀ a b, f a b = r.2.out a b := by
  simp only [productionBinSpecs, productionNarrowRows, List.forall_mem_append, List.forall_mem_cons,
    List.not_mem_nil, false_imp_iff, implies_true, and_true]
  and_intros
  all_goals refine ⟨_, rfl, fun a b => ?_⟩
  all_goals simp only [Shape.out, native_add32, native_sub32, native_mul32,
    native_and32, native_or32, native_xor32, native_shl32, native_shr32]
  all_goals simp [Mk.val, Mk.shv, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64,
    UInt64.and_assoc, and_ones, shl8, shl16]

theorem productionUnSpecs_ok : ∀ r ∈ productionUnSpecs,
    ∃ f, scalarUnOps.lookup r.1 = some f ∧ ∀ a b, f a = r.2.out a b := by
  simp only [productionUnSpecs, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  and_intros
  all_goals refine ⟨_, rfl, fun a b => ?_⟩
  all_goals simp [Shape.out, Mk.val, UInt64.and_assoc, and_ones]

theorem binSpecs_ok (production : Bool) : ∀ r ∈ binSpecs production,
    ∃ f, scalarBinOps.lookup r.1 = some f ∧ ∀ a b, f a b = r.2.out a b := by
  cases production
  · exact legacyBinSpecs_ok
  · exact productionBinSpecs_ok

theorem unSpecs_ok (production : Bool) : ∀ r ∈ unSpecs production,
    ∃ f, scalarUnOps.lookup r.1 = some f ∧ ∀ a b, f a = r.2.out a b := by
  cases production
  · exact legacyUnSpecs_ok
  · exact productionUnSpecs_ok

theorem Mk.sh_eval (m : Mk) (x : UInt64) (h : m ≠ .m1) : evalBinImm .and64 x m.sh = x &&& m.shv := by
  cases m
  all_goals first | exact absurd rfl h | rfl

theorem Mk.eval (m : Mk) (d s : VReg) (st : IRState) :
    evalIRStmt (m.stmt d s) st = some (st.setVReg d (st.vregs s &&& m.val)) := by
  cases m
  case m32 =>
    simp [Mk.stmt, evalIRStmt, and32_neg1, Mk.val]
    decide
  all_goals rfl

theorem safe_binOp (op : BinOp) (h : isSafe op = true) (d l r : VReg) (st : IRState) :
    evalIRStmt (.binOp op d l r) st = some (st.setVReg d (evalBinOp op (st.vregs l) (st.vregs r))) := by
  cases op
  all_goals simp_all [isSafe, evalIRStmt]

/-- Registers written by a slice in order, the final one is the destination. -/
def Shape.writes (sh : Shape) (w1 w2 w3 w4 rd : VReg) : List VReg :=
  (sh.stmts 0 0 w1 w2 w3 w4 rd).filterMap Stmt.defReg?

theorem Mk.def (m : Mk) (d s : VReg) : (m.stmt d s).defReg? = some d := by
  cases m
  all_goals rfl

theorem def_binOp (op : BinOp) (d l r : VReg) : (Stmt.binOp op d l r).defReg? = some d := rfl

theorem def_binImm (op : BinOp) (d l : VReg) (i : Int32) :
    (Stmt.binImm op d l i).defReg? = some d := rfl

theorem def_const (d : VReg) (v : UInt64) : (Stmt.constImm d v).defReg? = some d := rfl

theorem def_cmp (op : CmpOp) (d l r : VReg) : (Stmt.cmp op d l r).defReg? = some d := rfl

theorem Shape.writes_eq (sh : Shape) (a b w1 w2 w3 w4 rd : VReg) :
    (sh.stmts a b w1 w2 w3 w4 rd).filterMap Stmt.defReg? = sh.writes w1 w2 w3 w4 rd := by
  cases sh
  all_goals simp only [Shape.writes, Shape.stmts, List.filterMap_cons, Mk.def, def_binOp, def_binImm,
    def_cmp, def_const, List.filterMap_nil]

def isAlu : Stmt → Bool
  | .binOp op _ _ _ | .binImm op _ _ _ => isSafe op
  | .cmp .. | .constImm .. => true
  | _ => false

theorem Mk.alu (m : Mk) (d s : VReg) : isAlu (m.stmt d s) = true := by
  cases m
  all_goals rfl

theorem alu_binOp (op : BinOp) (d l r : VReg) : isAlu (.binOp op d l r) = isSafe op := rfl

theorem alu_binImm (op : BinOp) (d l : VReg) (i : Int32) : isAlu (.binImm op d l i) = isSafe op :=
  rfl

theorem alu_const (d : VReg) (v : UInt64) : isAlu (.constImm d v) = true := rfl

theorem alu_cmp (op : CmpOp) (d l r : VReg) : isAlu (.cmp op d l r) = true := rfl

theorem Shape.alu (sh : Shape) (hs : sh.safe = true) (a b w1 w2 w3 w4 rd : VReg) :
    ∀ s ∈ sh.stmts a b w1 w2 w3 w4 rd, isAlu s = true := by
  cases sh
  all_goals simp_all (config := {decide := true}) [Shape.stmts, Shape.safe, alu_binOp, alu_binImm,
    alu_cmp, alu_const, Mk.alu, isSafe]

/-- A run of ALU statements is a chain of single-register writes. -/
inductive Chain : List VReg → IRState → IRState → Prop
  | nil (st : IRState) : Chain [] st st
  | cons {w : VReg} {ws : List VReg} {st st' : IRState} (v : UInt64) :
      Chain ws (st.setVReg w v) st' → Chain (w :: ws) st st'

theorem eval_alu (s : Stmt) (h : isAlu s = true) (st : IRState) :
    ∃ d v, s.defReg? = some d ∧ evalIRStmt s st = some (st.setVReg d v) := by
  cases s
  all_goals simp_all [isAlu, Stmt.defReg?, evalIRStmt, isSafe]
  all_goals exact ⟨_, rfl⟩

theorem chain_of_eval : ∀ (l : List Stmt) (st st' : IRState), (∀ s ∈ l, isAlu s = true) →
    evalIRStmts l st = some st' → Chain (l.filterMap Stmt.defReg?) st st'
  | [], st, st', _, h => by
    simp only [evalIRStmts, Option.some.injEq] at h
    subst h
    exact .nil _
  | s :: rest, st, st', hl, h => by
    obtain ⟨d, v, hd, he⟩ := eval_alu s (hl s (by simp)) st
    simp only [evalIRStmts, he] at h
    simp only [List.filterMap_cons, hd]
    exact .cons v (chain_of_eval rest _ st' (fun x hx => hl x (by simp [hx])) h)

theorem safe_binImm (op : BinOp) (h : isSafe op = true) (d l : VReg) (i : Int32) (st : IRState) :
    evalIRStmt (.binImm op d l i) st = some (st.setVReg d (evalBinImm op (st.vregs l) i)) := by
  cases op
  all_goals simp_all [isSafe, evalIRStmt]

theorem eval_cmp (op : CmpOp) (d l r : VReg) (st : IRState) :
    evalIRStmt (.cmp op d l r) st =
      some (st.setVReg d (if op.evalU64 (st.vregs l) (st.vregs r) then 1 else 0)) := rfl

theorem imm63 (x : UInt64) : evalBinImm .and64 x 63 = x &&& 63 := rfl

theorem immXor1 (x : UInt64) : evalBinImm .xor64 x 1 = evalBinOp .xor64 x 1 := rfl

theorem eval_const (d : VReg) (v : UInt64) (st : IRState) :
    evalIRStmt (.constImm d v) st = some (st.setVReg d v) := rfl

theorem bin_and (a b : UInt64) : evalBinOp .and64 a b = a &&& b := rfl

theorem Shape.val (sh : Shape) (hs : sh.safe = true) (a b w1 w2 w3 w4 rd : VReg) (st st' : IRState)
    (hnd : (sh.writes w1 w2 w3 w4 rd).Nodup) (ha : a ∉ sh.writes w1 w2 w3 w4 rd)
    (hb : b ∉ sh.writes w1 w2 w3 w4 rd)
    (h : evalIRStmts (sh.stmts a b w1 w2 w3 w4 rd) st = some st') :
    st'.vregs rd = sh.out (st.vregs a) (st.vregs b) := by
  cases sh
  case bin64 op =>
    have hso : isSafe op = true := hs
    simp [Shape.writes, Shape.stmts, def_binOp, evalIRStmts, safe_binOp op hso] at ha hb h
    subst h
    simp [Shape.out]
  case binM m op =>
    have hso : isSafe op = true := hs
    simp [Shape.writes, Shape.stmts, def_binOp, Mk.def, evalIRStmts, safe_binOp op hso, Mk.eval]
      at hnd ha hb h
    subst h
    simp [Shape.out]
  case shl64 =>
    simp (config := {decide := true}) [Shape.writes, Shape.stmts, def_binOp, def_binImm,
      evalIRStmts, safe_binOp, safe_binImm, isSafe] at hnd ha hb h
    subst h
    simp [Shape.out, imm63, ha.1]
  case shr64 =>
    simp (config := {decide := true}) [Shape.writes, Shape.stmts, def_binOp, def_binImm,
      evalIRStmts, safe_binOp, safe_binImm, isSafe] at hnd ha hb h
    subst h
    simp [Shape.out, imm63, ha.1]
  case shlM m =>
    have hm : m ≠ .m1 := by simpa [Shape.safe] using hs
    simp (config := {decide := true}) [Shape.writes, Shape.stmts, def_binOp, def_binImm, Mk.def,
      evalIRStmts, safe_binOp, safe_binImm, isSafe, Mk.eval] at hnd ha hb h
    subst h
    simp [Shape.out, Mk.sh_eval m _ hm, ha.1]
  case shrM m =>
    have hm : m ≠ .m1 := by simpa [Shape.safe] using hs
    simp (config := {decide := true}) [Shape.writes, Shape.stmts, def_binOp, def_binImm, Mk.def,
      evalIRStmts, safe_binOp, safe_binImm, isSafe, Mk.eval] at hnd ha hb h
    subst h
    simp [Shape.out, Mk.sh_eval m _ hm, ha.1, hnd.1.1]
  case cmp64 =>
    simp (config := {decide := true}) [Shape.writes, Shape.stmts, def_cmp, evalIRStmts,
      eval_cmp] at hnd ha hb h
    subst h
    simp [Shape.out]
  case cmpM m op =>
    simp (config := {decide := true}) [Shape.writes, Shape.stmts, def_cmp, Mk.def, evalIRStmts,
      eval_cmp, Mk.eval] at hnd ha hb h
    subst h
    simp [Shape.out, hb.1, hnd.1.1]
  case conv m =>
    simp (config := {decide := true}) [Shape.writes, Shape.stmts, Mk.def, evalIRStmts, Mk.eval]
      at hnd ha hb h
    subst h
    simp [Shape.out]
  case bnot =>
    simp (config := {decide := true}) [Shape.writes, Shape.stmts, def_binImm, Mk.def, evalIRStmts,
      Mk.eval, safe_binImm, isSafe] at hnd ha hb h
    subst h
    simp [Shape.out, immXor1, Mk.val]
  case binReg m op =>
    have hso : isSafe op = true := hs
    simp [Shape.writes, Shape.stmts, def_binOp, def_const, evalIRStmts,
      safe_binOp op hso, safe_binOp .and64 (by decide), eval_const] at hnd ha hb h
    subst h
    simp_all [Shape.out, bin_and]
  case shlReg m =>
    simp (config := {decide := true}) [Shape.writes, Shape.stmts, def_binOp, def_const,
      evalIRStmts, safe_binOp, isSafe, eval_const] at hnd ha hb h
    subst h
    simp_all [Shape.out, bin_and]
  case shrReg m =>
    simp (config := {decide := true}) [Shape.writes, Shape.stmts, def_binOp, def_const,
      evalIRStmts, safe_binOp, isSafe, eval_const] at hnd ha hb h
    subst h
    simp_all [Shape.out, bin_and]
  case convReg m =>
    simp (config := {decide := true}) [Shape.writes, Shape.stmts, def_binOp, def_const,
      evalIRStmts, safe_binOp, isSafe, eval_const] at hnd ha hb h
    subst h
    simp_all [Shape.out, bin_and]

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List (α × β)) (k : α) (v : β), l.lookup k = some v → (k, v) ∈ l
  | [], k, v, h => by simp [List.lookup] at h
  | (a, b) :: l, k, v, h => by
    by_cases hk : (k == a) = true
    · simp only [List.lookup, hk, Option.some.injEq] at h
      have := eq_of_beq hk
      subst this
      subst h
      simp
    · simp only [List.lookup, hk] at h
      exact List.mem_cons_of_mem _ (lookup_mem l k v h)

theorem eval_bin (production : Bool) (ro : MonoRodata) (fn : Lean.Name) (sh : Shape)
    (h : (binSpecs production).lookup fn = some sh)
    (va vb : UInt64) (mc : MonoMach) :
    evalPrim ro fn [.scalar va, .scalar vb] mc = .val (.scalar (sh.out va vb)) mc := by
  obtain ⟨f, hf, hout⟩ := binSpecs_ok production (fn, sh) (lookup_mem _ _ _ h)
  simp only [evalPrim, hf, hout]

theorem eval_un (production : Bool) (ro : MonoRodata) (fn : Lean.Name) (sh : Shape)
    (h : (unSpecs production).lookup fn = some sh)
    (va vb : UInt64) (mc : MonoMach) :
    evalPrim ro fn [.scalar va] mc = .val (.scalar (sh.out va vb)) mc := by
  obtain ⟨f, hf, hout⟩ := unSpecs_ok production (fn, sh) (lookup_mem _ _ _ h)
  simp only [evalPrim, hf, hout va vb]

theorem eval_exists : ∀ (l : List Stmt) (st : IRState), (∀ s ∈ l, isAlu s = true) →
    ∃ st', evalIRStmts l st = some st'
  | [], st, _ => ⟨st, rfl⟩
  | s :: rest, st, hl => by
    obtain ⟨d, v, _, he⟩ := eval_alu s (hl s (by simp)) st
    obtain ⟨st', h'⟩ := eval_exists rest (st.setVReg d v) (fun x hx => hl x (by simp [hx]))
    exact ⟨st', by simp [evalIRStmts, he, h']⟩

theorem isAlu_plain (s : Stmt) (h : isAlu s = true) : isPlainStmt s = true := by
  cases s
  all_goals simp_all [isAlu, isPlainStmt]

theorem segs_of_eval (p : Program) : ∀ (l : List Stmt) (c : IRCursor) (rest : List Stmt)
    (st' : IRState), c.stmts = l ++ rest → (∀ s ∈ l, isAlu s = true) →
    evalIRStmts l c.st = some st' → IRSegs p c { c with stmts := rest, st := st' }
  | [], c, rest, st', hc, _, h => by
    simp only [evalIRStmts, Option.some.injEq] at h
    subst h
    cases c
    simp only [List.nil_append] at hc
    subst hc
    exact IRSegs.refl _
  | s :: l, c, rest, st', hc, hl, h => by
    obtain ⟨d, v, _, he⟩ := eval_alu s (hl s (by simp)) c.st
    simp only [evalIRStmts, he] at h
    have hstep := IRStep.plain (p := p) (c := c) (s := s) (rest := l ++ rest) (st1 := _)
      (by simpa using hc) (isAlu_plain s (hl s (by simp))) he
    exact IRSegs.step hstep (segs_of_eval p l _ rest st' rfl
      (fun x hx => hl x (by simp [hx])) h)

theorem Chain.fields {ws : List VReg} {st st' : IRState} (h : Chain ws st st') :
    st'.mem = st.mem ∧ st'.stackPtr = st.stackPtr ∧ st'.rodataBytes = st.rodataBytes := by
  induction h with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons v _ ih => exact ih

theorem Chain.matches {ws : List VReg} {st st' : IRState} (h : Chain ws st st') (rep : VarRep)
    (v : MonoVal) (hav : ∀ w ∈ ws, avoids w rep = true) (hm : rep.Matches st v) :
    rep.Matches st' v := by
  revert hav hm
  induction h with
  | nil => exact fun _ hm => hm
  | cons w _ ih =>
    exact fun hav hm => ih (fun x hx => hav x (by simp [hx]))
      (matches_write _ _ _ rep v (hav _ (by simp)) hm)

theorem Chain.jp {ctx : LowerCtx} {roots : List (MonoVar × Nat)} {jps : List (MonoVar × MonoJp)}
    {ws : List VReg} {st st' : IRState} (h : Chain ws st st')
    (hp : ∀ w ∈ ws, jpProtected ctx w roots) (hj : JpEnvRel ctx roots jps st) :
    JpEnvRel ctx roots jps st' := by
  revert hp hj
  induction h with
  | nil => exact fun _ hj => hj
  | cons v _ ih =>
    exact fun hp hj => ih (fun x hx => hp x (by simp [hx])) (jp_write (hp _ (by simp)) hj v)

/-! ## Validator -/

local instance : DecidableEq VarRep := fun a b => decidable_of_iff _ (rep_beq a b)
local instance : DecidableEq MonoCode := fun a b => decidable_of_iff _ (code_beq a b)

mutual
/-- Kernel-reducible twin of `LowerValue.avoids` (the original is well-founded, hence opaque). -/
def avK (r : VReg) : VarRep → Bool
  | .joinedStep t p => r != t && r != p
  | .joinedPair t x y => r != t && r != x && r != y
  | .reg s | .boolReg s => r != s
  | .ctorTag _ fs => avKs r fs
  | _ => true
def avKs (r : VReg) : List VarRep → Bool
  | [] => true
  | f :: fs => avK r f && avKs r fs
end

theorem avK_eq (r : VReg) (p : VarRep) : avK r p = avoids r p := by
  induction p using VarRep.rec (motive_2 := fun fs => avKs r fs = fs.all (avoids r))
  all_goals simp_all [avK, avKs, avoids]

/-- Register holding a source variable. -/
def regOf (m : VarMap) : MonoAtom → Option VReg
  | .var x =>
    match m.lookup? x with
    | some (.reg r) => some r
    | _ => none
  | _ => none

/-- Slice shape and operand registers (unary shapes read their operand twice). -/
def plan (production : Bool) (m : VarMap) (fn : Lean.Name) : List MonoAtom → Option (Shape × VReg × VReg)
  | [x] =>
    match regOf m x, (unSpecs production).lookup fn with
    | some a, some sh => some (sh, a, a)
    | _, _ => none
  | [x, y] =>
    match regOf m x, regOf m y, (binSpecs production).lookup fn with
    | some a, some b, some sh => some (sh, a, b)
    | _, _, _ => none
  | _ => none

def slot (l : List Stmt) (i : Nat) : VReg := ((l[i]?).bind Stmt.defReg?).getD 0

def Shape.len (sh : Shape) : Nat := (sh.stmts 0 0 0 0 0 0 0).length

theorem Shape.stmts_length (sh : Shape) (a b w1 w2 w3 w4 rd : VReg) :
    (sh.stmts a b w1 w2 w3 w4 rd).length = sh.len := by
  cases sh
  all_goals rfl

/-- Successor, register-preservation and slice checks for a located scalar slice. -/
def sliceOk (ctx : LowerCtx) (n s : LowerNode) (dst : MonoVar) (fn : Lean.Name) (body : MonoCode)
    (sh : Shape) (a b : VReg) (blk : Block) : Bool :=
  let sl := blk.stmts.toList.drop n.irLoc.stmtIdx
  let w1 := slot sl 0
  let w2 := slot sl 1
  let w3 := slot sl 2
  let w4 := slot sl 3
  let rd := slot sl (sh.len - 1)
  let ws := sh.writes w1 w2 w3 w4 rd
  (findDecl ctx.source fn).isNone && sh.safe &&
  decide (sl.take sh.len = sh.stmts a b w1 w2 w3 w4 rd) &&
  decide (s.irLoc = { n.irLoc with stmtIdx := n.irLoc.stmtIdx + sh.len }) &&
  decide (ws.Nodup) && decide (a ∉ ws) && decide (b ∉ ws) &&
  decide (s.srcCode = body) &&
  decide (Flow n s) &&
  decide (∀ q ∈ s.jpMap, q ∈ n.jpMap) &&
  decide (∀ w ∈ ws, jpProtected ctx w s.jpMap) &&
  s.varMap.all (fun p =>
    if p.1 = dst then decide (p.2 = .reg rd)
    else decide (p ∈ n.varMap) && ws.all (fun w => avK w p.2))

/-- Validate the exact emitted IR slice of a scalar primitive binding. -/
def checkScalarWith (production : Bool) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .scalar && match n.srcCode, n.succs with
  | .letBind dst (.app fn args) body, [j] =>
    match ctx.cert.nodes[j]?, n.irLoc.func? ctx.target, plan production n.varMap fn args with
    | some s, some f, some (sh, a, b) =>
      match findBlock? f.blocks.toList n.irLoc.blockId with
      | some blk => sliceOk ctx n s dst fn body sh a b blk
      | none => false
    | _, _, _ => false
  | _, _ => false

theorem regOf_sound {m : VarMap} {env : MonoEnv} {st : IRState} {at' : MonoAtom} {a : VReg}
    (hv : ∀ p ∈ m, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    (hr : regOf m at' = some a) : evalAtom env at' = some (.scalar (st.vregs a)) := by
  cases at' with
  | var x =>
    simp only [regOf] at hr
    cases hl : m.lookup? x with
    | none => simp [hl] at hr
    | some rep =>
      cases rep
      all_goals simp [hl] at hr
      subst hr
      obtain ⟨p, hp, hpe⟩ := Option.map_eq_some_iff.mp hl
      have hmem := List.mem_of_find?_eq_some hp
      have hx : p.1 = x := by simpa using List.find?_some hp
      obtain ⟨v, hvx, hvm⟩ := hv p hmem
      rw [hx] at hvx
      rw [hpe] at hvm
      cases v with
      | scalar w =>
        simp only [VarRep.Matches] at hvm
        simp [evalAtom, hvx, hvm]
      | nat _ => exact absurd hvm (by simp [VarRep.Matches])
      | ctor _ _ => exact absurd hvm (by simp [VarRep.Matches])
      | erased => exact absurd hvm (by simp [VarRep.Matches])
  | lit _ => simp [regOf] at hr
  | erased => simp [regOf] at hr

theorem plan_sound {production : Bool} {m : VarMap} {env : MonoEnv} {st : IRState} {args : List MonoAtom}
    {fn : Lean.Name} {sh : Shape} {a b : VReg}
    (hv : ∀ p ∈ m, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    (hp : plan production m fn args = some (sh, a, b)) :
    ∃ xs, evalAtoms env args = some xs ∧
      ∀ ro mc, evalPrim ro fn xs mc = .val (.scalar (sh.out (st.vregs a) (st.vregs b))) mc := by
  match args, hp with
  | [x], hp =>
    simp only [plan] at hp
    cases hx : regOf m x with
    | none => simp [hx] at hp
    | some a' =>
      cases hs : (unSpecs production).lookup fn with
      | none => simp [hx, hs] at hp
      | some sh' =>
        simp only [hx, hs, Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl, rfl⟩ := hp
        exact ⟨_, by simp [evalAtoms, regOf_sound hv hx], fun ro mc => eval_un production ro fn _ hs _ _ mc⟩
  | [x, y], hp =>
    simp only [plan] at hp
    cases hx : regOf m x with
    | none => simp [hx] at hp
    | some a' =>
      cases hy : regOf m y with
      | none => simp [hx, hy] at hp
      | some b' =>
        cases hs : (binSpecs production).lookup fn with
        | none => simp [hx, hy, hs] at hp
        | some sh' =>
          simp only [hx, hy, hs, Option.some.injEq, Prod.mk.injEq] at hp
          obtain ⟨rfl, rfl, rfl⟩ := hp
          exact ⟨_, by simp [evalAtoms, regOf_sound hv hx, regOf_sound hv hy],
            fun ro mc => eval_bin production ro fn _ hs _ _ mc⟩
  | [], hp => simp [plan] at hp
  | _ :: _ :: _ :: _, hp => simp [plan] at hp

open LowerRegFacts

/-- First certified register holding the requested constant. -/
def findEqImm (fs : List RegFact) (w : UInt64) : Option VReg :=
  fs.findSome? fun f => match f with
    | .eqImm r v => if v == w then some r else none
    | _ => none

/-- Resolve static scalar operands only through certified register facts. -/
def regOfWithFacts (fs : List RegFact) (m : VarMap) : MonoAtom → Option VReg
  | .var x => match m.lookup? x with
    | some (.reg r) => some r
    | some (.constScalar w) => findEqImm fs w
    | _ => none
  | .lit (.uint64 w) => findEqImm fs w
  | _ => none

theorem findEqImm_sound {fs w r st} (hf : FactsHold fs st)
    (h : findEqImm fs w = some r) : st.vregs r = w := by
  induction fs with
  | nil => simp [findEqImm] at h
  | cons f fs ih =>
    cases f with
    | isBit a | masked a _ =>
      exact ih (fun f hm => hf f (List.mem_cons_of_mem _ hm)) (by simpa [findEqImm] using h)
    | eqImm a v =>
      by_cases he : v = w
      · simp [findEqImm, he] at h
        subst r
        subst v
        exact hf _ List.mem_cons_self
      · simp [findEqImm, he] at h
        exact ih (fun f hm => hf f (List.mem_cons_of_mem _ hm)) (by simpa [findEqImm] using h)

theorem regOfWithFacts_sound {fs m env st atom r}
    (hf : FactsHold fs st)
    (hv : ∀ p ∈ m, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    (hr : regOfWithFacts fs m atom = some r) :
    evalAtom env atom = some (.scalar (st.vregs r)) := by
  cases atom with
  | var x =>
    cases hl : m.lookup? x with
    | none => simp [regOfWithFacts, hl] at hr
    | some rep =>
      cases rep
      all_goals try simp [regOfWithFacts, hl] at hr
      case reg a =>
        exact regOf_sound hv (by simpa [regOf, hl] using hr)
      case constScalar w =>
        have he := findEqImm_sound hf hr
        obtain ⟨p, hp, hpe⟩ := Option.map_eq_some_iff.mp hl
        have hx : p.1 = x := by simpa using List.find?_some hp
        obtain ⟨v, hev, hm⟩ := hv p (List.mem_of_find?_eq_some hp)
        rw [hpe] at hm
        cases v
        all_goals simp_all [VarRep.Matches, evalAtom]
  | lit l =>
    cases l
    all_goals try simp [regOfWithFacts] at hr
    next w =>
      have he := findEqImm_sound hf hr
      simp [evalAtom, litVal, he]
  | erased => simp [regOfWithFacts] at hr

/-- Enumerate all certified choices, retaining direct register operands. -/
def regsWithFacts (fs : List RegFact) (m : VarMap) (a : MonoAtom) : List VReg :=
  match regOf m a with
  | some r => [r]
  | none => fs.flatMap (fun f => (regOfWithFacts [f] m a).toList)

theorem regsWithFacts_sound {fs m env st atom r}
    (hf : FactsHold fs st)
    (hv : ∀ p ∈ m, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    (hr : r ∈ regsWithFacts fs m atom) : evalAtom env atom = some (.scalar (st.vregs r)) := by
  unfold regsWithFacts at hr
  cases hd : regOf m atom with
  | some a =>
    simp only [hd, List.mem_singleton] at hr
    subst r
    exact regOf_sound hv hd
  | none =>
    rw [hd] at hr
    obtain ⟨f, hmem, hr⟩ := List.mem_flatMap.mp hr
    apply regOfWithFacts_sound (fs := [f]) _ hv (Option.mem_toList.mp hr)
    intro g hg
    have he : g = f := by simpa using hg
    subst g
    exact hf f hmem

def narrowCmpRows (t : String) (m : Mk) : List (Lean.Name × Mk × CmpOp) :=
  [(wn t "lt", m, .ult), (wn t "decLt", m, .ult),
   (wn t "le", m, .ule), (wn t "decLe", m, .ule),
   (wn t "eq", m, .eq), (wn t "beq", m, .eq), (wn t "decEq", m, .eq)]

/-- Direct comparisons require both operands to have the primitive's width. -/
def narrowCmpSpecs : List (Lean.Name × Mk × CmpOp) :=
  [(`Bool.beq, .m1, .eq), (`Bool.decEq, .m1, .eq)] ++
    narrowCmpRows "UInt8" .m8 ++ narrowCmpRows "UInt16" .m16 ++ narrowCmpRows "UInt32" .m32

theorem narrowCmpSpecs_ok : ∀ r ∈ narrowCmpSpecs,
    (binSpecs false).lookup r.1 = some (.cmpM r.2.1 r.2.2) := by
  simp only [narrowCmpSpecs, narrowCmpRows, List.forall_mem_append, List.forall_mem_cons,
    List.not_mem_nil, false_imp_iff, implies_true, and_true]
  repeat' constructor
  all_goals rfl

theorem narrowCmp_direct_sound {st : IRState} {a b m op}
    (ha : st.vregs a &&& m.val = st.vregs a) (hb : st.vregs b &&& m.val = st.vregs b) :
    (Shape.cmp64 op).out (st.vregs a) (st.vregs b) =
      (Shape.cmpM m op).out (st.vregs a) (st.vregs b) := by
  simp [Shape.out, ha, hb]

def narrowCmpPlans (fs : List RegFact) (vars : VarMap) (fn : Lean.Name) (x y : MonoAtom) :
    List (Shape × VReg × VReg) :=
  match narrowCmpSpecs.lookup fn with
  | none => []
  | some (m, op) =>
    ((regsWithFacts fs vars x).filter (fun a => hasMask fs a m.val)).flatMap fun a =>
      ((regsWithFacts fs vars y).filter (fun b => hasMask fs b m.val)).map fun b =>
        (.cmp64 op, a, b)

theorem narrowCmpPlans_sound {fs vars env st fn x y sh a b}
    (hf : FactsHold fs st)
    (hv : ∀ p ∈ vars, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    (hp : (sh, a, b) ∈ narrowCmpPlans fs vars fn x y) :
    ∃ xs, evalAtoms env [x, y] = some xs ∧
      ∀ ro mc, evalPrim ro fn xs mc = .val (.scalar (sh.out (st.vregs a) (st.vregs b))) mc := by
  unfold narrowCmpPlans at hp
  cases hs : narrowCmpSpecs.lookup fn with
  | none => simp [hs] at hp
  | some spec =>
    obtain ⟨m, op⟩ := spec
    rw [hs] at hp
    obtain ⟨ra, hra, hr⟩ := List.mem_flatMap.mp hp
    obtain ⟨rb, hrb, he⟩ := List.mem_map.mp hr
    cases he
    obtain ⟨hra, hma⟩ := List.mem_filter.mp hra
    obtain ⟨hrb, hmb⟩ := List.mem_filter.mp hrb
    refine ⟨[.scalar (st.vregs a), .scalar (st.vregs b)], ?_, ?_⟩
    · simp [evalAtoms, regsWithFacts_sound hf hv hra, regsWithFacts_sound hf hv hrb]
    intro ro mc
    rw [narrowCmp_direct_sound (hasMask_sound hf hma) (hasMask_sound hf hmb)]
    exact eval_bin false ro fn _ (narrowCmpSpecs_ok _ (lookup_mem _ _ _ hs)) _ _ mc

def narrowBitRows (t : String) (m : Mk) : List (Lean.Name × Mk × BinOp) :=
  [(wn t "land", m, .and64), (wn t "lor", m, .or64), (wn t "xor", m, .xor64)]

/-- Direct narrow bitwise ops require both operands to have the primitive's width. -/
def narrowBitSpecs : List (Lean.Name × Mk × BinOp) :=
  [(`Bool.and, .m1, .and64), (`Bool.or, .m1, .or64), (`Bool.xor, .m1, .xor64)] ++
    narrowBitRows "UInt8" .m8 ++ narrowBitRows "UInt16" .m16

theorem narrowBitSpecs_ok : ∀ r ∈ narrowBitSpecs,
    (binSpecs false).lookup r.1 = some (.binM r.2.1 r.2.2) := by
  simp only [narrowBitSpecs, narrowBitRows, wn, List.forall_mem_append, List.forall_mem_cons,
    List.not_mem_nil, false_imp_iff, implies_true, and_true]
  repeat' constructor
  all_goals rfl

theorem narrowBitSpecs_op : ∀ r ∈ narrowBitSpecs,
    r.2.2 = .and64 ∨ r.2.2 = .or64 ∨ r.2.2 = .xor64 := by
  simp [narrowBitSpecs, narrowBitRows]

theorem narrowBit_direct_sound {st : IRState} {a b m op}
    (hop : op = .and64 ∨ op = .or64 ∨ op = .xor64)
    (ha : st.vregs a &&& m.val = st.vregs a) (hb : st.vregs b &&& m.val = st.vregs b) :
    (Shape.bin64 op).out (st.vregs a) (st.vregs b) =
      (Shape.binM m op).out (st.vregs a) (st.vregs b) := by
  rcases hop with rfl | rfl | rfl
  · simp only [Shape.out, evalBinOp, BinOp.is32, Bool.false_eq_true, ↓reduceIte,
      BinOp.toAluOp, evalAlu64]
    rw [UInt64.and_assoc, hb]
  · simp only [Shape.out, evalBinOp, BinOp.is32, Bool.false_eq_true, ↓reduceIte,
      BinOp.toAluOp, evalAlu64]
    exact (LowerRegFacts.masked_or ha hb).symm
  · simp only [Shape.out, evalBinOp, BinOp.is32, Bool.false_eq_true, ↓reduceIte,
      BinOp.toAluOp, evalAlu64]
    exact (LowerRegFacts.masked_xor ha hb).symm

def narrowBitPlans (fs : List RegFact) (vars : VarMap) (fn : Lean.Name) (x y : MonoAtom) :
    List (Shape × VReg × VReg) :=
  match narrowBitSpecs.lookup fn with
  | none => []
  | some (m, op) =>
    ((regsWithFacts fs vars x).filter (fun a => hasMask fs a m.val)).flatMap fun a =>
      ((regsWithFacts fs vars y).filter (fun b => hasMask fs b m.val)).map fun b =>
        (.bin64 op, a, b)

theorem narrowBitPlans_sound {fs vars env st fn x y sh a b}
    (hf : FactsHold fs st)
    (hv : ∀ p ∈ vars, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    (hp : (sh, a, b) ∈ narrowBitPlans fs vars fn x y) :
    ∃ xs, evalAtoms env [x, y] = some xs ∧
      ∀ ro mc, evalPrim ro fn xs mc = .val (.scalar (sh.out (st.vregs a) (st.vregs b))) mc := by
  unfold narrowBitPlans at hp
  cases hs : narrowBitSpecs.lookup fn with
  | none => simp [hs] at hp
  | some spec =>
    obtain ⟨m, op⟩ := spec
    rw [hs] at hp
    obtain ⟨ra, hra, hr⟩ := List.mem_flatMap.mp hp
    obtain ⟨rb, hrb, he⟩ := List.mem_map.mp hr
    cases he
    obtain ⟨hra, hma⟩ := List.mem_filter.mp hra
    obtain ⟨hrb, hmb⟩ := List.mem_filter.mp hrb
    refine ⟨[.scalar (st.vregs a), .scalar (st.vregs b)], ?_, ?_⟩
    · simp [evalAtoms, regsWithFacts_sound hf hv hra, regsWithFacts_sound hf hv hrb]
    intro ro mc
    have hmem := lookup_mem _ _ _ hs
    rw [narrowBit_direct_sound (narrowBitSpecs_op _ hmem) (hasMask_sound hf hma) (hasMask_sound hf hmb)]
    exact eval_bin false ro fn _ (narrowBitSpecs_ok _ hmem) _ _ mc

/-- All operand plans are checked against the actual slice before selecting a register. -/
def planWithFacts (production : Bool) (fs : List RegFact) (m : VarMap) (fn : Lean.Name) :
    List MonoAtom → List (Shape × VReg × VReg)
  | [x] => match (unSpecs production).lookup fn with
    | some sh => (regsWithFacts fs m x).map (fun a => (sh, a, a))
    | none => []
  | [x, y] => narrowCmpPlans fs m fn x y ++ narrowBitPlans fs m fn x y ++
    (match (binSpecs production).lookup fn with
    | some sh => (regsWithFacts fs m x).flatMap fun a =>
        (regsWithFacts fs m y).map (fun b => (sh, a, b))
    | none => [])
  | _ => []

theorem planWithFacts_sound {production fs m env st args fn sh a b}
    (hf : FactsHold fs st)
    (hv : ∀ p ∈ m, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    (hp : (sh, a, b) ∈ planWithFacts production fs m fn args) :
    ∃ xs, evalAtoms env args = some xs ∧
      ∀ ro mc, evalPrim ro fn xs mc = .val (.scalar (sh.out (st.vregs a) (st.vregs b))) mc := by
  match args with
  | [x] =>
    simp only [planWithFacts] at hp
    cases hs : (unSpecs production).lookup fn with
    | none => simp [hs] at hp
    | some sh' =>
      rw [hs] at hp
      obtain ⟨r, hr, he⟩ := List.mem_map.mp hp
      cases he
      exact ⟨_, by simp [evalAtoms, regsWithFacts_sound hf hv hr],
        fun ro mc => eval_un production ro fn _ hs _ _ mc⟩
  | [x, y] =>
    simp only [planWithFacts, List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · exact narrowCmpPlans_sound hf hv hp
    · exact narrowBitPlans_sound hf hv hp
    cases hs : (binSpecs production).lookup fn with
    | none => simp [hs] at hp
    | some sh' =>
      rw [hs] at hp
      obtain ⟨ra, hra, hr⟩ := List.mem_flatMap.mp hp
      obtain ⟨rb, hrb, he⟩ := List.mem_map.mp hr
      cases he
      exact ⟨_, by simp [evalAtoms, regsWithFacts_sound hf hv hra, regsWithFacts_sound hf hv hrb],
        fun ro mc => eval_bin production ro fn _ hs _ _ mc⟩
  | [] => simp [planWithFacts] at hp
  | _ :: _ :: _ :: _ => simp [planWithFacts] at hp

/-- Every accepted scalar node simulates one source step with a finite local IR slice. -/
theorem checkScalarWith_sound (production : Bool) : RuleSound (checkScalarWith production) := by
  intro ctx n h
  simp only [checkScalarWith, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  next dst fn args body j hcode hsucc =>
    split at h
    next s f sh a b hn hfc hplan =>
      split at h
      next blk hblkc =>
        simp only [sliceOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdecl, hsafe⟩, hslice⟩, hloc⟩, hnd⟩, ha⟩, hb⟩, hbody⟩, hdepth⟩, hjps⟩,
          hjp⟩, hvars⟩ := h
        intro ks x ms ic cs hrel
        obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb', ⟨blk', hblk', hstmts⟩,
          hm, hh, hsp, hro, hv, hj⟩ := hrel
        subst ms
        rw [hc, hcode]
        refine ⟨?_, ?_⟩
        · intro y hstep
          cases hstep
        · intro code' env' k' mc' hstep
          obtain ⟨xs, hxs, hprim⟩ := plan_sound hv hplan
          have hdecl' : findDecl ctx.source fn = none := Option.isNone_iff_eq_none.mp hdecl
          cases hstep with
          | letCall heval => simp [evalRhs, hxs, hdecl', hprim] at heval
          | letVal heval =>
            rename_i val
            simp only [evalRhs, hxs, hdecl', hprim, RhsOut.val.injEq] at heval
            obtain ⟨rfl, rfl⟩ := heval
            have hff : f = ic.func := Option.some.inj (hfc.symm.trans hf)
            subst hff
            rw [← hb'] at hblkc
            have hbb : blk = blk' := Option.some.inj (hblkc.symm.trans hblk')
            subst hbb
            generalize slot (blk.stmts.toList.drop n.irLoc.stmtIdx) (sh.len - 1) = rd
              at hslice hnd ha hb hjp hvars
            generalize slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 0 = w1
              at hslice hnd ha hb hjp hvars
            generalize slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 1 = w2
              at hslice hnd ha hb hjp hvars
            generalize slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 2 = w3
              at hslice hnd ha hb hjp hvars
            generalize slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 3 = w4
              at hslice hnd ha hb hjp hvars
            have hlen := List.take_append_drop sh.len (blk.stmts.toList.drop n.irLoc.stmtIdx)
            rw [hslice] at hlen
            have hrest : ic.stmts = sh.stmts a b w1 w2 w3 w4 rd ++
                blk.stmts.toList.drop s.irLoc.stmtIdx := by
              rw [hstmts, ← hlen, hloc]
              simp [List.drop_drop]
            have halu := Shape.alu sh hsafe a b w1 w2 w3 w4 rd
            obtain ⟨st', hev⟩ := eval_exists (sh.stmts a b w1 w2 w3 w4 rd) ic.st halu
            have hseg := segs_of_eval ctx.target _ ic _ st' hrest halu hev
            have hch := chain_of_eval _ _ _ halu hev
            rw [Shape.writes_eq] at hch
            have hval := Shape.val sh hsafe a b w1 w2 w3 w4 rd ic.st st' hnd ha hb hev
            obtain ⟨hmem, hsptr, hrod⟩ := hch.fields
            refine ⟨j, by simp [hsucc], s, ks, _, cs, hn, StackSegs.of_segs hseg cs, ?_⟩
            refine ⟨body, env.bind dst (.scalar (sh.out (ic.st.vregs a) (ic.st.vregs b))), k, mc, rfl,
              hbody.symm, hdepth.move hk, hdepth.depth hd, ?_, ?_,
              ⟨blk, hblkc, rfl⟩, ?_, hh, ?_, ?_, ?_, ?_⟩
            · simpa [hloc, IRLoc.func?] using hf
            · simpa [hloc] using hb'
            · simpa [hmem] using hm
            · simpa [hsptr] using hsp
            · simpa [hrod] using hro
            · intro p hp
              have hpv := hvars p hp
              by_cases he : p.1 = dst
              · simp only [he, ↓reduceIte, decide_eq_true_eq] at hpv
                refine ⟨.scalar (sh.out (ic.st.vregs a) (ic.st.vregs b)), by simp [MonoEnv.bind, he], ?_⟩
                rw [hpv]
                exact hval
              · simp only [he, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
                  List.all_eq_true] at hpv
                obtain ⟨v, hev', hmatch⟩ := hv p hpv.1
                exact ⟨v, by simpa [MonoEnv.bind, he] using hev',
                  hch.matches p.2 v (fun w hw => (avK_eq w p.2).symm.trans (hpv.2 w hw)) hmatch⟩
            · exact hch.jp hjp (jp_subset hjps hj)
      next => contradiction
    next => contradiction
  next => contradiction

/-- Accept both the original immediate templates and the production register templates. -/
def checkScalar (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkScalarWith false ctx n || checkScalarWith true ctx n

theorem checkScalar_sound : RuleSound checkScalar := by
  intro ctx n h
  simp only [checkScalar, Bool.or_eq_true] at h
  rcases h with h | h
  · exact checkScalarWith_sound false ctx n h
  · exact checkScalarWith_sound true ctx n h

end LeanSVM.Compiler.LowerScalar

namespace LeanSVM.Compiler.LowerWidenZeroStep

open LeanSVM.Compiler LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.LowerRegFacts LeanSVM.Compiler.LowerScalar
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.LowerCertificate LeanSVM.Compiler.LowerValue

/-- Widen only a certified masked operand, preserving the entire target cursor. -/
def checkWidenZeroStep (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .scalar && match n.srcCode, n.succs with
  | .letBind dst (.app fn [x]) body, [j] =>
    match ctx.cert.nodes[j]?, widenMask? fn with
    | some s, some m =>
      let facts := atLoc ctx.target (computeRegFacts ctx.target) n.irLoc
      decide (findDecl ctx.source fn = none) &&
      decide (s.irLoc = n.irLoc) && decide (s.srcCode = body) &&
      decide (s.callDepth? = n.callDepth?) && decide (s.kont = n.kont) && decide (s.jpMap = n.jpMap) &&
      (regsWithFacts facts n.varMap x).any fun r =>
        hasMask facts r m && s.varMap.all fun p =>
          if p.1 = dst then decide (p.2 = .reg r) else decide (p ∈ n.varMap)
    | _, _ => false
  | _, _ => false

/-- The continuation moves only across equal locations and equal continuation metadata. -/
theorem checkWidenZeroStep_sound_with {K : KontSpec} {P ctx n}
    (hmove : ∀ {s x ic k ks cs}, s.irLoc = n.irLoc → s.kont = n.kont →
      K ctx n x ic k ks cs → K ctx s x ic k ks cs)
    (h : checkWidenZeroStep ctx n = true) : NodeSimulationWith (withFacts K) P ctx n := by
  simp only [checkWidenZeroStep, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  next dst fn atom body j hcode hsucc =>
    split at h
    next s m hn hw =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨hdecl, hloc⟩, hbody⟩, hdepth⟩, hkont⟩, hjps⟩, hr⟩ := h
      obtain ⟨r, hr, hmask, hvars⟩ := by
        simpa only [List.any_eq_true, Bool.and_eq_true] using hr
      intro ks x ms ic cs hrel _
      obtain ⟨code, env, k, mc, hms, hc, ⟨hk, hfacts⟩, hd, hf, hb, ⟨blk, hblk, hstmts⟩,
        hm, hh, hsp, hro, hv, hj⟩ := hrel
      have hhere := cursor_atLoc (hfacts ic List.mem_cons_self) hf hb hblk hstmts
      have ha := regsWithFacts_sound hhere hv hr
      have hargs : evalAtoms env [atom] = some [.scalar (ic.st.vregs r)] := by
        simp [evalAtoms, ha]
      have hp := widen_zero_step_hasMask ctx.rodata mc _ r ic.st fn m hw hmask hhere
      subst ms
      rw [hc, hcode]
      constructor
      · intro y hs
        cases hs
      · intro code' env' k' mc' hs
        cases hs with
        | letCall heval => simp [evalRhs, hargs, hdecl, hp] at heval
        | letVal heval =>
          simp only [evalRhs, hargs, hdecl, hp, RhsOut.val.injEq] at heval
          obtain ⟨rfl, rfl⟩ := heval
          refine ⟨j, by simp [hsucc], s, ks, ic, cs, hn, StackSegs.of_segs (.refl _) cs, ?_⟩
          refine ⟨body, env.bind dst (.scalar (ic.st.vregs r)), k, mc, rfl, hbody.symm,
            ⟨hmove hloc hkont hk, hfacts⟩, ?_, hloc ▸ hf, hloc ▸ hb,
            ⟨blk, hblk, hloc ▸ hstmts⟩, hm, hh, hsp, hro, ?_, ?_⟩
          · simpa only [hdepth] using hd
          · intro p hp
            have hvp := List.all_eq_true.mp hvars p hp
            by_cases he : p.1 = dst
            · simp only [he, ↓reduceIte, decide_eq_true_eq] at hvp
              refine ⟨.scalar (ic.st.vregs r), by simp [MonoEnv.bind, he], ?_⟩
              rw [hvp]
              rfl
            · simp only [he, ↓reduceIte, decide_eq_true_eq] at hvp
              obtain ⟨v, hev, hmatch⟩ := hv p hvp
              exact ⟨v, by simpa [MonoEnv.bind, he] using hev, hmatch⟩
          · simpa only [hjps, MonoEnv.bind] using hj
    next => contradiction
  next => contradiction

theorem checkWidenZeroStep_sound {P ctx n} (h : checkWidenZeroStep ctx n = true) :
    NodeSimulationWith (withFacts PlainK) P ctx n :=
  checkWidenZeroStep_sound_with (fun hloc hkont hk => by simpa only [PlainK, hkont] using hk) h

end LeanSVM.Compiler.LowerWidenZeroStep

namespace LeanSVM.Compiler.LowerScalar

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.LowerCertificate LeanSVM.Compiler.LowerValue
open LeanSVM.Compiler.LowerRegFacts LeanSVM.Compiler.LowerWidenZeroStep

/-- Certified operands are enumerated so repeated constants select the emitted register. -/
def checkScalarFactsWith (production : Bool) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkWidenZeroStep ctx n || (n.rule == .scalar && match n.srcCode, n.succs with
  | .letBind dst (.app fn args) body, [j] =>
    match ctx.cert.nodes[j]?, n.irLoc.func? ctx.target with
    | some s, some f => match findBlock? f.blocks.toList n.irLoc.blockId with
      | some blk =>
        (planWithFacts production (atLoc ctx.target (computeRegFacts ctx.target) n.irLoc)
          n.varMap fn args).any fun (sh, a, b) => sliceOk ctx n s dst fn body sh a b blk
      | none => false
    | _, _ => false
  | _, _ => false)

def checkScalarFacts (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkScalarFactsWith false ctx n || checkScalarFactsWith true ctx n

/-- Every accepted scalar node simulates one source step with a finite local IR slice. -/
theorem checkScalarFactsWith_sound {P} (production : Bool) (ctx : LowerCtx) (n : LowerNode)
    (h : checkScalarFactsWith production ctx n = true) :
    NodeSimulationWith (withFacts PlainK) P ctx n := by
  obtain hz | h := Bool.or_eq_true_iff.mp h
  · exact checkWidenZeroStep_sound hz
  simp only [Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  next dst fn args body j hcode hsucc =>
    split at h
    next s f hn hfc =>
      split at h
      next blk hblkc =>
        obtain ⟨⟨sh, a, b⟩, hplan, h⟩ := List.any_eq_true.mp h
        simp only [sliceOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdecl, hsafe⟩, hslice⟩, hloc⟩, hnd⟩, ha⟩, hb⟩, hbody⟩, hdepth⟩, hjps⟩,
          hjp⟩, hvars⟩ := h
        intro ks x ms ic cs hrel _
        obtain ⟨code, env, k, mc, hms, hc, ⟨hk, hfacts⟩, hd, hf, hb', ⟨blk', hblk', hstmts⟩,
          hm, hh, hsp, hro, hv, hj⟩ := hrel
        have hhere := cursor_atLoc (hfacts ic List.mem_cons_self) hf hb' hblk' hstmts
        subst ms
        rw [hc, hcode]
        refine ⟨?_, ?_⟩
        · intro y hstep
          cases hstep
        · intro code' env' k' mc' hstep
          obtain ⟨xs, hxs, hprim⟩ := planWithFacts_sound hhere hv hplan
          have hdecl' : findDecl ctx.source fn = none := Option.isNone_iff_eq_none.mp hdecl
          cases hstep with
          | letCall heval => simp [evalRhs, hxs, hdecl', hprim] at heval
          | letVal heval =>
            rename_i val
            simp only [evalRhs, hxs, hdecl', hprim, RhsOut.val.injEq] at heval
            obtain ⟨rfl, rfl⟩ := heval
            have hff : f = ic.func := Option.some.inj (hfc.symm.trans hf)
            subst hff
            rw [← hb'] at hblkc
            have hbb : blk = blk' := Option.some.inj (hblkc.symm.trans hblk')
            subst hbb
            generalize slot (blk.stmts.toList.drop n.irLoc.stmtIdx) (sh.len - 1) = rd
              at hslice hnd ha hb hjp hvars
            generalize slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 0 = w1
              at hslice hnd ha hb hjp hvars
            generalize slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 1 = w2
              at hslice hnd ha hb hjp hvars
            generalize slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 2 = w3
              at hslice hnd ha hb hjp hvars
            generalize slot (blk.stmts.toList.drop n.irLoc.stmtIdx) 3 = w4
              at hslice hnd ha hb hjp hvars
            have hlen := List.take_append_drop sh.len (blk.stmts.toList.drop n.irLoc.stmtIdx)
            rw [hslice] at hlen
            have hrest : ic.stmts = sh.stmts a b w1 w2 w3 w4 rd ++
                blk.stmts.toList.drop s.irLoc.stmtIdx := by
              rw [hstmts, ← hlen, hloc]
              simp [List.drop_drop]
            have halu := Shape.alu sh hsafe a b w1 w2 w3 w4 rd
            obtain ⟨st', hev⟩ := eval_exists (sh.stmts a b w1 w2 w3 w4 rd) ic.st halu
            have hseg := segs_of_eval ctx.target _ ic _ st' hrest halu hev
            have hch := chain_of_eval _ _ _ halu hev
            rw [Shape.writes_eq] at hch
            have hval := Shape.val sh hsafe a b w1 w2 w3 w4 rd ic.st st' hnd ha hb hev
            obtain ⟨hmem, hsptr, hrod⟩ := hch.fields
            refine ⟨j, by simp [hsucc], s, ks, _, cs, hn, StackSegs.of_segs hseg cs, ?_⟩
            refine ⟨body, env.bind dst (.scalar (sh.out (ic.st.vregs a) (ic.st.vregs b))), k, mc, rfl,
              hbody.symm, ?_, hdepth.depth hd, ?_, ?_,
              ⟨blk, hblkc, rfl⟩, ?_, hh, ?_, ?_, ?_, ?_⟩
            · constructor
              · exact hdepth.move hk
              · exact StackSegs_preserves_facts (compute_checked ctx.target)
                  (StackSegs.of_segs hseg cs) hfacts
            · simpa [hloc, IRLoc.func?] using hf
            · simpa [hloc] using hb'
            · simpa [hmem] using hm
            · simpa [hsptr] using hsp
            · simpa [hrod] using hro
            · intro p hp
              have hpv := hvars p hp
              by_cases he : p.1 = dst
              · simp only [he, ↓reduceIte, decide_eq_true_eq] at hpv
                refine ⟨.scalar (sh.out (ic.st.vregs a) (ic.st.vregs b)), by simp [MonoEnv.bind, he], ?_⟩
                rw [hpv]
                exact hval
              · simp only [he, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
                  List.all_eq_true] at hpv
                obtain ⟨v, hev', hmatch⟩ := hv p hpv.1
                exact ⟨v, by simpa [MonoEnv.bind, he] using hev',
                  hch.matches p.2 v (fun w hw => (avK_eq w p.2).symm.trans (hpv.2 w hw)) hmatch⟩
            · exact hch.jp hjp (jp_subset hjps hj)
      next => contradiction
    next => contradiction
  next => contradiction

theorem checkScalarFacts_sound {P} (ctx : LowerCtx) (n : LowerNode)
    (h : checkScalarFacts ctx n = true) :
    NodeSimulationWith (withFacts PlainK) P ctx n := by
  obtain h | h := Bool.or_eq_true_iff.mp h
  · exact checkScalarFactsWith_sound false ctx n h
  · exact checkScalarFactsWith_sound true ctx n h

/-! ## Non-vacuity and rejection witnesses -/

def scalarNode (fn : Lean.Name) : LowerNode :=
  { id := 0, srcCode := .letBind 3 (.app fn [.var 1, .var 2]) (.ret 3), irLoc := ⟨none, 0, 0⟩
    varMap := [(1, .reg 1), (2, .reg 2)], jpMap := [], callDepth? := some 0, rule := .scalar
    succs := [1] }

def scalarSucc (len : Nat) (rd : VReg) : LowerNode :=
  { id := 1, srcCode := .ret 3, irLoc := ⟨none, 0, len⟩
    varMap := [(3, .reg rd), (1, .reg 1), (2, .reg 2)], jpMap := [], callDepth? := some 0
    rule := .ret, succs := [] }

def scalarCtx (fn : Lean.Name) (stmts : Array Stmt) (len : Nat) (rd : VReg) : LowerCtx :=
  { source := witnessSource, rodata := []
    target := { entry := { name := "scalar", params := #[0], blocks := #[
      { id := 0, stmts := stmts, term := .ret 2 }] }, rodata := ByteArray.empty }
    cert := { nodes := #[scalarNode fn, scalarSucc len rd], entry := 0, helpers := #[] } }

def addStmts : Array Stmt := #[.binOp .add64 3 1 2, .binImm .and64 4 3 255]

/-- Positive witness: `UInt8.add` lowered as `add64` then `and64 0xFF` is accepted. -/
theorem u8_add_ok : checkScalar (scalarCtx (wn "UInt8" "add") addStmts 2 4)
    (scalarNode (wn "UInt8" "add")) = true := by
  decide

theorem u8_add_simulation :
    NodeSimulation (scalarCtx (wn "UInt8" "add") addStmts 2 4) (scalarNode (wn "UInt8" "add")) :=
  checkScalar_sound _ _ u8_add_ok

/-- Both sides compute `255 + 1 = 0`: the source primitive and the accepted IR slice. -/
theorem u8_add_source_eval (mc : MonoMach) :
    evalPrim [] (wn "UInt8" "add") [.scalar 255, .scalar 1] mc = .val (.scalar 0) mc := rfl

def addInit : IRState :=
  { vregs := fun r => if r = 1 then 255 else if r = 2 then 1 else 0, mem := fun _ => 0
    stackPtr := 0, rodataBase := 0, rodataBytes := ByteArray.empty }

theorem u8_add_ir_eval :
    (evalIRStmts addStmts.toList addInit).map (·.vregs 4) = some 0 := rfl

/-- Rejection 1: the width mask is missing. -/
theorem missing_mask_rejected :
    checkScalar (scalarCtx (wn "UInt8" "add") #[.binOp .add64 4 1 2] 1 4)
      (scalarNode (wn "UInt8" "add")) = false := by decide

/-- Rejection 2: `UInt8.shiftLeft` masks the shift count with `63` instead of `7`. -/
theorem wrong_shift_mask_rejected :
    checkScalar (scalarCtx (wn "UInt8" "shiftLeft")
      #[.binImm .and64 3 2 63, .binOp .lsh64 4 1 3, .binImm .and64 5 4 255] 3 5)
      (scalarNode (wn "UInt8" "shiftLeft")) = false := by decide

/-- The correctly masked `UInt8.shiftLeft` is accepted. -/
theorem u8_shl_ok :
    checkScalar (scalarCtx (wn "UInt8" "shiftLeft")
      #[.binImm .and64 3 2 7, .binOp .lsh64 4 1 3, .binImm .and64 5 4 255] 3 5)
      (scalarNode (wn "UInt8" "shiftLeft")) = true := by decide

/-- `0xFFFFFFFF` as an `Int32` immediate is `-1`, a no-op `and64` mask: rejected for `UInt32`. -/
theorem u32_and64_mask_rejected :
    checkScalar (scalarCtx (wn "UInt32" "add") #[.binOp .add64 3 1 2, .binImm .and64 4 3 0xFFFFFFFF]
      2 4) (scalarNode (wn "UInt32" "add")) = false := by decide

theorem u32_add_ok :
    checkScalar (scalarCtx (wn "UInt32" "add") #[.binOp .add64 3 1 2, .binImm .and32 4 3 (-1)]
      2 4) (scalarNode (wn "UInt32" "add")) = true := by decide

/-- A temporary that clobbers a live operand register is rejected. -/
theorem clobber_rejected :
    checkScalar (scalarCtx (wn "UInt8" "add") #[.binOp .add64 1 1 2, .binImm .and64 4 1 255] 2 4)
      (scalarNode (wn "UInt8" "add")) = false := by decide

/-! ## Production template regressions

These arrays transcribe the register-input branches of `Lower.tryLowerPrimitive` and its
`lowerBinScalar` and `lowerMaskedShift` helpers. They deliberately do not use `Shape.stmts`.
-/

def productionAdd8 : Array Stmt :=
  #[.binOp .add64 3 1 2, .constImm 4 255, .binOp .and64 5 3 4]

def productionShl8 : Array Stmt :=
  #[.constImm 3 7, .binOp .and64 4 2 3, .binOp .lsh64 5 1 4,
    .constImm 6 255, .binOp .and64 7 5 6]

theorem production_u8_add_ok :
    checkScalar (scalarCtx (wn "UInt8" "add") productionAdd8 3 5)
      (scalarNode (wn "UInt8" "add")) = true := by decide

theorem production_u32_add_ok :
    checkScalar (scalarCtx (wn "UInt32" "add") #[.binOp .add32 3 1 2] 1 3)
      (scalarNode (wn "UInt32" "add")) = true := by decide

theorem production_u64_shl_ok :
    checkScalar (scalarCtx (wn "UInt64" "shiftLeft") #[.binOp .lsh64 3 1 2] 1 3)
      (scalarNode (wn "UInt64" "shiftLeft")) = true := by decide

theorem production_u8_shl_ok :
    checkScalar (scalarCtx (wn "UInt8" "shiftLeft") productionShl8 5 7)
      (scalarNode (wn "UInt8" "shiftLeft")) = true := by decide

def unaryNode (fn : Lean.Name) : LowerNode :=
  { scalarNode fn with srcCode := .letBind 3 (.app fn [.var 1]) (.ret 3) }

def unaryCtx (fn : Lean.Name) (stmts : Array Stmt) : LowerCtx :=
  { scalarCtx fn stmts stmts.size (slot stmts.toList (stmts.size - 1)) with
    cert := { nodes := #[unaryNode fn, scalarSucc stmts.size (slot stmts.toList (stmts.size - 1))]
              entry := 0, helpers := #[] } }

theorem production_u64_to_u32_ok :
    checkScalar (unaryCtx (wn "UInt64" "toUInt32")
      #[.constImm 3 0xFFFFFFFF, .binOp .and64 4 1 3])
      (unaryNode (wn "UInt64" "toUInt32")) = true := by decide

def productionBinaryWitnesses : List (Lean.Name × Array Stmt) :=
  [(wn "UInt64" "shiftLeft", #[.binOp .lsh64 3 1 2]),
   (wn "UInt64" "shiftRight", #[.binOp .rsh64 3 1 2]),
   (wn "UInt32" "add", #[.binOp .add32 3 1 2]),
   (wn "UInt32" "sub", #[.binOp .sub32 3 1 2]),
   (wn "UInt32" "mul", #[.binOp .mul32 3 1 2]),
   (wn "UInt32" "land", #[.binOp .and32 3 1 2]),
   (wn "UInt32" "lor", #[.binOp .or32 3 1 2]),
   (wn "UInt32" "xor", #[.binOp .xor32 3 1 2]),
   (wn "UInt32" "shiftLeft", #[.binOp .lsh32 3 1 2]),
   (wn "UInt32" "shiftRight", #[.binOp .rsh32 3 1 2]),
   (wn "UInt8" "add", productionAdd8),
   (wn "UInt8" "sub",
    #[.binOp .sub64 3 1 2, .constImm 4 255, .binOp .and64 5 3 4]),
   (wn "UInt8" "mul",
    #[.binOp .mul64 3 1 2, .constImm 4 255, .binOp .and64 5 3 4]),
   (wn "UInt8" "shiftLeft", productionShl8),
   (wn "UInt8" "shiftRight",
    #[.constImm 3 7, .binOp .and64 4 2 3, .constImm 5 255,
      .binOp .and64 6 1 5, .binOp .rsh64 7 6 4]),
   (wn "UInt16" "add",
    #[.binOp .add64 3 1 2, .constImm 4 65535, .binOp .and64 5 3 4]),
   (wn "UInt16" "sub",
    #[.binOp .sub64 3 1 2, .constImm 4 65535, .binOp .and64 5 3 4]),
   (wn "UInt16" "mul",
    #[.binOp .mul64 3 1 2, .constImm 4 65535, .binOp .and64 5 3 4]),
   (wn "UInt16" "shiftLeft",
    #[.constImm 3 15, .binOp .and64 4 2 3, .binOp .lsh64 5 1 4,
      .constImm 6 65535, .binOp .and64 7 5 6]),
   (wn "UInt16" "shiftRight",
    #[.constImm 3 15, .binOp .and64 4 2 3, .constImm 5 65535,
      .binOp .and64 6 1 5, .binOp .rsh64 7 6 4])]

def productionUnaryWitnesses : List (Lean.Name × Array Stmt) :=
  [(wn "UInt64" "toUInt32", #[.constImm 3 0xFFFFFFFF, .binOp .and64 4 1 3]),
   (wn "UInt64" "toUInt16", #[.constImm 3 65535, .binOp .and64 4 1 3]),
   (wn "UInt32" "toUInt16", #[.constImm 3 65535, .binOp .and64 4 1 3]),
   (wn "UInt64" "toUInt8", #[.constImm 3 255, .binOp .and64 4 1 3]),
   (wn "UInt32" "toUInt8", #[.constImm 3 255, .binOp .and64 4 1 3]),
   (wn "UInt16" "toUInt8", #[.constImm 3 255, .binOp .and64 4 1 3])]

/-- All twenty binary production cases pass the full checker. -/
theorem production_binary_ok : ∀ w ∈ productionBinaryWitnesses,
    checkScalar (scalarCtx w.1 w.2 w.2.size (slot w.2.toList (w.2.size - 1)))
      (scalarNode w.1) = true := by
  simp only [productionBinaryWitnesses, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true]
  and_intros
  all_goals decide

/-- All six narrowing production cases pass with a `UInt64` constant mask. -/
theorem production_unary_ok : ∀ w ∈ productionUnaryWitnesses,
    checkScalar (unaryCtx w.1 w.2) (unaryNode w.1) = true := by
  simp only [productionUnaryWitnesses, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true]
  and_intros
  all_goals decide

theorem production_binary_simulation (w : Lean.Name × Array Stmt) (hw : w ∈ productionBinaryWitnesses) :
    NodeSimulation (scalarCtx w.1 w.2 w.2.size (slot w.2.toList (w.2.size - 1))) (scalarNode w.1) :=
  checkScalar_sound _ _ (production_binary_ok w hw)

theorem production_unary_simulation (w : Lean.Name × Array Stmt) (hw : w ∈ productionUnaryWitnesses) :
    NodeSimulation (unaryCtx w.1 w.2) (unaryNode w.1) :=
  checkScalar_sound _ _ (production_unary_ok w hw)

/-- A production constant register cannot clobber an input. -/
theorem production_const_clobber_rejected :
    checkScalar (scalarCtx (wn "UInt8" "add")
      #[.binOp .add64 3 1 2, .constImm 1 255, .binOp .and64 5 3 1] 3 5)
      (scalarNode (wn "UInt8" "add")) = false := by decide

/-- Even a semantically usable repeated temporary must satisfy the original distinctness check. -/
theorem production_duplicate_write_rejected :
    checkScalar (scalarCtx (wn "UInt8" "add")
      #[.binOp .add64 3 1 2, .constImm 4 255, .binOp .and64 3 3 4] 3 3)
      (scalarNode (wn "UInt8" "add")) = false := by decide

/-- The 32-bit mask must be zero-extended, rather than the 64-bit word obtained from `-1`. -/
theorem production_sign_extended_mask_rejected :
    checkScalar (unaryCtx (wn "UInt64" "toUInt32")
      #[.constImm 3 0xFFFFFFFFFFFFFFFF, .binOp .and64 4 1 3])
      (unaryNode (wn "UInt64" "toUInt32")) = false := by decide

theorem production_wrong_shift_mask_rejected :
    checkScalar (scalarCtx (wn "UInt8" "shiftLeft")
      #[.constImm 3 63, .binOp .and64 4 2 3, .binOp .lsh64 5 1 4,
        .constImm 6 255, .binOp .and64 7 5 6] 5 7)
      (scalarNode (wn "UInt8" "shiftLeft")) = false := by decide

def scalarFactsNode (fn : Lean.Name) (start : Nat) : LowerNode :=
  { scalarNode fn with irLoc := { (scalarNode fn).irLoc with stmtIdx := start } }

def scalarFactsCtx (fn : Lean.Name) (stmts : Array Stmt) (start len : Nat) (rd : VReg) : LowerCtx :=
  { source := witnessSource, rodata := []
    target := { entry := { name := "scalar", params := #[0], blocks := #[
      { id := 0, stmts := stmts, term := .ret 2 }] }, rodata := ByteArray.empty }
    cert := { nodes := #[scalarFactsNode fn start, scalarSucc (start + len) rd], entry := 0, helpers := #[] } }

/-- Direct unmasked `UInt8.land` is accepted when preceding block statements establish `0xff` masks. -/
theorem narrowBit_u8_land_masked_ok :
    checkScalarFacts
      (scalarFactsCtx (wn "UInt8" "land")
        #[.load .b1 1 0 0, .constImm 2 32, .binOp .and64 3 1 2] 2 1 3)
      (scalarFactsNode (wn "UInt8" "land") 2) = true := by decide

/-- Changing `.load .b1` to `.load .b8` removes the `0xff` mask and rejects unmasked `UInt8.land`. -/
theorem narrowBit_u8_land_unmasked_rejected :
    checkScalarFacts
      (scalarFactsCtx (wn "UInt8" "land")
        #[.load .b8 1 0 0, .constImm 2 32, .binOp .and64 3 1 2] 2 1 3)
      (scalarFactsNode (wn "UInt8" "land") 2) = false := by decide

/-- 32-bit ALU operations emit a `0xffffffff` mask fact on their destination register. -/
theorem alu32_transfer_mask_ok :
    hasMask (transferStmt [] (.binOp .add32 5 1 2)) 5 0xffffffff = true ∧
    hasMask (transferStmt [.masked 1 0xff, .masked 2 0xff] (.binOp .or64 6 1 2)) 6 0xff = true ∧
    hasMask (transferStmt [.masked 1 0xff] (.binOp .or64 6 1 2)) 6 0xff = false := by decide

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerScalar."

end LeanSVM.Compiler.LowerScalar

#print axioms LeanSVM.Compiler.LowerScalar.regOfWithFacts_sound
#print axioms LeanSVM.Compiler.LowerScalar.checkScalarFacts_sound

#print axioms LeanSVM.Compiler.LowerScalar.narrowCmpPlans_sound
#print axioms LeanSVM.Compiler.LowerScalar.narrowBitPlans_sound

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerWidenZeroStep."
#print axioms LeanSVM.Compiler.LowerWidenZeroStep.checkWidenZeroStep_sound
