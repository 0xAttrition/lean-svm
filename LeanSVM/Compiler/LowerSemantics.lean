/-
  LeanSVM.Compiler.LowerSemantics
  Step 4 of the atomic compiler-verification interface (`aeyakovenko/lean-svm#69`):
  deterministic small-step operational semantics of the standalone LCNF Mono source AST
  (`LowerSource`), whole-program halting `MonoHalts`, and the refinement statement `LowerRefines`
  against `IRHalts` / `ObsEq` (`LowerObservation`).

  This file is independent of `Lower.lean` (no `lowerCode` in sight), it only borrows the pure
  helper functions `rodataLoadVal` / `loadBytes` / `storeBytes` so that rodata and memory reads
  agree bit-for-bit with the IR semantics.
  Modeling conventions (documented, not hidden):
  * `MonoVal.scalar` is a 64-bit word holding a `UInt8/16/32/64` or `Bool` (always kept
    zero-extended, so a `UIntN` value is `< 2^N`). `MonoVal.nat` is an exact mathematical `Nat`
    (no `2^64` wrap): `Nat.*` ops are exact (`Nat.sub` saturates, `n / 0 = 0`, `n % 0 = n`) and
    only `UIntN.ofNat` / `Nat.toUIntN` truncate, modulo `2^N`.
  * `UInt8/16/32/64` arithmetic, bitwise ops, comparisons, shifts (shift count masked by
    `N - 1`, like Lean) and conversions mirror the exact modular width semantics proven in
    `LowerProofs` (`lowerBinScalar_lean_widths_exact`, `lowerMaskedShift_lean_widths_exact`).
  * Join points are lexically scoped closures (`MonoJp`): a jump runs the join body in the
    environment captured at its definition, extended with the parameters.
  * The immutable rodata tables are a semantic parameter `MonoRodata` (table id ↦ little-endian
    serialized elements). `rodataGetU* tbl idx` takes the table id as a scalar and reads through
    `rodataLoadVal`, so an out-of-bounds index is `0` and mutable memory is never consulted.
  * `rawLoadU* / rawStoreU* / rawStackAlloc` return the `SvmStep.ok` shape `.ctor 0 [res, .erased]`
    (the trailing `SvmState` argument is optional), `rawStackAlloc` threads the stack pointer.
  * The entry result follows `SolanaM`/`SvmStep`: `.ctor 0 _` ↦ `0`, `.ctor 1 (code :: _)` ↦ `code`
    (`0` and a missing/erased code become `Err.customBase`), a scalar ↦ itself, `erased` ↦ `0`.
  * `Prod.mk` uses the reserved `pairTag`: its scalar first field is returned unchanged.
    `SolanaM.runEntry` has already normalized an error zero before constructing this pair.
  * Anything else that is not a declaration of the program traps. `externCall sym` runs the host
    syscall `CompileProofs.solanaSyscallSem` on up to 5 scalar arguments (missing ones are `0`).
-/
import LeanSVM.Compiler.LowerObservation
import LeanSVM.Compiler.LowerSource

namespace LeanSVM.Compiler.LowerSemantics

open LeanSVM
open LeanSVM.SBPF
open LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerSource

/-! ## 1. Runtime values, environments, continuations, states -/

/-- Runtime source values. -/
inductive MonoVal where
  | scalar (v : UInt64)
  | nat (n : Nat)
  | ctor (tag : Nat) (fields : List MonoVal)
  | erased
  deriving Inhabited

/-- Lexical join-point closure: parameters, body, and the variable / join-point environments
    captured at the definition site. -/
structure MonoJp where
  params : List MonoVar
  body   : MonoCode
  vars   : MonoVar → Option MonoVal
  jps    : List (MonoVar × MonoJp)

/-- Variable environment and (lexically captured) join-point environment (innermost first). -/
structure MonoEnv where
  vars : MonoVar → Option MonoVal
  jps  : List (MonoVar × MonoJp)

def MonoEnv.empty : MonoEnv := ⟨fun _ => none, []⟩

def MonoEnv.bind (e : MonoEnv) (v : MonoVar) (x : MonoVal) : MonoEnv :=
  { e with vars := fun w => if w = v then some x else e.vars w }

/-- Define join point `j`, capturing the current variables and join points. -/
def MonoEnv.bindJp (e : MonoEnv) (j : MonoVar) (ps : List MonoVar) (b : MonoCode) : MonoEnv :=
  { e with jps := (j, ⟨ps, b, e.vars, e.jps⟩) :: e.jps }

def MonoEnv.findJp (e : MonoEnv) (j : MonoVar) : Option MonoJp :=
  (e.jps.find? (fun p => p.1 == j)).map (·.2)

/-- Bind parameters to values pairwise, `none` on arity mismatch. -/
def bindAll (e : MonoEnv) : List MonoVar → List MonoVal → Option MonoEnv
  | [], [] => some e
  | p :: ps, x :: xs => bindAll (e.bind p x) ps xs
  | _, _ => none

/-- Immutable rodata tables: table id (the scalar passed as `tbl`) ↦ serialized elements. -/
abbrev MonoRodata := List (UInt64 × ByteArray)

/-- Mutable machine registers: memory, host metadata, and the stack pointer. -/
structure MonoMach where
  mem  : UInt64 → UInt8
  host : SvmMeta
  sp   : UInt64

/-- Continuation frames: a pending `letBind dst (app f ..) body` awaiting the callee's result. -/
inductive MonoFrame where
  | call (dst : MonoVar) (body : MonoCode) (env : MonoEnv)

abbrev MonoKont := List MonoFrame

/-- Machine states: memory, host metadata and stack pointer are threaded through `running`. -/
inductive MonoState where
  | running (code : MonoCode) (env : MonoEnv) (k : MonoKont) (mc : MonoMach)
  | halted (out : Output)
  | trapped

/-! ## 2. Pure evaluation helpers -/

def litVal : MonoLit → MonoVal
  | .nat n => .nat n
  | .uint8 v => .scalar v.toUInt64
  | .uint16 v => .scalar v.toUInt64
  | .uint32 v => .scalar v.toUInt64
  | .uint64 v => .scalar v
  | .bool b => .scalar (if b then 1 else 0)
  | .unit => .erased

def evalAtom (e : MonoEnv) : MonoAtom → Option MonoVal
  | .var v => e.vars v
  | .lit l => some (litVal l)
  | .erased => some .erased

def evalAtoms (e : MonoEnv) : List MonoAtom → Option (List MonoVal)
  | [] => some []
  | a :: as => do
    let x ← evalAtom e a
    let xs ← evalAtoms e as
    pure (x :: xs)

def boolW (b : Bool) : UInt64 := if b then 1 else 0

/-- Constant `Name`s `Prefix.suffix`. -/
def wn (p s : String) : Lean.Name := Lean.Name.mkStr (Lean.Name.mkStr .anonymous p) s

/-- Fixed-width integer types: (type name, value mask, shift-count mask, bit width). -/
def widths : List (String × UInt64 × UInt64 × Nat) :=
  [("UInt8", 0xFF, 7, 8), ("UInt16", 0xFFFF, 15, 16),
   ("UInt32", 0xFFFFFFFF, 31, 32), ("UInt64", 0xFFFFFFFFFFFFFFFF, 63, 64)]

/-- Binary `UIntN` operations on zero-extended words: exact modular `N`-bit semantics
    (`x / 0 = 0`, `x % 0 = x`, shifts use the count modulo `N`). -/
def widthBin (t : String) (M S : UInt64) : List (Lean.Name × (UInt64 → UInt64 → UInt64)) :=
  [ (wn t "add", fun a b => (a + b) &&& M), (wn t "sub", fun a b => (a - b) &&& M),
    (wn t "mul", fun a b => (a * b) &&& M),
    (wn t "div", fun a b => (a &&& M) / (b &&& M)), (wn t "mod", fun a b => (a &&& M) % (b &&& M)),
    (wn t "land", fun a b => a &&& b &&& M), (wn t "lor", fun a b => (a ||| b) &&& M),
    (wn t "xor", fun a b => (a ^^^ b) &&& M),
    (wn t "shiftLeft", fun a b => ((a &&& M) <<< (b &&& S)) &&& M),
    (wn t "shiftRight", fun a b => (a &&& M) >>> (b &&& S)),
    (wn t "decEq", fun a b => boolW ((a &&& M) == (b &&& M))),
    (wn t "decLt", fun a b => boolW (decide ((a &&& M) < (b &&& M)))),
    (wn t "decLe", fun a b => boolW (decide ((a &&& M) ≤ (b &&& M)))),
    (wn t "beq", fun a b => boolW ((a &&& M) == (b &&& M))),
    (wn t "lt", fun a b => boolW (decide ((a &&& M) < (b &&& M)))),
    (wn t "le", fun a b => boolW (decide ((a &&& M) ≤ (b &&& M)))),
    (wn t "eq", fun a b => boolW ((a &&& M) == (b &&& M))) ]

/-- `Bool` binary ops on `0/1` words (`and`/`or`/`xor`/`beq`/`decEq`). -/
def boolBinOps : List (Lean.Name × (UInt64 → UInt64 → UInt64)) :=
  [ (wn "Bool" "and", fun a b => a &&& b &&& 1), (wn "Bool" "or", fun a b => (a ||| b) &&& 1),
    (wn "Bool" "xor", fun a b => (a ^^^ b) &&& 1),
    (wn "Bool" "beq", fun a b => boolW ((a &&& 1) == (b &&& 1))),
    (wn "Bool" "decEq", fun a b => boolW ((a &&& 1) == (b &&& 1))) ]

def scalarBinOps : List (Lean.Name × (UInt64 → UInt64 → UInt64)) :=
  boolBinOps ++ widths.flatMap (fun w => widthBin w.1 w.2.1 w.2.2.1)

/-- Unary scalar-to-scalar ops: complement and all narrowing / widening conversions. -/
def scalarUnOps : List (Lean.Name × (UInt64 → UInt64)) :=
  (wn "Bool" "not", fun a => (a &&& 1) ^^^ 1) ::
  widths.flatMap (fun w => (wn w.1 "complement", fun a => (~~~a) &&& w.2.1) ::
    widths.filterMap (fun t =>
      if t.1 == w.1 then none else some (wn w.1 s!"to{t.1}", fun a => a &&& w.2.1 &&& t.2.1)))

/-- `Nat` binary ops on exact naturals. -/
def natBinOps : List (Lean.Name × (Nat → Nat → MonoVal)) :=
  [ (wn "Nat" "add", fun a b => .nat (a + b)), (wn "Nat" "mul", fun a b => .nat (a * b)),
    (wn "Nat" "sub", fun a b => .nat (a - b)),
    (wn "Nat" "div", fun a b => .nat (a / b)), (wn "Nat" "mod", fun a b => .nat (a % b)),
    (wn "Nat" "beq", fun a b => .scalar (boolW (a == b))),
    (wn "Nat" "ble", fun a b => .scalar (boolW (decide (a ≤ b)))),
    (wn "Nat" "blt", fun a b => .scalar (boolW (decide (a < b)))),
    (wn "Nat" "decEq", fun a b => .scalar (boolW (a == b))),
    (wn "Nat" "decLt", fun a b => .scalar (boolW (decide (a < b)))),
    (wn "Nat" "decLe", fun a b => .scalar (boolW (decide (a ≤ b)))) ]

/-- `Nat`-argument unary ops: `Nat.succ` and `UIntN.ofNat` / `Nat.toUIntN` (modulo `2^N`). -/
def natUnOps : List (Lean.Name × (Nat → MonoVal)) :=
  (wn "Nat" "succ", fun a => .nat (a + 1)) ::
  widths.flatMap (fun w =>
    [(wn w.1 "ofNat", fun n => .scalar (UInt64.ofNat (n % 2 ^ w.2.2.2))),
     (wn w.1 "ofNatClamp", fun n => .scalar (UInt64.ofNat (min n (2 ^ w.2.2.2 - 1)))),
     (wn w.1 "ofNatTruncate", fun n => .scalar (UInt64.ofNat (min n (2 ^ w.2.2.2 - 1)))),
     (wn "Nat" s!"to{w.1}", fun n => .scalar (UInt64.ofNat (n % 2 ^ w.2.2.2)))])

/-- Scalar-argument ops producing an exact `Nat`: `UIntN.toNat`. -/
def scalarToNatOps : List (Lean.Name × UInt64) :=
  widths.map (fun w => (wn w.1 "toNat", w.2.1))

/-- Memory-access constants: `(name, size)` for loads and stores, and for rodata reads. -/
def loadOps : List (Lean.Name × MemSize) :=
  [(`LeanSVM.rawLoadU8, .b1), (`LeanSVM.rawLoadU16, .b2),
   (`LeanSVM.rawLoadU32, .b4), (`LeanSVM.rawLoadU64, .b8)]

def storeOps : List (Lean.Name × MemSize) :=
  [(`LeanSVM.rawStoreU8, .b1), (`LeanSVM.rawStoreU16, .b2),
   (`LeanSVM.rawStoreU32, .b4), (`LeanSVM.rawStoreU64, .b8)]

def rodataOps : List (Lean.Name × MemSize) :=
  [(`LeanSVM.rodataGetU8, .b1), (`LeanSVM.rodataGetU16, .b2),
   (`LeanSVM.rodataGetU32, .b4), (`LeanSVM.rodataGetU64, .b8)]

/-- Runtime arguments of an intrinsic: exactly `n`, optionally followed by the `SvmState` token. -/
def rtArgs (n : Nat) (xs : List MonoVal) : Option (List MonoVal) :=
  if xs.length = n ∨ xs.length = n + 1 then some (xs.take n) else none

/-- `SvmStep.ok res st` as a source value. -/
def okVal (res : MonoVal) : MonoVal := .ctor 0 [res, .erased]

/-- Immutable table lookup, bounds-checked by `rodataLoadVal` (`0` when out of bounds). -/
def rodataGet (ro : MonoRodata) (sz : MemSize) (tbl idx : UInt64) : Option UInt64 :=
  match ro.find? (fun t => t.1 == tbl) with
  | some (_, bytes) => some (rodataLoadVal bytes sz 0 (bytes.size / rodataStride sz) idx)
  | none => none

def findDecl (m : MonoProgram) (n : Lean.Name) : Option MonoDecl :=
  m.decls.find? (fun d => d.name == n)

/-- Outcome of evaluating a right-hand side. A call carries the callee body and its entry env. -/
inductive RhsOut where
  | val (v : MonoVal) (mc : MonoMach)
  | call (body : MonoCode) (env : MonoEnv)
  | trap

/-- Scalar-only argument list to the 5-tuple expected by syscalls (missing = `0`). -/
def sysArgs (xs : List MonoVal) : Option (UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
  match xs with
  | [] => some (0, 0, 0, 0, 0)
  | [.scalar a] => some (a, 0, 0, 0, 0)
  | [.scalar a, .scalar b] => some (a, b, 0, 0, 0)
  | [.scalar a, .scalar b, .scalar c] => some (a, b, c, 0, 0)
  | [.scalar a, .scalar b, .scalar c, .scalar d] => some (a, b, c, d, 0)
  | [.scalar a, .scalar b, .scalar c, .scalar d, .scalar e] => some (a, b, c, d, e)
  | _ => none

/-- Memory, stack-allocation and rodata primitives. -/
def evalMemPrim (ro : MonoRodata) (fn : Lean.Name) (xs : List MonoVal) (mc : MonoMach) : RhsOut :=
  match loadOps.lookup fn with
  | some sz =>
    match rtArgs 1 xs with
    | some [.scalar a] => .val (okVal (.scalar (loadBytes mc.mem a sz))) mc
    | _ => .trap
  | none =>
  match storeOps.lookup fn with
  | some sz =>
    match rtArgs 2 xs with
    | some [.scalar a, .scalar b] => .val (okVal .erased) { mc with mem := storeBytes mc.mem a sz b }
    | _ => .trap
  | none =>
  match rodataOps.lookup fn with
  | some sz =>
    match xs with
    | [.scalar t, .scalar i] =>
      match rodataGet ro sz t i with
      | some r => .val (.scalar r) mc
      | none => .trap
    | _ => .trap
  | none =>
  if fn == `LeanSVM.rawStackAlloc then
    match rtArgs 1 xs with
    | some [.scalar n] =>
      let next := mc.sp - ((n + 7) &&& 0xFFFFFFFFFFFFFFF8)
      .val (okVal (.scalar next)) { mc with sp := next, host := { mc.host with stackSp := next } }
    | _ => .trap
  else .trap

/-- Evaluate a primitive application (not a declaration of the program). -/
def evalPrim (ro : MonoRodata) (fn : Lean.Name) (xs : List MonoVal) (mc : MonoMach) : RhsOut :=
  match xs with
  | [.scalar a, .scalar b] =>
    match scalarBinOps.lookup fn with
    | some f => .val (.scalar (f a b)) mc
    | none => evalMemPrim ro fn xs mc
  | [.nat a, .nat b] =>
    match natBinOps.lookup fn with
    | some f => .val (f a b) mc
    | none => .trap
  | [.scalar a] =>
    match scalarUnOps.lookup fn with
    | some f => .val (.scalar (f a)) mc
    | none =>
      match scalarToNatOps.lookup fn with
      | some M => .val (.nat (a &&& M).toNat) mc
      | none => evalMemPrim ro fn xs mc
  | [.nat a] =>
    match natUnOps.lookup fn with
    | some f => .val (f a) mc
    | none => .trap
  | _ => evalMemPrim ro fn xs mc

def evalRhs (m : MonoProgram) (ro : MonoRodata) (e : MonoEnv) (mc : MonoMach) : MonoRhs → RhsOut
  | .atom a =>
    match evalAtom e a with
    | some x => .val x mc
    | none => .trap
  | .ctor tag args =>
    match evalAtoms e args with
    | some xs => .val (.ctor tag xs) mc
    | none => .trap
  | .proj idx src =>
    match e.vars src with
    | some (.ctor _ fs) =>
      match fs[idx]? with
      | some x => .val x mc
      | none => .trap
    | _ => .trap
  | .app fn args =>
    match evalAtoms e args with
    | none => .trap
    | some xs =>
      match findDecl m fn with
      | some d =>
        match bindAll MonoEnv.empty d.params xs with
        | some e' => .call d.body e'
        | none => .trap
      | none => evalPrim ro fn xs mc
  | .externCall sym args =>
    match evalAtoms e args with
    | none => .trap
    | some xs =>
      match sysArgs xs with
      | none => .trap
      | some t =>
        match solanaSyscallSem.call sym t mc.mem mc.host with
        | some (r, mem', host') => .val (.scalar r) { mc with mem := mem', host := host' }
        | none => .trap

/-- Select the `cases` alternative for a scrutinee value: (env with fields bound, body). -/
def selectAlt (e : MonoEnv) (alts : List (Nat × List MonoVar × MonoCode))
    (dflt : Option MonoCode) : MonoVal → Option (MonoEnv × MonoCode)
  | .scalar v =>
    match alts.find? (fun a => a.1 == v.toNat) with
    | some (_, ps, b) => (bindAll e ps []).map (·, b)
    | none => dflt.map (e, ·)
  | .nat n =>
    match alts.find? (fun a => a.1 == n) with
    | some (_, ps, b) => (bindAll e ps []).map (·, b)
    | none => dflt.map (e, ·)
  | .ctor tag fs =>
    match alts.find? (fun a => a.1 == tag) with
    | some (_, ps, b) => (bindAll e ps fs).map (·, b)
    | none => dflt.map (e, ·)
  | .erased => dflt.map (e, ·)

/-- Branch target of `cases s alts dflt` (none = trap). -/
def casesTarget (e : MonoEnv) (s : MonoVar) (alts : List (Nat × List MonoVar × MonoCode))
    (dflt : Option MonoCode) : Option (MonoEnv × MonoCode) :=
  match e.vars s with
  | some x => selectAlt e alts dflt x
  | none => none

/-- Target of `jmp j args` (none = trap): the join body and its captured env extended with the
    parameters (arguments are evaluated at the jump site). -/
def jmpTarget (e : MonoEnv) (j : MonoVar) (args : List MonoAtom) : Option (MonoEnv × MonoCode) :=
  match e.findJp j with
  | some jp =>
    match evalAtoms e args with
    | some xs => (bindAll ⟨jp.vars, jp.jps⟩ jp.params xs).map (·, jp.body)
    | none => none
  | none => none

/-- Exit code of an entry result, including the already-normalized `runEntry` pair. -/
def entryCode : MonoVal → Option UInt64
  | .scalar r => some r
  | .erased => some 0
  | .nat n => if n < 2 ^ 64 then some (UInt64.ofNat n) else none
  | .ctor 0 _ => some 0
  | .ctor 1 fs =>
    match fs.head? with
    | none => some Err.customBase
    | some .erased => some Err.customBase
    | some (.scalar c) => some (if c == 0 then Err.customBase else c)
    | some (.nat n) =>
      if n % 2 ^ 64 == 0 then some Err.customBase
      else if n < 2 ^ 64 then some (UInt64.ofNat n) else none
    | some _ => none
  | .ctor 2 (.scalar c :: _) => some c
  | .ctor _ _ => none

/-- Pair codes are raw words, including successful zero. No second normalization occurs. -/
theorem entryCode_pair (code : UInt64) (state : MonoVal) :
    entryCode (.ctor pairTag [.scalar code, state]) = some code := rfl

/-- `runEntry` normalizes only the error branch before the code reaches the pair ABI. -/
theorem entryCode_runEntry (m : SolanaM Unit) (s : SvmState) :
    entryCode (.ctor pairTag [.scalar (SolanaM.runEntry m s).1, .erased]) =
      some (match m s with
        | .ok _ _ => 0
        | .err code _ => if code == 0 then Err.customBase else code) := by
  cases h : m s with
  | ok value state => simp [SolanaM.runEntry, h, entryCode, pairTag]
  | err code state => simp [SolanaM.runEntry, h, entryCode, pairTag]

theorem entryCode_runEntry_success (s : SvmState) :
    entryCode (.ctor pairTag [.scalar (SolanaM.runEntry (fun st => .ok () st) s).1, .erased]) =
      some 0 := rfl

theorem entryCode_runEntry_nonzero (code : UInt64) (s : SvmState) (hne : code ≠ 0) :
    entryCode (.ctor pairTag [.scalar (SolanaM.runEntry (SolanaM.fail code) s).1, .erased]) =
      some code := by
  simp [SolanaM.runEntry, SolanaM.fail, hne, entryCode, pairTag]

theorem entryCode_runEntry_zero_error (s : SvmState) :
    entryCode (.ctor pairTag [.scalar (SolanaM.runEntry (SolanaM.fail 0) s).1, .erased]) =
      some Err.customBase := rfl

/-! ## 3. Small-step semantics -/

/-- Initial state: the entry declaration applied to the input pointer. -/
def MonoState.init (m : MonoProgram) (x : Input) : MonoState :=
  match findDecl m m.entry with
  | some d =>
    match bindAll MonoEnv.empty d.params [.scalar x.ptr] with
    | some e => .running d.body e [] ⟨x.initMem, x.hostState, x.initStackSp⟩
    | none => .trapped
  | none => .trapped

/-- Deterministic small-step relation, `ro` are the immutable rodata tables. -/
inductive MonoStep (m : MonoProgram) (ro : MonoRodata) : MonoState → MonoState → Prop where
  | letVal {v rhs body e k mc x mc'} :
      evalRhs m ro e mc rhs = .val x mc' →
      MonoStep m ro (.running (.letBind v rhs body) e k mc)
        (.running body (e.bind v x) k mc')
  | letCall {v rhs body e k mc cb e'} :
      evalRhs m ro e mc rhs = .call cb e' →
      MonoStep m ro (.running (.letBind v rhs body) e k mc)
        (.running cb e' (.call v body e :: k) mc)
  | letTrap {v rhs body e k mc} :
      evalRhs m ro e mc rhs = .trap →
      MonoStep m ro (.running (.letBind v rhs body) e k mc) .trapped
  | jpDef {j ps jb body e k mc} :
      MonoStep m ro (.running (.jp j ps jb body) e k mc)
        (.running body (e.bindJp j ps jb) k mc)
  | jmp {j args e k mc e' b} :
      jmpTarget e j args = some (e', b) →
      MonoStep m ro (.running (.jmp j args) e k mc) (.running b e' k mc)
  | jmpTrap {j args e k mc} :
      jmpTarget e j args = none →
      MonoStep m ro (.running (.jmp j args) e k mc) .trapped
  | casesTake {s alts dflt e k mc e' b} :
      casesTarget e s alts dflt = some (e', b) →
      MonoStep m ro (.running (.cases s alts dflt) e k mc) (.running b e' k mc)
  | casesTrap {s alts dflt e k mc} :
      casesTarget e s alts dflt = none →
      MonoStep m ro (.running (.cases s alts dflt) e k mc) .trapped
  | retTop {v e mc r} :
      (e.vars v).bind entryCode = some r →
      MonoStep m ro (.running (.ret v) e [] mc) (.halted ⟨r, mc.mem, mc.host⟩)
  | retTopBad {v e mc} :
      (e.vars v).bind entryCode = none →
      MonoStep m ro (.running (.ret v) e [] mc) .trapped
  | retFrame {v e dst body e0 k mc x} :
      e.vars v = some x →
      MonoStep m ro (.running (.ret v) e (.call dst body e0 :: k) mc)
        (.running body (e0.bind dst x) k mc)
  | retFrameBad {v e dst body e0 k mc} :
      e.vars v = none →
      MonoStep m ro (.running (.ret v) e (.call dst body e0 :: k) mc) .trapped
  | unreach {e k mc} :
      MonoStep m ro (.running .unreach e k mc) .trapped

/-- Reflexive-transitive closure of `MonoStep`. -/
inductive MonoStepStar (m : MonoProgram) (ro : MonoRodata) : MonoState → MonoState → Prop where
  | refl (s) : MonoStepStar m ro s s
  | step {a b c} : MonoStep m ro a b → MonoStepStar m ro b c → MonoStepStar m ro a c

/-- Whole-program halting of the source semantics. -/
def MonoHalts (m : MonoProgram) (ro : MonoRodata) (x : Input) (y : Output) : Prop :=
  MonoStepStar m ro (MonoState.init m x) (.halted y)

/-- Source-to-IR refinement: every halting source run is matched by an observationally equal
    halting IR run. -/
def LowerRefines (m : MonoProgram) (ro : MonoRodata) (p : Program) : Prop :=
  ∀ x y, MonoHalts m ro x y → ∃ z, IRHalts p x z ∧ ObsEq x y z

/-! ## 4. Determinism -/

theorem monoStep_deterministic {m : MonoProgram} {ro : MonoRodata} {s a b : MonoState}
    (h1 : MonoStep m ro s a) (h2 : MonoStep m ro s b) : a = b := by
  cases h1 with
  | letVal h =>
    cases h2 with
    | letVal h' =>
      cases h.symm.trans h'
      rfl
    | letCall h' => cases h.symm.trans h'
    | letTrap h' => cases h.symm.trans h'
  | letCall h =>
    cases h2 with
    | letVal h' => cases h.symm.trans h'
    | letCall h' =>
      cases h.symm.trans h'
      rfl
    | letTrap h' => cases h.symm.trans h'
  | letTrap h =>
    cases h2 with
    | letVal h' => cases h.symm.trans h'
    | letCall h' => cases h.symm.trans h'
    | letTrap _ => rfl
  | jpDef =>
    cases h2
    rfl
  | jmp h =>
    cases h2 with
    | jmp h' =>
      cases h.symm.trans h'
      rfl
    | jmpTrap h' => cases h.symm.trans h'
  | jmpTrap h =>
    cases h2 with
    | jmp h' => cases h.symm.trans h'
    | jmpTrap _ => rfl
  | casesTake h =>
    cases h2 with
    | casesTake h' =>
      cases h.symm.trans h'
      rfl
    | casesTrap h' => cases h.symm.trans h'
  | casesTrap h =>
    cases h2 with
    | casesTake h' => cases h.symm.trans h'
    | casesTrap _ => rfl
  | retTop h =>
    cases h2 with
    | retTop h' =>
      cases h.symm.trans h'
      rfl
    | retTopBad h' => cases h.symm.trans h'
  | retTopBad h =>
    cases h2 with
    | retTop h' => cases h.symm.trans h'
    | retTopBad _ => rfl
  | retFrame h =>
    cases h2 with
    | retFrame h' =>
      cases h.symm.trans h'
      rfl
    | retFrameBad h' => cases h.symm.trans h'
  | retFrameBad h =>
    cases h2 with
    | retFrame h' => cases h.symm.trans h'
    | retFrameBad _ => rfl
  | unreach =>
    cases h2
    rfl

/-- A terminal state has no successor. -/
theorem monoStep_halted_stuck {m : MonoProgram} {ro : MonoRodata} {y : Output} {s : MonoState} :
    ¬ MonoStep m ro (.halted y) s := by
  intro h
  cases h

theorem monoStepStar_halted {m : MonoProgram} {ro : MonoRodata} {y : Output} {s : MonoState}
    (h : MonoStepStar m ro (.halted y) s) : s = .halted y := by
  cases h with
  | refl => rfl
  | step h' _ => exact absurd h' monoStep_halted_stuck

private theorem monoStepStar_det_aux {m : MonoProgram} {ro : MonoRodata} {s t : MonoState}
    (h1 : MonoStepStar m ro s t) :
    ∀ {y₁ y₂ : Output}, t = .halted y₁ → MonoStepStar m ro s (.halted y₂) → y₁ = y₂ := by
  induction h1 with
  | refl =>
    intro y₁ y₂ ht h2
    cases ht
    have := monoStepStar_halted h2
    cases this
    rfl
  | step hs _ ih =>
    intro y₁ y₂ ht h2
    cases h2 with
    | refl => exact absurd hs monoStep_halted_stuck
    | step hs' h2' =>
      cases monoStep_deterministic hs hs'
      exact ih ht h2'

/-- Two runs from the same state ending in a halted state agree. -/
theorem monoStepStar_deterministic_halted {m : MonoProgram} {ro : MonoRodata} {s : MonoState}
    {y₁ y₂ : Output}
    (h1 : MonoStepStar m ro s (.halted y₁)) (h2 : MonoStepStar m ro s (.halted y₂)) :
    y₁ = y₂ :=
  monoStepStar_det_aux h1 rfl h2

theorem monoHalts_deterministic {m : MonoProgram} {ro : MonoRodata} {x : Input} {y₁ y₂ : Output}
    (h1 : MonoHalts m ro x y₁) (h2 : MonoHalts m ro x y₂) : y₁ = y₂ :=
  monoStepStar_deterministic_halted h1 h2

/-! ## 5. Non-vacuity witnesses -/

/-- Single-declaration program with entry parameter `0`. -/
def mkProg (body : MonoCode) : MonoProgram :=
  { entry := `entry
    decls := [{ name := `entry, params := [0], body := body }] }

/-- `entry(p) := let x := 40, let y := 2, let z := x + y, return z`. -/
def addProg : MonoProgram :=
  mkProg (.letBind 1 (.atom (.lit (.uint64 40)))
    (.letBind 2 (.atom (.lit (.uint64 2)))
      (.letBind 3 (.app `UInt64.add [.var 1, .var 2]) (.ret 3))))

theorem witness_add_halts (x : Input) :
    MonoHalts addProg [] x ⟨42, x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  exact .step (.retTop rfl) (.refl _)

theorem witness_add_code (x : Input) :
    ∃ y, MonoHalts addProg [] x y ∧ y.retCode = 42 :=
  ⟨_, witness_add_halts x, rfl⟩

/-- `entry(p) := let a := 5, let b := 3, let c := b < a, cases c | 0 => 7 | 1 => 42`. -/
def condProg : MonoProgram :=
  mkProg (.letBind 1 (.atom (.lit (.uint64 5)))
    (.letBind 2 (.atom (.lit (.uint64 3)))
      (.letBind 3 (.app `UInt64.decLt [.var 2, .var 1])
        (.cases 3
          [(0, [], .letBind 4 (.atom (.lit (.uint64 7))) (.ret 4)),
           (1, [], .letBind 4 (.atom (.lit (.uint64 42))) (.ret 4))] none))))

theorem witness_cond_halts (x : Input) :
    MonoHalts condProg [] x ⟨42, x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.casesTake rfl) ?_
  refine .step (.letVal rfl) ?_
  exact .step (.retTop rfl) (.refl _)

theorem witness_cond_code (x : Input) :
    ∃ y, MonoHalts condProg [] x y ∧ y.retCode = 42 :=
  ⟨_, witness_cond_halts x, rfl⟩

/-- The `cases` witness really branches: the sibling program with `5 < 3` returns `7`. -/
def condProgElse : MonoProgram :=
  mkProg (.letBind 1 (.atom (.lit (.uint64 5)))
    (.letBind 2 (.atom (.lit (.uint64 3)))
      (.letBind 3 (.app `UInt64.decLt [.var 1, .var 2])
        (.cases 3
          [(0, [], .letBind 4 (.atom (.lit (.uint64 7))) (.ret 4)),
           (1, [], .letBind 4 (.atom (.lit (.uint64 42))) (.ret 4))] none))))

theorem witness_cond_else_halts (x : Input) :
    MonoHalts condProgElse [] x ⟨7, x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.casesTake rfl) ?_
  refine .step (.letVal rfl) ?_
  exact .step (.retTop rfl) (.refl _)

/-- `UInt8` wraps: `255 + 1 = 0`. -/
def u8WrapProg : MonoProgram :=
  mkProg (.letBind 1 (.atom (.lit (.uint8 255)))
    (.letBind 2 (.atom (.lit (.uint8 1)))
      (.letBind 3 (.app `UInt8.add [.var 1, .var 2]) (.ret 3))))

theorem witness_u8_wrap_halts (x : Input) :
    MonoHalts u8WrapProg [] x ⟨0, x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  exact .step (.retTop rfl) (.refl _)

/-- `UInt8` shift counts are masked by `7`: `1 <<< 9 = 2`. -/
def u8ShiftProg : MonoProgram :=
  mkProg (.letBind 1 (.atom (.lit (.uint8 1)))
    (.letBind 2 (.atom (.lit (.uint8 9)))
      (.letBind 3 (.app `UInt8.shiftLeft [.var 1, .var 2]) (.ret 3))))

theorem witness_u8_shift_halts (x : Input) :
    MonoHalts u8ShiftProg [] x ⟨2, x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  exact .step (.retTop rfl) (.refl _)

/-- `Nat` is exact: `(2^64 - 1) + 1 = 2^64` (no wrap), so `Nat.beq` against the literal `2^64`
    gives `1`, and `UInt64.ofNat` of it truncates to `0`. -/
def natExactProg : MonoProgram :=
  mkProg (.letBind 1 (.atom (.lit (.nat 18446744073709551615)))
    (.letBind 2 (.atom (.lit (.nat 1)))
      (.letBind 3 (.app `Nat.add [.var 1, .var 2])
        (.letBind 4 (.atom (.lit (.nat 18446744073709551616)))
          (.letBind 5 (.app `Nat.beq [.var 3, .var 4]) (.ret 5))))))

theorem witness_nat_exact_halts (x : Input) :
    MonoHalts natExactProg [] x ⟨1, x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  exact .step (.retTop rfl) (.refl _)

def natTruncProg : MonoProgram :=
  mkProg (.letBind 1 (.atom (.lit (.nat 18446744073709551616)))
    (.letBind 2 (.app `UInt64.ofNat [.var 1]) (.ret 2)))

theorem witness_nat_trunc_halts (x : Input) :
    MonoHalts natTruncProg [] x ⟨0, x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  exact .step (.retTop rfl) (.refl _)

/-- `Nat.sub` saturates: `3 - 5 = 0`. -/
def natSubProg : MonoProgram :=
  mkProg (.letBind 1 (.atom (.lit (.nat 3)))
    (.letBind 2 (.atom (.lit (.nat 5)))
      (.letBind 3 (.app `Nat.sub [.var 1, .var 2])
        (.letBind 4 (.app `UInt64.ofNat [.var 3]) (.ret 4)))))

theorem witness_nat_sub_halts (x : Input) :
    MonoHalts natSubProg [] x ⟨0, x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  exact .step (.retTop rfl) (.refl _)

/-- `SvmStep.ok ()` returned from the entry halts with `0`. -/
def svmOkProg : MonoProgram :=
  mkProg (.letBind 1 (.ctor 0 [.erased]) (.ret 1))

theorem witness_svm_ok_halts (x : Input) :
    MonoHalts svmOkProg [] x ⟨0, x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  exact .step (.retTop rfl) (.refl _)

/-- `SvmStep.err 0` halts (it does not trap) with `Err.customBase`. -/
def svmErrZeroProg : MonoProgram :=
  mkProg (.letBind 1 (.atom (.lit (.uint64 0)))
    (.letBind 2 (.ctor 1 [.var 1, .erased]) (.ret 2)))

theorem witness_svm_err_zero_halts (x : Input) :
    MonoHalts svmErrZeroProg [] x ⟨Err.customBase, x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  exact .step (.retTop rfl) (.refl _)

/-- `SvmStep.err 7` halts with `7`. -/
def svmErrProg : MonoProgram :=
  mkProg (.letBind 1 (.atom (.lit (.uint64 7)))
    (.letBind 2 (.ctor 1 [.var 1, .erased]) (.ret 2)))

theorem witness_svm_err_halts (x : Input) :
    MonoHalts svmErrProg [] x ⟨7, x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  exact .step (.retTop rfl) (.refl _)

/-- Lexical join points: `x := 7, jp j := return x, x := 9, jmp j` returns `7`, not `9`. -/
def jpLexProg : MonoProgram :=
  mkProg (.letBind 1 (.atom (.lit (.uint64 7)))
    (.jp 5 [] (.ret 1)
      (.letBind 1 (.atom (.lit (.uint64 9))) (.jmp 5 []))))

theorem witness_jp_lexical_halts (x : Input) :
    MonoHalts jpLexProg [] x ⟨7, x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step .jpDef ?_
  refine .step (.letVal rfl) ?_
  refine .step (.jmp rfl) ?_
  exact .step (.retTop rfl) (.refl _)

/-- Every halting run of the shadowing program returns `7` (in particular never `9`). -/
theorem witness_jp_lexical_code (x : Input) (y : Output)
    (h : MonoHalts jpLexProg [] x y) : y.retCode = 7 :=
  congrArg Output.retCode (monoHalts_deterministic h (witness_jp_lexical_halts x))

/-- Rodata: table `5` is `[10, 20, 30]`, in-bounds reads the element, out-of-bounds is `0`. -/
def rodataTbl : MonoRodata := [(5, ⟨#[10, 20, 30]⟩)]

def rodataProg (idx : UInt64) : MonoProgram :=
  mkProg (.letBind 1 (.atom (.lit (.uint64 5)))
    (.letBind 2 (.atom (.lit (.uint64 idx)))
      (.letBind 3 (.app `LeanSVM.rodataGetU8 [.var 1, .var 2]) (.ret 3))))

theorem witness_rodata_in_bounds (x : Input) :
    MonoHalts (rodataProg 1) rodataTbl x ⟨20, x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  exact .step (.retTop rfl) (.refl _)

theorem witness_rodata_oob_zero (x : Input) :
    MonoHalts (rodataProg 3) rodataTbl x ⟨0, x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  exact .step (.retTop rfl) (.refl _)

/-- `rawLoadU8` returns `SvmStep.ok`: projecting field `0` yields the loaded byte. -/
def rawLoadProg : MonoProgram :=
  mkProg (.letBind 1 (.atom (.lit (.uint64 7)))
    (.letBind 2 (.app `LeanSVM.rawLoadU8 [.var 1, .erased])
      (.cases 2 [(0, [3, 4], .ret 3)] none)))

theorem witness_raw_load_halts (x : Input) :
    MonoHalts rawLoadProg [] x ⟨(x.initMem 7).toUInt64, x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.casesTake rfl) ?_
  exact .step (.retTop rfl) (.refl _)

/-- `rawStackAlloc 10` aligns to `16` and decrements the stack pointer, returning `SvmStep.ok`. -/
def stackAllocProg : MonoProgram :=
  mkProg (.letBind 1 (.atom (.lit (.uint64 10)))
    (.letBind 2 (.app `LeanSVM.rawStackAlloc [.var 1, .erased])
      (.cases 2 [(0, [3, 4], .ret 3)] none)))

theorem witness_stack_alloc_halts (x : Input) :
    MonoHalts stackAllocProg [] x
      ⟨x.initStackSp - 16, x.initMem, { x.hostState with stackSp := x.initStackSp - 16 }⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.casesTake rfl) ?_
  exact .step (.retTop rfl) (.refl _)

/-- Saturating conversions clamp (never trap): `UInt8.ofNatClamp 300 = 255`. -/
def clampProg (fn : Lean.Name) : MonoProgram :=
  mkProg (.letBind 1 (.atom (.lit (.nat 300))) (.letBind 2 (.app fn [.var 1]) (.ret 2)))

theorem witness_ofNatClamp_u8 (x : Input) :
    MonoHalts (clampProg `UInt8.ofNatClamp) [] x ⟨255, x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  exact .step (.retTop rfl) (.refl _)

theorem witness_ofNatTruncate_u8 (x : Input) :
    MonoHalts (clampProg `UInt8.ofNatTruncate) [] x ⟨255, x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  exact .step (.retTop rfl) (.refl _)

/-- Allocating `10` bytes and returning `SvmStep.ok ()` leaves `host.stackSp = initStackSp - 16`. -/
def allocOk : MonoProgram :=
  mkProg (.letBind 1 (.atom (.lit (.uint64 10)))
    (.letBind 2 (.app `LeanSVM.rawStackAlloc [.var 1, .erased]) (.ret 2)))

theorem witness_allocOk_stackSp (x : Input) :
    MonoHalts allocOk [] x
      ⟨0, x.initMem, { x.hostState with stackSp := x.initStackSp - 16 }⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  exact .step (.retTop rfl) (.refl _)

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerSemantics."

end LeanSVM.Compiler.LowerSemantics
