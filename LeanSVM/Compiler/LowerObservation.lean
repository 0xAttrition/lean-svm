/-
  LeanSVM.Compiler.LowerObservation
  Step 1 of the atomic compiler-verification observation interface (`aeyakovenko/lean-svm#69`/`#70`):
  1. Observation boundary types `Input` (isolating compiler-private stack/scratch addresses via
     `privateRegion : UInt64 → Prop`) and `Output` (return code, final memory, final `SvmMeta`).
  2. `IRHalts` / `IRHaltsWithFuel` wrapping `ProgramRefinement.evalIRProg` with
     `CompileProofs.solanaSyscallSem`, plus `IRHalts_fuel_mono` and `IRHalts_deterministic`.
  3. `ObsEq` wrapping `ProgramRefinement.MemAgreeOutside` with equivalence laws (`refl`, `symm`,
     `trans`), monotonicity in `privateRegion` (`weaken_private`), and `obsEq_iff` bridge.
  4. Concrete non-vacuity witnesses (`witness_private_stack_write` and
     `witness_observable_write_distinguished`) running concrete `SbfIR.Program`s.

  Complete kernel proofs, strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/
import LeanSVM.Compiler.IR
import LeanSVM.Compiler.CompileProofs
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler.LowerObservation

open LeanSVM
open LeanSVM.SBPF
open LeanSVM.Compiler
open LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.CompileProofs

/-! ## 1. Observation Input, Output, and Operational Halting -/

/-- Initial execution observation for `evalIRProg` under `CompileProofs.solanaSyscallSem`.
    `privateRegion` isolates compiler-private stack/spill scratch addresses from observable
    account and input memory. -/
structure Input where
  ptr           : Ptr
  initMem       : UInt64 → UInt8
  initStackSp   : UInt64
  rodataBase    : UInt64 := 0
  hostState     : SvmMeta
  privateRegion : UInt64 → Prop := fun _ => False

/-- Construct an observation `Input` from a `SvmState` snapshot. -/
def Input.ofSvmState (ptr : Ptr) (s : SvmState)
    (initStackSp : UInt64 := s.stackSp) (rodataBase : UInt64 := 0)
    (privateRegion : UInt64 → Prop := fun _ => False) : Input where
  ptr           := ptr
  initMem       := s.mem
  initStackSp   := initStackSp
  rodataBase    := rodataBase
  hostState     := s.toMeta
  privateRegion := privateRegion

/-- Whole-program observable execution output: return code, final byte memory, and final host
    metadata (`logs`, `cpiTrace`, `returnData`, etc.). -/
structure Output where
  retCode   : UInt64
  finalMem  : UInt64 → UInt8
  finalHost : SvmMeta

/-- Reconstruct a full `SvmState` from an observation `Output`. -/
def Output.toSvmState (y : Output) : SvmState :=
  SvmState.ofMemMeta y.finalMem y.finalHost

theorem Output.ext {a b : Output}
    (hRet : a.retCode = b.retCode)
    (hMem : a.finalMem = b.finalMem)
    (hHost : a.finalHost = b.finalHost) : a = b := by
  cases a
  cases b
  simp only [Output.mk.injEq]
  exact ⟨hRet, hMem, hHost⟩

/-- Fuel-indexed halting predicate for `evalIRProg` under `CompileProofs.solanaSyscallSem`. -/
def IRHaltsWithFuel (p : Program) (fuel : Nat) (x : Input) (y : Output) : Prop :=
  evalIRProg p solanaSyscallSem fuel x.ptr x.initMem x.initStackSp x.rodataBase x.hostState =
    .halted y.retCode y.finalMem y.finalHost

/-- Whole-program halting predicate wrapping `evalIRProg` with `CompileProofs.solanaSyscallSem`. -/
def IRHalts (p : Program) (x : Input) (y : Output) : Prop :=
  ∃ fuel : Nat, IRHaltsWithFuel p fuel x y

/-- Fuel monotonicity for `evalIRProg` across arbitrary host syscall semantics `sys`. -/
theorem evalIRProg_fuel_mono {σ : Type} (p : Program) (sys : IRSyscallSem σ)
    {fuel1 fuel2 : Nat} (hLe : fuel1 ≤ fuel2)
    {inputPtr : UInt64} {mem : UInt64 → UInt8} {sp ro : UInt64} {env : σ}
    {rv : UInt64} {mem' : UInt64 → UInt8} {env' : σ}
    (hHalt : evalIRProg p sys fuel1 inputPtr mem sp ro env = .halted rv mem' env') :
    evalIRProg p sys fuel2 inputPtr mem sp ro env = .halted rv mem' env' := by
  unfold evalIRProg at hHalt ⊢
  exact (evalIRProgBlocks_fuel_mono p sys fuel1 fuel2 hLe).1
    p.entry 0 _ env rv mem' env' hHalt

/-- Fuel monotonicity for `IRHaltsWithFuel`: halting at `fuel1` persists for any `fuel2 ≥ fuel1`. -/
theorem IRHalts_fuel_mono {p : Program} {fuel1 fuel2 : Nat} {x : Input} {y : Output}
    (hLe : fuel1 ≤ fuel2) (hHalt : IRHaltsWithFuel p fuel1 x y) :
    IRHaltsWithFuel p fuel2 x y :=
  evalIRProg_fuel_mono p solanaSyscallSem hLe hHalt

/-- Determinism of `IRHalts`: any two halting runs of `p` on `x` yield identical `Output`. -/
theorem IRHalts_deterministic {p : Program} {x : Input} {y1 y2 : Output}
    (h1 : IRHalts p x y1) (h2 : IRHalts p x y2) : y1 = y2 := by
  rcases h1 with ⟨f1, hf1⟩
  rcases h2 with ⟨f2, hf2⟩
  have h1' := IRHalts_fuel_mono (Nat.le_max_left f1 f2) hf1
  have h2' := IRHalts_fuel_mono (Nat.le_max_right f1 f2) hf2
  unfold IRHaltsWithFuel at h1' h2'
  rw [h1'] at h2'
  injection h2' with hRet hMem hHost
  exact Output.ext hRet hMem hHost

/-! ## 2. Observational Equivalence (`ObsEq`) & Algebraic Laws -/

/-- Observational equivalence up to `x.privateRegion`: return codes and host states match
    exactly, and final byte memories agree outside `x.privateRegion` (`MemAgreeOutside`). -/
def ObsEq (x : Input) (a b : Output) : Prop :=
  a.retCode = b.retCode ∧
  a.finalHost = b.finalHost ∧
  MemAgreeOutside x.privateRegion a.finalMem b.finalMem

/-- Bridge between `ObsEq` and explicit pointwise memory agreement outside `x.privateRegion`. -/
theorem obsEq_iff (x : Input) (a b : Output) :
    ObsEq x a b ↔
      a.retCode = b.retCode ∧
      a.finalHost = b.finalHost ∧
      (∀ addr : UInt64, ¬ x.privateRegion addr → a.finalMem addr = b.finalMem addr) :=
  Iff.rfl

theorem ObsEq.refl (x : Input) (a : Output) : ObsEq x a a :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

theorem ObsEq.symm {x : Input} {a b : Output} (h : ObsEq x a b) : ObsEq x b a :=
  ⟨h.1.symm, h.2.1.symm, MemAgreeOutside.symm h.2.2⟩

theorem ObsEq.trans {x : Input} {a b c : Output}
    (hab : ObsEq x a b) (hbc : ObsEq x b c) : ObsEq x a c :=
  ⟨hab.1.trans hbc.1, hab.2.1.trans hbc.2.1, MemAgreeOutside.trans hab.2.2 hbc.2.2⟩

/-- Monotonicity in `privateRegion`: widening the private region preserves `ObsEq`. -/
theorem ObsEq.weaken_private {x : Input} {P2 : UInt64 → Prop} {a b : Output}
    (h : ObsEq x a b) (hSub : ∀ addr : UInt64, x.privateRegion addr → P2 addr) :
    ObsEq { x with privateRegion := P2 } a b :=
  ⟨h.1, h.2.1, MemAgreeOutside.mono h.2.2 hSub⟩

/-- Exact host comparison remains the default for all existing compiler interfaces. -/
inductive ObservationPolicy where
  | exactHost
  | allocationCursor
  deriving DecidableEq

/-- Observe every host field except the internal allocation cursor. -/
def observeHost (h : SvmMeta) : SvmMeta := { h with stackSp := 0 }

/-- Terminal user observation. This is not a license to normalize intermediate syscall states. -/
def observe (o : Output) : Output := { o with finalHost := observeHost o.finalHost }

/-- Cursor-aware terminal equality retains return codes, visible bytes and all other host fields. -/
def CursorObsEq (x : Input) (a b : Output) : Prop := ObsEq x (observe a) (observe b)

theorem ObsEq.cursor {x : Input} {a b : Output} (h : ObsEq x a b) : CursorObsEq x a b :=
  ⟨h.1, congrArg observeHost h.2.1, h.2.2⟩

theorem CursorObsEq.refl (x : Input) (a : Output) : CursorObsEq x a a := ObsEq.refl _ _

theorem CursorObsEq.symm {x : Input} {a b : Output} (h : CursorObsEq x a b) :
    CursorObsEq x b a := ObsEq.symm h

theorem CursorObsEq.trans {x : Input} {a b c : Output}
    (h : CursorObsEq x a b) (h' : CursorObsEq x b c) : CursorObsEq x a c := ObsEq.trans h h'

/-- Exact cursor equality recovers the legacy policy, so no exact theorem needs weakening. -/
theorem CursorObsEq.exact {x : Input} {a b : Output} (h : CursorObsEq x a b)
    (hsp : a.finalHost.stackSp = b.finalHost.stackSp) : ObsEq x a b := by
  refine ⟨h.1, ?_, h.2.2⟩
  have hh := congrArg (fun host => { host with stackSp := a.finalHost.stackSp }) h.2.1
  change { a.finalHost with stackSp := a.finalHost.stackSp } =
    { b.finalHost with stackSp := a.finalHost.stackSp } at hh
  calc
    a.finalHost = { b.finalHost with stackSp := a.finalHost.stackSp } := hh
    _ = b.finalHost := by rw [hsp]

/-! ## 3. Concrete Non-Vacuity Witnesses -/

/-- Concrete observation input at `ptr = 0x100000000` with an 8-byte private stack spill
    region `[0x200000ff8, 0x200001000)` (`inFrameSpill 0x200001000 0 8`). -/
def witnessInput : Input where
  ptr           := 0x100000000
  initMem       := fun _ => 0
  initStackSp   := 0x200001000
  rodataBase    := 0
  hostState     := {}
  privateRegion := inFrameSpill 0x200001000 0 8

/-- Baseline IR program returning `0` without writing to memory. -/
def witnessNopProg : Program :=
  { entry :=
      { name := "witness_nop"
        params := #[0]
        blocks := #[{ id := 0, stmts := #[.constImm 1 0], term := .ret 1 }] }
    rodata := ByteArray.empty }

/-- IR program writing `42` into the private stack slot `[r10 - 8]` and returning `0`. -/
def witnessPrivateWriteProg : Program :=
  { entry :=
      { name := "witness_private_write"
        params := #[0]
        stackAllocBytes := 8
        blocks := #[
          { id := 0
            stmts := #[.storeStackImm .b8 (-8) 42, .constImm 1 0]
            term := .ret 1 }
        ] }
    rodata := ByteArray.empty }

/-- IR program writing `99` into observable account/input memory `[r1 + 0]` and returning `0`. -/
def witnessObservableWriteProg : Program :=
  { entry :=
      { name := "witness_observable_write"
        params := #[0]
        blocks := #[
          { id := 0
            stmts := #[.storeImm .b8 0 0 99, .constImm 1 0]
            term := .ret 1 }
        ] }
    rodata := ByteArray.empty }

private def witnessNopOut : Output :=
  { retCode := 0, finalMem := witnessInput.initMem, finalHost := {} }

private def witnessPrivOut : Output :=
  { retCode := 0
    finalMem := storeBytes witnessInput.initMem (0x200001000 + signExt16 (-8)) .b8 (signExt32 42)
    finalHost := {} }

private def witnessObsOut : Output :=
  { retCode := 0
    finalMem := storeBytes witnessInput.initMem (0x100000000 + signExt16 0) .b8 (signExt32 99)
    finalHost := {} }

private theorem witness_single_block_halts (p : Program) (y : Output)
    (h : IRHaltsWithFuel p 1 witnessInput y) : IRHalts p witnessInput y :=
  ⟨1, h⟩

private theorem witnessNopProg_halts :
    IRHalts witnessNopProg witnessInput witnessNopOut :=
  witness_single_block_halts witnessNopProg witnessNopOut (by
    unfold IRHaltsWithFuel evalIRProg
    simp [evalIRProgBlocks, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm,
      initFuncIRState, findBlock?, bindParallelVals, IRState.setVReg,
      witnessNopProg, witnessNopOut, witnessInput])

private theorem witnessPrivateWriteProg_halts :
    IRHalts witnessPrivateWriteProg witnessInput witnessPrivOut :=
  witness_single_block_halts witnessPrivateWriteProg witnessPrivOut (by
    unfold IRHaltsWithFuel evalIRProg
    simp [evalIRProgBlocks, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm,
      initFuncIRState, findBlock?, bindParallelVals, IRState.setVReg, IRState.setMem,
      witnessPrivateWriteProg, witnessPrivOut, witnessInput])

private theorem witnessObservableWriteProg_halts :
    IRHalts witnessObservableWriteProg witnessInput witnessObsOut :=
  witness_single_block_halts witnessObservableWriteProg witnessObsOut (by
    unfold IRHaltsWithFuel evalIRProg
    simp [evalIRProgBlocks, evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm,
      initFuncIRState, findBlock?, bindParallelVals, IRState.setVReg, IRState.setMem,
      witnessObservableWriteProg, witnessObsOut, witnessInput])

/-- Non-vacuity witness 1: an isolated scratch write inside `witnessInput.privateRegion`
    preserves `ObsEq witnessInput`. -/
theorem witness_private_stack_write :
    ∃ a b : Output,
      IRHalts witnessNopProg witnessInput a ∧
      IRHalts witnessPrivateWriteProg witnessInput b ∧
      ObsEq witnessInput a b := by
  refine ⟨witnessNopOut, witnessPrivOut, witnessNopProg_halts, witnessPrivateWriteProg_halts, ?_⟩
  refine ⟨rfl, rfl, MemAgreeOutside.symm ?_⟩
  exact storeBytes_spill_preserves_outside witnessInput.initMem 0x200001000 0 8 (-8)
    (signExt32 42) (by decide) (by decide)

private theorem ptr_not_in_witness_private :
    ¬ inFrameSpill 0x200001000 0 8 0x100000000 := by
  rintro ⟨off, k, hLo, hHi, hk, hEq⟩
  have hOff : off.toInt = -8 := by omega
  have hOffVal : off = (-8 : Int16) := by
    apply Int16.toInt_inj.mp
    rw [hOff]
    decide
  subst hOffVal
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact absurd hEq (by decide)

/-- Non-vacuity witness 2: a write to observable memory outside `witnessInput.privateRegion`
    breaks `ObsEq witnessInput`, proving `ObsEq` is non-trivial. -/
theorem witness_observable_write_distinguished :
    ∃ a c : Output,
      IRHalts witnessNopProg witnessInput a ∧
      IRHalts witnessObservableWriteProg witnessInput c ∧
      ¬ ObsEq witnessInput a c := by
  refine ⟨witnessNopOut, witnessObsOut, witnessNopProg_halts, witnessObservableWriteProg_halts, ?_⟩
  intro hObs
  have hMem := hObs.2.2 0x100000000 ptr_not_in_witness_private
  have hA : witnessNopOut.finalMem 0x100000000 = 0 := rfl
  have hC : witnessObsOut.finalMem 0x100000000 = 99 := by decide
  rw [hA, hC] at hMem
  cases hMem

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerObservation."

end LeanSVM.Compiler.LowerObservation

#print axioms LeanSVM.Compiler.LowerObservation.CursorObsEq.exact
