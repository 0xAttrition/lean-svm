import LeanSVM.Compiler.LowerTrace
import LeanSVM.Verify.Hygiene

/-!
Kernel-verified regressions for cross-block `rawStackAlloc` size constant preservation
(`LowerRegFacts.crossBlockKeepRegs`) discovered on `Percolator.GovernanceModule.handleVetoProposal`:
- Positive: in an 11-block function (> 8 blocks, activating `crossBlockKeepRegs`) with
  `stackAllocBytes > 0`, a `constImm` size register read only in its defining block retains
  its `eqImm` fact at a later `stackAddr` block, enabling `LowerTrace.emitRaw` and passing
  `LowerABIEndToEnd.validateLowerProgramABI ... .allocationCursor`.
- Negative 1: mutating the defining `constImm` from `40` to `32` is rejected.
- Negative 2: mutating the `stackAddr` offset from `-40` to `-56` is rejected.
- Negative 3: a forged `RegFactsCert` claiming `eqImm 1 40` at block 9 when block 0 defines
  `constImm 1 32` is rejected by `LowerRegFacts.checkRegFacts`.
-/

namespace LeanSVM.Compiler.LowerTraceGovRegression

open LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerCertificate LeanSVM.Compiler.LowerRegFacts
open LeanSVM.Compiler.LowerStackAlloc LeanSVM.Compiler.LowerABIEndToEnd

private def chainCode : Nat → MonoCode
  | 0 =>
    .letBind 3 (.app `LeanSVM.rawStackAlloc [.var 1, .var 0])
      (.letBind 4 (.proj 0 3) (.ret 4))
  | k + 1 =>
    .cases 2 [(0, [], .ret 2)] (some (chainCode k))

private def govAllocSource : MonoProgram :=
  ⟨`govAlloc, [⟨`govAlloc, [9],
    .letBind 0 (.atom .erased)
      (.letBind 1 (.atom (.lit (.uint64 40)))
        (.letBind 2 (.app ``UInt64.add [.var 9, .var 1])
          (chainCode 9)))⟩]⟩

private def branchBlocks (n : Nat) : List Block :=
  (List.range n).map fun i =>
    let bid := i + 1
    let next := i + 2
    { id := bid
      stmts := #[]
      term := .br 2 next #[] 10 #[] }

private def govAllocTarget (bytes : UInt64 := 40) (off : Int16 := -40) : Program :=
  let b0 : Block :=
    { id := 0
      stmts := #[.constImm 1 bytes, .binOp .add64 2 0 1]
      term := .br 2 1 #[] 10 #[] }
  let b9 : Block :=
    { id := 9
      stmts := #[.stackAddr 3 off]
      term := .ret 3 }
  let b10 : Block :=
    { id := 10
      stmts := #[]
      term := .ret 2 }
  { entry :=
      { name := "govAlloc"
        params := #[0]
        isEntry := true
        stackAllocBytes := 64
        blocks := ((#[b0] ++ (branchBlocks 8).toArray).push b9).push b10 }
    rodata := ByteArray.empty }

private def govAllocCert? : Option LowerCert :=
  match LowerTrace.emitRaw govAllocSource.entry (govAllocTarget 40 (-40)) govAllocSource [] with
  | .ok ev => some ev.lowerCert
  | .error _ => none

theorem cross_block_alloc_size_fact_preserved :
    let p := govAllocTarget 40 (-40)
    let cert := computeRegFacts p
    checkRegFacts p cert = true ∧
      RegFact.eqImm 1 40 ∈ atLoc p cert ⟨none, 9, 0⟩ := by
  decide +kernel

theorem cross_block_alloc_replay_and_validate :
    (match govAllocCert? with
      | some cert =>
        validateLowerProgramABI govAllocSource [] (govAllocTarget 40 (-40))
          cert .allocationCursor
      | none => false) = true := by
  decide +kernel

theorem cross_block_wrong_const_rejected :
    (match govAllocCert? with
      | some cert =>
        validateLowerProgramABI govAllocSource [] (govAllocTarget 32 (-40))
          cert .allocationCursor
      | none => true) = false := by
  decide +kernel

theorem cross_block_wrong_offset_rejected :
    (match govAllocCert? with
      | some cert =>
        validateLowerProgramABI govAllocSource [] (govAllocTarget 40 (-56))
          cert .allocationCursor
      | none => true) = false := by
  decide +kernel

theorem cross_block_forged_fact_rejected :
    let forged : RegFactsCert := [(("govAlloc", 9), [RegFact.eqImm 1 40])]
    checkRegFacts (govAllocTarget 32 (-40)) forged = false := by
  decide +kernel

end LeanSVM.Compiler.LowerTraceGovRegression

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerTraceGovRegression."

#print axioms LeanSVM.Compiler.LowerTraceGovRegression.cross_block_alloc_size_fact_preserved
#print axioms LeanSVM.Compiler.LowerTraceGovRegression.cross_block_alloc_replay_and_validate
#print axioms LeanSVM.Compiler.LowerTraceGovRegression.cross_block_wrong_const_rejected
#print axioms LeanSVM.Compiler.LowerTraceGovRegression.cross_block_wrong_offset_rejected
#print axioms LeanSVM.Compiler.LowerTraceGovRegression.cross_block_forged_fact_rejected
