import LeanSVM.Compiler.LowerTrace
import LeanSVM.Verify.Hygiene

/-!
Kernel-verified regressions for E3 (`LowerStackAlloc.checkStackAllocProg` / bounded packed-call
reservation scan):
- Positive: `rawStackAlloc 40` at `-40` coexists with a single-use bounded packed helper call
  at `-56` (whose callee only accesses `[0, 16)` on its last parameter).
- Negative 1: overlapping packed helper call at `-48` (writes `[-48, -32)`) is rejected.
- Negative 2: helper accessing offset `16` beyond its `16`-byte bound is rejected.
- Negative 3: `stackAddr` register used twice (not single-use packed call) is rejected.
-/

namespace LeanSVM.Compiler.LowerTraceStackAllocProgRegression

open LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerCertificate LeanSVM.Compiler.LowerStackAlloc
open LeanSVM.Compiler.LowerABIEndToEnd

private def boundedHelper (extraWriteOff : Int16) : Func :=
  { name := "h_pack"
    labelPrefix := "fn_pack_"
    params := #[0, 1]
    isEntry := false
    stackAllocBytes := 0
    blocks := #[{
      id := 0
      stmts := #[
        .store .b8 1 0 0,
        .store .b8 1 extraWriteOff 0,
        .constImm 2 0
      ]
      term := .ret 2
    }] }

private def packProg (packOff : Int16) (helperOff : Int16) (dupUse : Bool := false) : Program :=
  let packStmts : Array Stmt :=
    if dupUse then
      #[.stackAddr 5 packOff,
        .call (some 7) "fn_pack_" #[0, 5],
        .binOp .add64 6 5 5]
    else
      #[.stackAddr 5 packOff,
        .call (some 7) "fn_pack_" #[0, 5]]
  { entry := {
      name := "entry"
      params := #[0]
      isEntry := true
      stackAllocBytes := 56
      blocks := #[{
        id := 0
        stmts := #[.constImm 1 40, .stackAddr 2 (-40)] ++ packStmts
        term := .ret 2
      }] }
    helpers := #[boundedHelper helperOff]
    rodata := ByteArray.empty }

private def site40 : Site := ⟨40, -40, 2, [], []⟩

theorem bounded_packed_call_accepted :
    let p := packProg (-56) 8
    checkStackAllocProg p p.entry site40 (.stackAddr 2 (-40)) = true := by
  decide +kernel

theorem overlapping_packed_call_rejected :
    let p := packProg (-48) 8
    checkStackAllocProg p p.entry site40 (.stackAddr 2 (-40)) = false := by
  decide +kernel

theorem unbounded_helper_ptr_rejected :
    let p := packProg (-56) 16
    checkStackAllocProg p p.entry site40 (.stackAddr 2 (-40)) = false := by
  decide +kernel

theorem multi_use_pack_ptr_rejected :
    let p := packProg (-56) 8 true
    checkStackAllocProg p p.entry site40 (.stackAddr 2 (-40)) = false := by
  decide +kernel

end LeanSVM.Compiler.LowerTraceStackAllocProgRegression

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerTraceStackAllocProgRegression."

#print axioms LeanSVM.Compiler.LowerTraceStackAllocProgRegression.bounded_packed_call_accepted
#print axioms LeanSVM.Compiler.LowerTraceStackAllocProgRegression.overlapping_packed_call_rejected
#print axioms LeanSVM.Compiler.LowerTraceStackAllocProgRegression.unbounded_helper_ptr_rejected
#print axioms LeanSVM.Compiler.LowerTraceStackAllocProgRegression.multi_use_pack_ptr_rejected
