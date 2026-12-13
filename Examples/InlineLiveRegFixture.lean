import LeanSVM.Compiler.LowerABIEndToEnd

/-! Step 54: a computed inline result and a caller register live across the entire callee.
The helper computes the eight-byte duplicate-account stride of `AccountView.nextCursor`.
The caller then loads at `acc + 8`, retaining both `acc` and the returned cursor.
-/
namespace Examples.InlineLiveRegFixture

open LeanSVM LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerCertificate LeanSVM.Compiler.LowerEndToEnd
open LeanSVM.Compiler.LowerABIEndToEnd

/-- Use both the returned cursor and the value loaded through the original account pointer. -/
def finish : MonoCode :=
  .letBind 6 (.app `UInt64.add [.var 1, .var 5]) (.ret 6)

def projectLoad : MonoCode := .letBind 5 (.proj 0 4) finish

def loadAccount : MonoCode :=
  .letBind 4 (.app `LeanSVM.rawLoadU64 [.var 3, .erased]) projectLoad

def accountAddress : MonoCode :=
  .letBind 3 (.app `UInt64.add [.var 0, .var 2]) loadAccount

def resume : MonoCode := .letBind 2 (.atom (.lit (.uint64 8))) accountAddress

def helperCopy : MonoCode := .letBind 13 (.atom (.var 12)) (.ret 13)

def helperAdd : MonoCode :=
  .letBind 12 (.app `UInt64.add [.var 10, .var 11]) helperCopy

def helperBody : MonoCode := .letBind 11 (.atom (.lit (.uint64 8))) helperAdd

def entryBody : MonoCode := .letBind 1 (.app `nextCursor8 [.var 0]) resume

def setup : MonoCode := .letBind 0 (.atom (.var 9)) entryBody

def source : MonoProgram :=
  ⟨`entry, [⟨`entry, [9], setup⟩, ⟨`nextCursor8, [10], helperBody⟩]⟩

/-- `result = 7` corrupts the live account pointer while still computing the helper result. -/
def target (result : VReg) : Program :=
  { entry := { name := "inlineLiveReg", params := #[0], blocks := #[
      { id := 0
        stmts := #[.mov 7 0, .constImm 1 8, .binOp .add64 2 7 1, .mov result 2,
          .constImm 3 8, .binOp .add64 4 7 3, .load .b8 5 4 0, .binOp .add64 6 result 5]
        term := .ret 6 }] }
    rodata := ByteArray.empty }

def node (id stmt : Nat) (code : MonoCode) (vars : VarMap) (rule : LowerRule)
    (succs : List Nat) (kont : KontMode := .direct none) : LowerNode :=
  { id := id, srcCode := code, irLoc := ⟨none, 0, stmt⟩, varMap := vars
    jpMap := [], callDepth? := some 0, rule := rule, succs := succs, kont := kont }

/-- The callee's map omits the caller variable. Its saved register lives in the continuation. -/
def certificate (result : VReg) : LowerCert :=
  { entry := 0, helpers := #[], nodes := #[
      node 0 0 setup [(9, .reg 0)] .val [1],
      node 1 1 entryBody [(0, .reg 7)] .inline [2],
      node 2 1 helperBody [(10, .reg 7)] .val [3] (.direct (some (6, 1))),
      node 3 2 helperAdd [(10, .reg 7), (11, .reg 1)] .scalar [4] (.direct (some (6, 1))),
      node 4 3 helperCopy [(12, .reg 2)] .val [5] (.direct (some (6, 1))),
      node 5 4 (.ret 13) [(13, .reg result)] .inline [6] (.direct (some (6, 1))),
      node 6 4 resume [(0, .reg 7), (1, .reg result)] .val [7],
      node 7 5 accountAddress [(0, .reg 7), (1, .reg result), (2, .reg 3)] .scalar [8],
      node 8 6 loadAccount [(1, .reg result), (3, .reg 4)] .mem [9],
      node 9 7 projectLoad [(1, .reg result), (4, .ctorTag 0 [.reg 5, .erased])] .layout [10],
      node 10 7 finish [(1, .reg result), (5, .reg 5)] .scalar [11],
      node 11 8 (.ret 6) [(6, .reg 6)] .ret []] }

/-- Kernel reduction checks the complete ordinary validator. -/
theorem live_register_accepted : validateLowerProgram source [] (target 8) (certificate 8) = true := by
  decide

/-- The public ABI validator retains the ordinary validated path. -/
theorem live_register_abi_accepted :
    validateLowerProgramABI source [] (target 8) (certificate 8) = true := by
  decide

/-- A callee move that overwrites the saved caller register fails the inline preservation check. -/
theorem clobber_rejected :
    validateLowerProgram source [] (target 7) (certificate 7) = false ∧
    LowerInline.checkInline ⟨source, [], target 7, certificate 7⟩
      ((certificate 7).nodes[1]'(by decide)) = false := by
  decide

/-- Every other local rule still validates, including the callee move and its inline return. -/
theorem clobber_isolated :
    ((certificate 7).nodes.toList.filter (fun n => n.id != 1)).all
      (validateLowerNode ⟨source, [], target 7, certificate 7⟩) = true := by
  decide

/-- The public ABI validator also rejects the clobber mutation. -/
theorem clobber_abi_rejected :
    validateLowerProgramABI source [] (target 7) (certificate 7) = false := by
  decide

#eval LeanSVM.Verify.Hygiene.auditNamespace "Examples.InlineLiveRegFixture."
end Examples.InlineLiveRegFixture
