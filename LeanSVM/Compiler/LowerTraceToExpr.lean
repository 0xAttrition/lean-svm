import LeanSVM.Compiler.LowerTrace

/-!
`Lean.ToExpr` instances for lowering replay artifacts, split out of `LowerTrace.lean`
so the CLI build (`lean-svm`) does not re-elaborate test-only macro reification instances.
-/

namespace LeanSVM.Compiler.LowerTrace

open LeanSVM LowerSource LowerSemantics LowerCertificate LowerEndToEnd LowerValue

instance : Lean.ToExpr ByteArray where
  toTypeExpr := .const ``ByteArray []
  toExpr bytes := Lean.mkApp (.const ``ByteArray.mk []) (Lean.toExpr bytes.data)

deriving instance Lean.ToExpr for LeanSVM.SBPF.MemSize
deriving instance Lean.ToExpr for BinOp
deriving instance Lean.ToExpr for CmpOp
deriving instance Lean.ToExpr for Stmt
deriving instance Lean.ToExpr for Term
deriving instance Lean.ToExpr for Block
deriving instance Lean.ToExpr for Func
deriving instance Lean.ToExpr for RodataTable
deriving instance Lean.ToExpr for Program
deriving instance Lean.ToExpr for MonoLit
deriving instance Lean.ToExpr for MonoAtom
deriving instance Lean.ToExpr for MonoRhs
deriving instance Lean.ToExpr for MonoCode
deriving instance Lean.ToExpr for MonoDecl
deriving instance Lean.ToExpr for MonoProgram
deriving instance Lean.ToExpr for VarRep
deriving instance Lean.ToExpr for IRLoc
deriving instance Lean.ToExpr for LowerRule
deriving instance Lean.ToExpr for KontMode
deriving instance Lean.ToExpr for LowerNode
deriving instance Lean.ToExpr for HelperBinding
deriving instance Lean.ToExpr for LowerCert
deriving instance Lean.ToExpr for LowerEvidence

end LeanSVM.Compiler.LowerTrace
