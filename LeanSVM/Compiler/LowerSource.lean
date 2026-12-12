/-
  LeanSVM.Compiler.LowerSource
  Standalone LCNF Mono Source AST, Declarative Well-Formedness (`MonoWF`),
  Executable Checker (`checkMonoProgram`), and Kernel Soundness Proof.

  Mirrors the LCNF `.pure` constructs lowered by `LeanSVM.Compiler.Lower`
  without importing `Lower.lean`, `LowerProofs.lean`, or `ProgramRefinement.lean`.
-/
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler.LowerSource

/-- Variable identifier in the standalone LCNF Mono source IR. -/
abbrev MonoVar := Nat

/-- Literal values supported by LCNF Mono lowering. -/
inductive MonoLit where
  | nat (n : Nat)
  | uint8 (v : UInt8)
  | uint16 (v : UInt16)
  | uint32 (v : UInt32)
  | uint64 (v : UInt64)
  | bool (b : Bool)
  | unit
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Atomic operand in LCNF Mono: a variable, literal, or erased ghost value. -/
inductive MonoAtom where
  | var (v : MonoVar)
  | lit (l : MonoLit)
  | erased
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Reserved source constructor tag for `Prod.mk`, distinct from `SvmStep.ok` and `SvmStep.err`.
    Extraction shifts ordinary constructor indices at or above 2 to leave this slot free.
    Constructor construction and case alternatives use the same encoding. -/
def pairTag : Nat := 2

/-- Encode a non-pair constructor index without colliding with `pairTag`. -/
def ordinaryCtorTag (idx : Nat) : Nat := if idx < pairTag then idx else idx + 1

theorem ordinaryCtorTag_ne_pairTag (idx : Nat) : ordinaryCtorTag idx ≠ pairTag := by
  unfold ordinaryCtorTag pairTag
  split
  all_goals omega

/-- Right-hand side of a `letBind` in LCNF Mono. -/
inductive MonoRhs where
  | atom (a : MonoAtom)
  | ctor (tag : Nat) (args : List MonoAtom)
  | proj (idx : Nat) (src : MonoVar)
  | app (fn : Lean.Name) (args : List MonoAtom)
  | externCall (sym : String) (args : List MonoAtom)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- LCNF Mono pure code block (let-bindings, join points, jumps, branches, returns). -/
inductive MonoCode where
  | letBind (v : MonoVar) (rhs : MonoRhs) (body : MonoCode)
  | jp (j : MonoVar) (params : List MonoVar) (jpBody : MonoCode) (body : MonoCode)
  | jmp (j : MonoVar) (args : List MonoAtom)
  | cases (scrut : MonoVar) (alts : List (Nat × List MonoVar × MonoCode))
      (default? : Option MonoCode)
  | ret (v : MonoVar)
  | unreach
  deriving Repr, Inhabited

/-- Top-level LCNF Mono declaration. -/
structure MonoDecl where
  name : Lean.Name
  params : List MonoVar
  body : MonoCode
  deriving Repr, Inhabited

/-- Standalone LCNF Mono program with a designated 1-parameter entrypoint. -/
structure MonoProgram where
  entry : Lean.Name
  decls : List MonoDecl
  deriving Repr, Inhabited

/-! ### Helper Lookup & Distinctness Predicates -/

/-- Look up the innermost enclosing join point `j` and return its parameter arity. -/
def lookupJp : List (MonoVar × Nat) → MonoVar → Option Nat
  | [], _ => none
  | (k, arity) :: rest, j => if k == j then some arity else lookupJp rest j

/-- Executable duplicate-free check on lists with decidable equality. -/
def allDistinct [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.contains x && allDistinct xs

theorem allDistinct_sound [BEq α] [LawfulBEq α] :
    ∀ (xs : List α), allDistinct xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨hNotIn, hRest⟩
    refine List.nodup_cons.mpr ⟨?_, allDistinct_sound xs hRest⟩
    intro hMem
    have hContains : xs.contains x = true := List.contains_iff_mem.mpr hMem
    rw [hContains] at hNotIn
    exact Bool.false_ne_true hNotIn.symm

/-! ### Declarative Well-Formedness (`MonoWF`) -/

/-- Well-formedness of an atomic operand under variable scope `vars`. -/
def MonoAtomWF (vars : List MonoVar) : MonoAtom → Prop
  | .var v => v ∈ vars
  | .lit _ => True
  | .erased => True

/-- Well-formedness of a `letBind` right-hand side under variable scope `vars`. -/
def MonoRhsWF (vars : List MonoVar) : MonoRhs → Prop
  | .atom a => MonoAtomWF vars a
  | .ctor _ args => ∀ a ∈ args, MonoAtomWF vars a
  | .proj _ src => src ∈ vars
  | .app _ args => ∀ a ∈ args, MonoAtomWF vars a
  | .externCall _ args => ∀ a ∈ args, MonoAtomWF vars a

mutual
/-- Declarative well-formedness of LCNF Mono code under variable scope `vars`
    and enclosing join-point scope `jps`. -/
def MonoCodeWF (vars : List MonoVar) (jps : List (MonoVar × Nat)) : MonoCode → Prop
  | .letBind v rhs body =>
    MonoRhsWF vars rhs ∧ MonoCodeWF (v :: vars) jps body
  | .jp j params jpBody body =>
    params.Nodup ∧
    MonoCodeWF (params ++ vars) jps jpBody ∧
    MonoCodeWF vars ((j, params.length) :: jps) body
  | .jmp j args =>
    lookupJp jps j = some args.length ∧ (∀ a ∈ args, MonoAtomWF vars a)
  | .cases scrut alts default? =>
    scrut ∈ vars ∧ MonoAltsWF vars jps alts ∧ MonoDefaultWF vars jps default?
  | .ret v => v ∈ vars
  | .unreach => True

/-- Well-formedness of `cases` alternatives: distinct binders and scoped branch bodies. -/
def MonoAltsWF (vars : List MonoVar) (jps : List (MonoVar × Nat)) :
    List (Nat × List MonoVar × MonoCode) → Prop
  | [] => True
  | (_, altParams, altBody) :: rest =>
    altParams.Nodup ∧
    MonoCodeWF (altParams ++ vars) jps altBody ∧
    MonoAltsWF vars jps rest

/-- Well-formedness of an optional `cases` default branch. -/
def MonoDefaultWF (vars : List MonoVar) (jps : List (MonoVar × Nat)) :
    Option MonoCode → Prop
  | none => True
  | some body => MonoCodeWF vars jps body
end

theorem monoAltsWF_iff (vars : List MonoVar) (jps : List (MonoVar × Nat))
    (alts : List (Nat × List MonoVar × MonoCode)) :
    MonoAltsWF vars jps alts ↔
      ∀ alt ∈ alts, alt.2.1.Nodup ∧ MonoCodeWF (alt.2.1 ++ vars) jps alt.2.2 := by
  induction alts with
  | nil =>
    simp [MonoAltsWF]
  | cons alt rest ih =>
    rcases alt with ⟨tag, altParams, altBody⟩
    simp only [MonoAltsWF, List.mem_cons, forall_eq_or_imp, ih, and_assoc]

/-- Declarative well-formedness of a top-level declaration. -/
def MonoDeclWF (d : MonoDecl) : Prop :=
  d.params.Nodup ∧ MonoCodeWF d.params [] d.body

/-- Declarative well-formedness of an LCNF Mono program:
    distinct declaration names, a 1-parameter `entry`, and well-formed declarations. -/
def MonoWF (m : MonoProgram) : Prop :=
  (m.decls.map (·.name)).Nodup ∧
  (∃ d ∈ m.decls, d.name = m.entry ∧ d.params.length = 1) ∧
  (∀ d ∈ m.decls, MonoDeclWF d)

/-! ### Executable Checker (`checkMonoProgram`) & Soundness -/

/-- Executable scope check for an atomic operand. -/
def checkMonoAtom (vars : List MonoVar) : MonoAtom → Bool
  | .var v => vars.contains v
  | .lit _ => true
  | .erased => true

/-- Executable scope check for a `letBind` right-hand side. -/
def checkMonoRhs (vars : List MonoVar) : MonoRhs → Bool
  | .atom a => checkMonoAtom vars a
  | .ctor _ args => args.all (checkMonoAtom vars)
  | .proj _ src => vars.contains src
  | .app _ args => args.all (checkMonoAtom vars)
  | .externCall _ args => args.all (checkMonoAtom vars)

mutual
/-- Executable well-formedness check for LCNF Mono code. -/
def checkMonoCode (vars : List MonoVar) (jps : List (MonoVar × Nat)) : MonoCode → Bool
  | .letBind v rhs body =>
    checkMonoRhs vars rhs && checkMonoCode (v :: vars) jps body
  | .jp j params jpBody body =>
    allDistinct params &&
    checkMonoCode (params ++ vars) jps jpBody &&
    checkMonoCode vars ((j, params.length) :: jps) body
  | .jmp j args =>
    (lookupJp jps j == some args.length) && args.all (checkMonoAtom vars)
  | .cases scrut alts default? =>
    vars.contains scrut &&
    checkMonoAlts vars jps alts &&
    checkMonoDefault vars jps default?
  | .ret v => vars.contains v
  | .unreach => true

/-- Executable well-formedness check for `cases` alternatives. -/
def checkMonoAlts (vars : List MonoVar) (jps : List (MonoVar × Nat)) :
    List (Nat × List MonoVar × MonoCode) → Bool
  | [] => true
  | (_, altParams, altBody) :: rest =>
    allDistinct altParams &&
    checkMonoCode (altParams ++ vars) jps altBody &&
    checkMonoAlts vars jps rest

/-- Executable well-formedness check for an optional `cases` default branch. -/
def checkMonoDefault (vars : List MonoVar) (jps : List (MonoVar × Nat)) :
    Option MonoCode → Bool
  | none => true
  | some body => checkMonoCode vars jps body
end

/-- Executable well-formedness check for a top-level declaration. -/
def checkMonoDecl (d : MonoDecl) : Bool :=
  allDistinct d.params && checkMonoCode d.params [] d.body

/-- Executable well-formedness check for an LCNF Mono program. -/
def checkMonoProgram (m : MonoProgram) : Bool :=
  allDistinct (m.decls.map (·.name)) &&
  m.decls.any (fun d => d.name == m.entry && d.params.length == 1) &&
  m.decls.all checkMonoDecl

theorem checkMonoAtom_sound (vars : List MonoVar) (a : MonoAtom)
    (h : checkMonoAtom vars a = true) : MonoAtomWF vars a := by
  cases a with
  | var v => exact List.contains_iff_mem.mp h
  | lit _ => trivial
  | erased => trivial

private theorem checkMonoArgs_sound (vars : List MonoVar) (args : List MonoAtom)
    (h : args.all (checkMonoAtom vars) = true) : ∀ a ∈ args, MonoAtomWF vars a :=
  fun a ha => checkMonoAtom_sound vars a (List.all_eq_true.mp h a ha)

theorem checkMonoRhs_sound (vars : List MonoVar) (rhs : MonoRhs)
    (h : checkMonoRhs vars rhs = true) : MonoRhsWF vars rhs := by
  cases rhs with
  | atom a => exact checkMonoAtom_sound vars a h
  | ctor _ args => exact checkMonoArgs_sound vars args h
  | proj _ _ => exact List.contains_iff_mem.mp h
  | app _ args => exact checkMonoArgs_sound vars args h
  | externCall _ args => exact checkMonoArgs_sound vars args h

mutual
theorem checkMonoCode_sound (vars : List MonoVar) (jps : List (MonoVar × Nat)) :
    ∀ (c : MonoCode), checkMonoCode vars jps c = true → MonoCodeWF vars jps c
  | .letBind v rhs body, h => by
    simp only [checkMonoCode, Bool.and_eq_true] at h
    exact ⟨checkMonoRhs_sound vars rhs h.1, checkMonoCode_sound (v :: vars) jps body h.2⟩
  | .jp j params jpBody body, h => by
    simp only [checkMonoCode, Bool.and_eq_true] at h
    refine ⟨allDistinct_sound params h.1.1, ?_, ?_⟩
    · exact checkMonoCode_sound (params ++ vars) jps jpBody h.1.2
    · exact checkMonoCode_sound vars ((j, params.length) :: jps) body h.2
  | .jmp j args, h => by
    simp only [checkMonoCode, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1, checkMonoArgs_sound vars args h.2⟩
  | .cases scrut alts default?, h => by
    simp only [checkMonoCode, Bool.and_eq_true] at h
    refine ⟨List.contains_iff_mem.mp h.1.1, ?_, ?_⟩
    · exact checkMonoAlts_sound vars jps alts h.1.2
    · exact checkMonoDefault_sound vars jps default? h.2
  | .ret v, h => List.contains_iff_mem.mp h
  | .unreach, _ => trivial

theorem checkMonoAlts_sound (vars : List MonoVar) (jps : List (MonoVar × Nat)) :
    ∀ (alts : List (Nat × List MonoVar × MonoCode)),
      checkMonoAlts vars jps alts = true → MonoAltsWF vars jps alts
  | [], _ => trivial
  | (_, altParams, altBody) :: rest, h => by
    simp only [checkMonoAlts, Bool.and_eq_true] at h
    refine ⟨allDistinct_sound altParams h.1.1, ?_, ?_⟩
    · exact checkMonoCode_sound (altParams ++ vars) jps altBody h.1.2
    · exact checkMonoAlts_sound vars jps rest h.2

theorem checkMonoDefault_sound (vars : List MonoVar) (jps : List (MonoVar × Nat)) :
    ∀ (d? : Option MonoCode), checkMonoDefault vars jps d? = true → MonoDefaultWF vars jps d?
  | none, _ => trivial
  | some body, h => checkMonoCode_sound vars jps body h
end

theorem checkMonoDecl_sound (d : MonoDecl) (h : checkMonoDecl d = true) : MonoDeclWF d := by
  simp only [checkMonoDecl, Bool.and_eq_true] at h
  exact ⟨allDistinct_sound d.params h.1, checkMonoCode_sound d.params [] d.body h.2⟩

/-- Soundness of the executable LCNF Mono well-formedness checker. -/
theorem checkMonoProgram_sound (m : MonoProgram) (h : checkMonoProgram m = true) : MonoWF m := by
  simp only [checkMonoProgram, Bool.and_eq_true] at h
  rcases h with ⟨⟨hNames, hEntry⟩, hDecls⟩
  refine ⟨allDistinct_sound (m.decls.map (·.name)) hNames, ?_, ?_⟩
  · rcases List.any_eq_true.mp hEntry with ⟨d, hdMem, hdProp⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hdProp
    exact ⟨d, hdMem, hdProp.1, hdProp.2⟩
  · intro d hdMem
    exact checkMonoDecl_sound d (List.all_eq_true.mp hDecls d hdMem)

/-! ### Concrete Non-Vacuity & Rejection Witnesses -/

/-- Closed literal program: `entry(p) := let x := 42 in ret x`. -/
def closedLiteralProg : MonoProgram :=
  { entry := `entry
    decls := [{
      name := `entry
      params := [0]
      body := .letBind 1 (.atom (.lit (.nat 42))) (.ret 1)
    }] }

/-- Program referencing an unbound variable `99` in `ret`. -/
def unboundVarProg : MonoProgram :=
  { entry := `entry
    decls := [{
      name := `entry
      params := [0]
      body := .ret 99
    }] }

/-- Program containing a `jmp` whose argument count mismatches the `jp` arity. -/
def badJmpArityProg : MonoProgram :=
  { entry := `entry
    decls := [{
      name := `entry
      params := [0]
      body := .jp 1 [2, 3] (.ret 2) (.jmp 1 [.var 0])
    }] }

/-- Non-vacuity witness: a closed literal declaration is accepted and hence `MonoWF`. -/
theorem witness_mono_closed_literal_ok :
    checkMonoProgram closedLiteralProg = true ∧ MonoWF closedLiteralProg := by
  have hCheck : checkMonoProgram closedLiteralProg = true := by decide
  exact ⟨hCheck, checkMonoProgram_sound closedLiteralProg hCheck⟩

/-- Rejection witness: an unbound variable reference fails `checkMonoProgram`. -/
theorem witness_mono_unbound_var_rejected :
    checkMonoProgram unboundVarProg = false := by
  decide

/-- Rejection witness: a `jmp` with mismatched arity fails `checkMonoProgram`. -/
theorem witness_mono_bad_jmp_arity_rejected :
    checkMonoProgram badJmpArityProg = false := by
  decide

end LeanSVM.Compiler.LowerSource

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerSource."
