import LeanSVM.Compiler.LowerSemantics
import LeanSVM.Compiler.LowerCertificate
import LeanSVM.Compiler.LowerClockRelocate
import LeanSVM.Verify.Hygiene

/-!
Modular leaf lemmas for displaced clock pointer non-escape across atoms, RHS evaluations,
and variable maps (Step 98e3c, Ref #69, #70).
-/

namespace LeanSVM.Compiler.LowerClockNoEscape

open LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.LowerCertificate LeanSVM.Compiler.LowerClockRelocate

def atomAvoids (x : MonoVar) : MonoAtom → Bool
  | .var v => v != x
  | _ => true

def atomsAvoid (x : MonoVar) (as : List MonoAtom) : Bool :=
  as.all (atomAvoids x)

def rhsAvoids (x : MonoVar) : MonoRhs → Bool
  | .atom a => atomAvoids x a
  | .ctor _ as => atomsAvoid x as
  | .proj _ v => v != x
  | .app _ as => atomsAvoid x as
  | .externCall _ as => atomsAvoid x as

def varMapAvoids (x : MonoVar) (vm : VarMap) : Bool :=
  vm.all (fun p => p.1 != x)

def varMapAvoids_bind_irrel (vm : VarMap) (x : MonoVar) : Prop :=
  ∀ p ∈ vm, p.1 ≠ x

def clockLoadArgs (ptrVar : MonoVar) : List MonoAtom → Bool
  | [.var p, .lit (.uint64 0), _] => p == ptrVar
  | _ => false

def clockSyscallArgs (ptrVar : MonoVar) : List MonoAtom → Bool
  | [.var p, _] => p == ptrVar
  | _ => false

theorem evalAtom_bind_avoids (env : MonoEnv) (x : MonoVar) (v : MonoVal) (a : MonoAtom)
    (ha : atomAvoids x a = true) : evalAtom (env.bind x v) a = evalAtom env a := by
  cases a with
  | var y =>
    have hne : y ≠ x := by simpa [atomAvoids] using ha
    simp [evalAtom, MonoEnv.bind, hne]
  | _ => rfl

theorem evalAtoms_bind_avoids (env : MonoEnv) (x : MonoVar) (v : MonoVal) (as : List MonoAtom)
    (ha : atomsAvoid x as = true) : evalAtoms (env.bind x v) as = evalAtoms env as := by
  induction as with
  | nil => rfl
  | cons a rest ih =>
    simp only [atomsAvoid, List.all_cons, Bool.and_eq_true] at ha
    simp only [evalAtoms, evalAtom_bind_avoids env x v a ha.1, ih ha.2]

theorem evalRhs_bind_avoids (p : MonoProgram) (ro : MonoRodata) (env : MonoEnv)
    (mc : MonoMach) (x : MonoVar) (v : MonoVal) (rhs : MonoRhs)
    (hr : rhsAvoids x rhs = true) :
    evalRhs p ro (env.bind x v) mc rhs = evalRhs p ro env mc rhs := by
  cases rhs with
  | atom a =>
    simp only [rhsAvoids, atomAvoids] at hr
    simp only [evalRhs]
    have h := evalAtom_bind_avoids env x v a hr
    rw [h]
  | ctor tag args =>
    simp only [rhsAvoids, atomsAvoid] at hr
    simp only [evalRhs]
    have h := evalAtoms_bind_avoids env x v args hr
    rw [h]
  | proj idx src =>
    simp only [rhsAvoids] at hr
    simp only [evalRhs, MonoEnv.bind]
    have hne : src ≠ x := by simpa using hr
    simp [hne]
  | app fn args =>
    simp only [rhsAvoids, atomsAvoid] at hr
    simp only [evalRhs]
    have h := evalAtoms_bind_avoids env x v args hr
    rw [h]
  | externCall sym args =>
    simp only [rhsAvoids, atomsAvoid] at hr
    simp only [evalRhs]
    have h := evalAtoms_bind_avoids env x v args hr
    rw [h]

theorem varMapAvoids_bind_matches (vm : VarMap) (env : MonoEnv)
    (st : LeanSVM.Compiler.LowerProofs.IRState) (x : MonoVar) (v : MonoVal)
    (ha : varMapAvoids x vm = true)
    (hv : ∀ p ∈ vm, ∃ w, env.vars p.1 = some w ∧ p.2.Matches st w) :
    ∀ p ∈ vm, ∃ w, (env.bind x v).vars p.1 = some w ∧ p.2.Matches st w := by
  intro p hp
  have hne : p.1 ≠ x := by
    have h1 : ∀ (q : MonoVar × VarRep), q ∈ vm → (fun p => p.1 != x) q = true :=
      List.all_eq_true.mp ha
    have h2 := h1 p hp
    simp at h2
    exact h2
  obtain ⟨w, hw1, hw2⟩ := hv p hp
  refine ⟨w, ?_, hw2⟩
  show (env.bind x v).vars p.1 = some w
  simp [MonoEnv.bind, hne, hw1]

theorem varMapAvoids_iff (x : MonoVar) (vm : VarMap) :
    varMapAvoids x vm = true ↔ varMapAvoids_bind_irrel vm x := by
  unfold varMapAvoids varMapAvoids_bind_irrel
  rw [List.all_eq_true]
  constructor
  · intro h p hp
    have h1 := h p hp
    exact bne_iff_ne.mp h1
  · intro h p hp
    exact bne_iff_ne.mpr (h p hp)

theorem clockSyscallArgs_eval (env : MonoEnv) (ptrVar : MonoVar) (ptr : UInt64)
    (args : List MonoAtom)
    (harg : clockSyscallArgs ptrVar args = true)
    (hptr : env.vars ptrVar = some (.scalar ptr))
    (he : args.getLast?.bind (evalAtom env) = some .erased) :
    evalAtoms env args = some [.scalar ptr, .erased] := by
  cases args with
  | nil => simp [clockSyscallArgs] at harg
  | cons a rest =>
    cases a with
    | var p =>
      cases rest with
      | nil => simp [clockSyscallArgs] at harg
      | cons stAtom rest2 =>
        cases rest2 with
        | nil =>
          have hp : p = ptrVar := by simpa [clockSyscallArgs] using harg
          subst hp
          have he' : evalAtom env stAtom = some .erased := by simpa using he
          have hp' : evalAtom env (.var p) = some (.scalar ptr) := by simp [evalAtom, hptr]
          simp only [evalAtoms, hp', he']
          rfl
        | cons _ _ => simp [clockSyscallArgs] at harg
    | lit _ => simp [clockSyscallArgs] at harg
    | erased => simp [clockSyscallArgs] at harg

theorem clockLoadArgs_eval (env : MonoEnv) (ptrVar : MonoVar) (ptr : UInt64)
    (args : List MonoAtom)
    (harg : clockLoadArgs ptrVar args = true)
    (hptr : env.vars ptrVar = some (.scalar ptr))
    (he : args.getLast?.bind (evalAtom env) = some .erased) :
    evalAtoms env args = some [.scalar ptr, .scalar 0, .erased] := by
  cases args with
  | nil => simp [clockLoadArgs] at harg
  | cons a rest =>
    cases a with
    | var p =>
      cases rest with
      | nil => simp [clockLoadArgs] at harg
      | cons b rest2 =>
        cases b with
        | lit l =>
          cases l with
          | uint64 v =>
            cases rest2 with
            | nil => simp [clockLoadArgs] at harg
            | cons stAtom rest3 =>
              cases rest3 with
              | nil =>
                by_cases hv : v = 0
                · subst hv
                  have hp : p = ptrVar := by simpa [clockLoadArgs] using harg
                  subst hp
                  have he' : evalAtom env stAtom = some .erased := by simpa using he
                  have hp' : evalAtom env (.var p) = some (.scalar ptr) := by simp [evalAtom, hptr]
                  have hz' : evalAtom env (.lit (.uint64 0)) = some (.scalar 0) := rfl
                  simp only [evalAtoms, hp', hz', he']
                  rfl
                · simp [clockLoadArgs, hv] at harg
              | cons _ _ => simp [clockLoadArgs] at harg
          | nat _ | uint8 _ | uint16 _ | uint32 _ | bool _ | unit => simp [clockLoadArgs] at harg
        | var _ | erased => simp [clockLoadArgs] at harg
    | lit _ | erased => simp [clockLoadArgs] at harg

end LeanSVM.Compiler.LowerClockNoEscape

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerClockNoEscape."

#print axioms LeanSVM.Compiler.LowerClockNoEscape.evalAtom_bind_avoids
#print axioms LeanSVM.Compiler.LowerClockNoEscape.evalAtoms_bind_avoids
#print axioms LeanSVM.Compiler.LowerClockNoEscape.evalRhs_bind_avoids
#print axioms LeanSVM.Compiler.LowerClockNoEscape.varMapAvoids_bind_matches
#print axioms LeanSVM.Compiler.LowerClockNoEscape.varMapAvoids_iff
#print axioms LeanSVM.Compiler.LowerClockNoEscape.clockSyscallArgs_eval
#print axioms LeanSVM.Compiler.LowerClockNoEscape.clockLoadArgs_eval
