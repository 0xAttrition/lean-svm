import LeanSVM.Compiler.LowerLayout
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler.LowerHelpers.Support

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerValue LeanSVM.Compiler.LowerLayout
open LeanSVM.Compiler.ProgramRefinement

attribute [local instance] instDecidableEqVarRep instDecidableEqMonoCode

/-- Symbolic parallel bindings use the same last-binding-wins convention as both machines. -/
def bindReps : VarMap → List Nat → List VarRep → Option VarMap
  | m, [], [] => some m
  | m, p :: ps, r :: rs => bindReps ((p, r) :: m) ps rs
  | _, _, _ => none

def word (st : IRState) : VarRep → UInt64
  | .reg r => st.vregs r
  | .constScalar c => c
  | _ => 0

def value (st : IRState) (r : VarRep) : MonoVal :=
  match r with
  | .erased => .erased
  | _ => .scalar (word st r)

def symbolicEnv (st : IRState) (m : VarMap) : MonoEnv :=
  ⟨fun v => (m.lookup? v).map (value st), []⟩

theorem symbolic_bind (st : IRState) (m : VarMap) (p : Nat) (r : VarRep) :
    (symbolicEnv st m).bind p (value st r) = symbolicEnv st ((p, r) :: m) := by
  unfold symbolicEnv MonoEnv.bind
  congr 1
  funext v
  by_cases h : v = p
  · simp [VarMap.lookup?, h]
  · simp [VarMap.lookup?, h, Ne.symm h]

theorem bind_source (st : IRState) {m ps rs bs}
    (h : bindReps m ps rs = some bs) :
    bindAll (symbolicEnv st m) ps (rs.map (value st)) = some (symbolicEnv st bs) := by
  induction ps generalizing m rs with
  | nil =>
    cases rs
    · cases h
      rfl
    · contradiction
  | cons p ps ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      simpa only [List.map_cons, bindAll, symbolic_bind] using ih h

theorem bind_regs (st base : IRState) {m ps rs bs}
    (hm : ∀ r, base.vregs r = word st ((m.lookup? r).getD (.constScalar 0)))
    (h : bindReps m ps rs = some bs) :
    ∀ r, (bindParallelVals base (ps.zip (rs.map (word st)))).vregs r =
      word st ((bs.lookup? r).getD (.constScalar 0)) := by
  induction ps generalizing m rs base with
  | nil =>
    cases rs
    · cases h
      exact hm
    · contradiction
  | cons p ps ih =>
    cases rs with
    | nil => contradiction
    | cons a rs =>
      apply ih (base := base.setVReg p (word st a)) (m := (p, a) :: m) ?_ h
      intro r
      by_cases he : r = p
      · simp [IRState.setVReg, VarMap.lookup?, he]
      · simp [IRState.setVReg, VarMap.lookup?, he, Ne.symm he, hm]

/-- An erased argument consumes a source parameter only. Scalar arguments consume exactly one
    IR parameter and must refer to the register at the same argument position. -/
def argumentReps (m : VarMap) : List MonoAtom → List VReg → Option (List VarRep)
  | [], [] => some []
  | a :: args, regs =>
    if ValueRel m a .erased then
      (argumentReps m args regs).map (.erased :: ·)
    else match regs with
      | r :: regs =>
        if ValueRel m a (.reg r) then
          (argumentReps m args regs).map (.reg r :: ·)
        else none
      | [] => none
  | _, _ => none

theorem arguments_sound {m : VarMap} {env : MonoEnv} {st : IRState}
    (hm : ∀ p ∈ m, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    {args regs rs} (h : argumentReps m args regs = some rs) :
    evalAtoms env args = some (rs.map (value st)) := by
  induction args generalizing regs rs with
  | nil =>
    cases regs
    · cases h
      rfl
    · contradiction
  | cons a args ih =>
    simp only [argumentReps] at h
    split at h
    next he =>
      obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨v, hv, hv'⟩ := value_sound hm he
      have heq : v = .erased := by
        cases v
        all_goals simp_all [VarRep.Matches]
      simp [evalAtoms, hv, heq, ih ht, value]
    next =>
      split at h
      next r regs =>
        split at h
        next he =>
          obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨v, hv, hv'⟩ := value_sound hm he
          have heq : v = .scalar (st.vregs r) := by
            cases v
            all_goals simp_all [VarRep.Matches]
          simp [evalAtoms, hv, heq, ih ht, value, word]
        next => contradiction
      next => contradiction

theorem value_word (st : IRState) {r : VarRep} (h : r ≠ .erased) :
    value st r = .scalar (word st r) := by
  cases r
  all_goals simp_all [value]

theorem matches_mem (st : IRState) (m : UInt64 → UInt8) (rep : VarRep) :
    ∀ v, rep.Matches st v → rep.Matches (st.setMem m) v := by
  induction rep using VarRep.rec
    (motive_2 := fun rs => ∀ vs, VarRep.MatchesList st rs vs →
      VarRep.MatchesList (st.setMem m) rs vs)
  all_goals intros
  all_goals rename_i v h
  all_goals cases v
  all_goals simp_all [VarRep.Matches, VarRep.MatchesList, IRState.setMem]
  all_goals rfl

theorem jp_mem {ctx : LowerCtx} {roots} {jps} {st : IRState}
    (h : JpEnvRel ctx roots jps st) (m : UInt64 → UInt8) : JpEnvRel ctx roots jps (st.setMem m) := by
  induction h with
  | mk hv hj ih =>
    refine .mk ?_ ih
    intro q hq
    obtain ⟨jp, n, hf, hn, hb, hp, hm⟩ := hv q hq
    refine ⟨jp, n, hf, hn, hb, hp, ?_⟩
    intro p hp he
    obtain ⟨v, hv, hr⟩ := hm p hp he
    exact ⟨v, hv, matches_mem _ m p.2 v hr⟩

end LeanSVM.Compiler.LowerHelpers.Support

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerHelpers.Support."
