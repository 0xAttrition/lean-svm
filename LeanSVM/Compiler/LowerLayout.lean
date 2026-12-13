import LeanSVM.Compiler.LowerValue
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler.LowerLayout

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerValue

attribute [local instance] instDecidableEqVarRep instDecidableEqMonoCode

/-- Pointwise atom validation, including exact arity. -/
def checkFields (m : VarMap) : List MonoAtom → List VarRep → Bool
  | [], [] => true
  | a :: args, r :: reps => decide (ValueRel m a r) && checkFields m args reps
  | _, _ => false

/-- A layout result is determined entirely by the source and finite representation map. -/
def checkResult (m : VarMap) (rhs : MonoRhs) (rep : VarRep) : Bool :=
  match rhs, rep with
  | .ctor tag args, .ctorTag t fs => tag == t && checkFields m args fs
  | .proj idx src, _ =>
    match m.lookup? src with
    | some (.ctorTag _ fs) => decide (fs[idx]? = some rep)
    | _ => false
  | _, _ => false

private def isLayout : MonoRhs → Bool
  | .ctor .. | .proj .. => true
  | _ => false

/-- Constructor fields may already live in registers. Projection may additionally copy a field
    into a fresh register. Every retained variable and captured join point survives the write. -/
def checkLayout (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .layout && match n.srcCode, n.succs with
  | .letBind dst rhs body, [j] =>
    isLayout rhs && match ctx.cert.nodes[j]? with
    | none => false
    | some s =>
      match action? ctx n s with
      | none => false
      | some act =>
        decide (∃ p ∈ s.varMap, p.1 = dst) && decide (s.srcCode = body) &&
        decide (Flow n s) &&
        decide (∀ q ∈ s.jpMap, q ∈ n.jpMap) &&
        (match act.write with
        | none => true
        | some r => decide (jpProtected ctx r s.jpMap)) &&
        s.varMap.all (fun p =>
          if p.1 = dst then
            match act.write with
            | none => checkResult n.varMap rhs p.2
            | some r => (decide (p.2 = .reg r) && checkResult n.varMap rhs act.input) ||
                (checkResult n.varMap rhs p.2 && avoids r p.2)
          else decide (p ∈ n.varMap) &&
            match act.write with
            | none => true
            | some r => avoids r p.2)
  | _, _ => false

private theorem fields_sound {m : VarMap} {env : MonoEnv} {st : IRState}
    (hm : ∀ p ∈ m, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    {args fs} (h : checkFields m args fs = true) :
    ∃ vs, evalAtoms env args = some vs ∧ VarRep.MatchesList st fs vs := by
  induction args generalizing fs with
  | nil =>
    cases fs
    · exact ⟨[], rfl, True.intro⟩
    · simp [checkFields] at h
  | cons a args ih =>
    cases fs with
    | nil => simp [checkFields] at h
    | cons r fs =>
      obtain ⟨ha, hs⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨v, hv, hr⟩ := value_sound hm (of_decide_eq_true ha)
      obtain ⟨vs, hvs, hrs⟩ := ih hs
      exact ⟨v :: vs, by simp [evalAtoms, hv, hvs], hr, hrs⟩

private theorem field_sound {st : IRState} {fs vs : List _} {idx : Nat} {rep : VarRep}
    (hm : VarRep.MatchesList st fs vs) (hi : fs[idx]? = some rep) :
    ∃ v, vs[idx]? = some v ∧ rep.Matches st v := by
  induction fs generalizing vs idx with
  | nil => simp at hi
  | cons r fs ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      cases idx with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst rep
        exact ⟨v, rfl, hm.1⟩
      | succ idx => exact ih (vs := vs) hm.2 hi

private theorem result_sound {m : VarMap} {env : MonoEnv} {st : IRState}
    (hm : ∀ p ∈ m, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    {rhs rep} (h : checkResult m rhs rep = true) (ctx : LowerCtx) (mc : MonoMach) :
    ∃ v, evalRhs ctx.source ctx.rodata env mc rhs = .val v mc ∧ rep.Matches st v := by
  cases rhs with
  | ctor tag args =>
    cases rep
    all_goals try contradiction
    next t fs =>
      obtain ⟨ht, hf⟩ := Bool.and_eq_true_iff.mp h
      have ht' : tag = t := by simpa using ht
      subst t
      obtain ⟨vs, hv, hvs⟩ := fields_sound hm hf
      exact ⟨.ctor tag vs, by simp [evalRhs, hv], rfl, hvs⟩
  | proj idx src =>
    simp only [checkResult] at h
    split at h
    next tag fs he =>
      have hmem : (src, .ctorTag tag fs) ∈ m := by
        unfold VarMap.lookup? at he
        obtain ⟨p, hp, heq⟩ := Option.map_eq_some_iff.mp he
        have hp' := List.mem_of_find?_eq_some hp
        have hx := List.find?_some hp
        have hx' : p.1 = src := by simpa using hx
        have heq' : p = (src, .ctorTag tag fs) := Prod.ext hx' heq
        exact heq' ▸ hp'
      obtain ⟨v, hv, hmatch⟩ := hm _ hmem
      cases v
      all_goals try contradiction
      next t vs =>
        obtain ⟨w, hw, hr⟩ := field_sound hmatch.2 (of_decide_eq_true h)
        exact ⟨w, by simp [evalRhs, hv, hw], hr⟩
    next => contradiction
  | atom => contradiction
  | app => contradiction
  | externCall => contradiction

private theorem layout_pure {rhs : MonoRhs} (h : isLayout rhs = true)
    (ctx : LowerCtx) (env : MonoEnv) (mc : MonoMach) :
    (∀ v mc', evalRhs ctx.source ctx.rodata env mc rhs = .val v mc' → mc' = mc) ∧
    (∀ cb e', evalRhs ctx.source ctx.rodata env mc rhs ≠ .call cb e') := by
  cases rhs
  all_goals simp only [isLayout] at h
  all_goals try contradiction
  all_goals simp only [evalRhs]
  all_goals split
  all_goals try split
  all_goals simp

/-- Accepted layout bindings simulate a source step and preserve the live environment. -/
theorem checkLayout_sound : RuleSound checkLayout := by
  intro ctx n h
  simp only [checkLayout, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  next dst rhs body j hcode hsucc =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hkind, h⟩ := h
    split at h
    next => contradiction
    next s hn =>
      split at h
      next => contradiction
      next act ha =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨⟨⟨_, hbody⟩, hdepth⟩, hjps⟩, hwrite⟩, hvars⟩ := h
        intro ks x ms ic cs hrel
        obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩,
          hm, hh, hsp, hro, hv, hj⟩ := hrel
        subst ms
        rw [hc, hcode]
        refine ⟨?_, ?_⟩
        · intro y hstep
          cases hstep
        · intro code' env' k' mc' hstep
          cases hstep with
          | letVal heval =>
            rename_i val
            have hmc : mc' = mc := (layout_pure hkind ctx env mc).1 _ _ heval
            subst mc'
            obtain ⟨hf', hb', hseg⟩ := action_run ha ic blk hf hb hblk hstmts
            refine ⟨j, by simp [hsucc], s, ks, _, cs, hn, StackSegs.of_segs hseg cs, ?_⟩
            refine ⟨body, env.bind dst val, k, mc, rfl, hbody.symm, hdepth.move hk, hdepth.depth hd, hf', hb',
              ⟨blk, hblk, rfl⟩, ?_, hh, ?_, ?_, ?_, ?_⟩
            · cases act
              all_goals exact hm
            · cases act
              all_goals exact hsp
            · cases act
              all_goals exact hro
            · intro p hp
              have hpv := hvars p hp
              by_cases he : p.1 = dst
              · simp only [he, ↓reduceIte] at hpv
                refine ⟨val, by simp [MonoEnv.bind, he], ?_⟩
                cases hw : act.write with
                | none =>
                  rw [hw] at hpv
                  obtain ⟨v, hev, hmatch⟩ := result_sound hv hpv ctx mc
                  have heq := RhsOut.val.inj (hev.symm.trans heval)
                  obtain ⟨rfl, _⟩ := heq
                  cases act
                  all_goals simp_all [Action.write, Action.apply]
                | some r =>
                  rw [hw] at hpv
                  obtain hreg | hstatic := Bool.or_eq_true_iff.mp hpv
                  · obtain ⟨hpreg, hinput⟩ := Bool.and_eq_true_iff.mp hreg
                    rw [of_decide_eq_true hpreg]
                    obtain ⟨v, hev, hmatch⟩ := result_sound hv hinput ctx mc
                    have heq := RhsOut.val.inj (hev.symm.trans heval)
                    obtain ⟨rfl, _⟩ := heq
                    exact action_matches act ic.st r _ hw hmatch
                  · obtain ⟨hresult, hav⟩ := Bool.and_eq_true_iff.mp hstatic
                    obtain ⟨v, hev, hmatch⟩ := result_sound hv hresult ctx mc
                    have heq := RhsOut.val.inj (hev.symm.trans heval)
                    obtain ⟨rfl, _⟩ := heq
                    apply action_preserves act ic.st p.2 _ ?_ hmatch
                    rw [hw]
                    exact hav
              · simp only [he, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hpv
                obtain ⟨v, hev, hmatch⟩ := hv p hpv.1
                refine ⟨v, by simpa [MonoEnv.bind, he] using hev, ?_⟩
                apply action_preserves act ic.st p.2 v ?_ hmatch
                cases hw : act.write
                · trivial
                · simpa [hw] using hpv.2
            · have hj' := jp_subset hjps hj
              cases act with
              | zero => exact hj'
              | imm r v =>
                simp only [Action.write, decide_eq_true_eq] at hwrite
                exact jp_write hwrite hj' v
              | mov r t =>
                simp only [Action.write, decide_eq_true_eq] at hwrite
                exact jp_write hwrite hj' (ic.st.vregs t)
          | letCall heval => exact False.elim ((layout_pure hkind ctx env mc).2 _ _ heval)
  next => contradiction

/-- `Option.some 9`, then `Prod.mk 7 option`, followed by both projections. -/
def roundtripCode : MonoCode :=
  .letBind 1 (.ctor 1 [.lit (.uint64 9)])
    (.letBind 2 (.ctor 0 [.lit (.uint64 7), .var 1])
      (.letBind 3 (.proj 0 2) (.letBind 4 (.proj 1 2) (.ret 3))))

def optionRep : VarRep := .ctorTag 1 [.constScalar 9]
def productRep : VarRep := .ctorTag 0 [.constScalar 7, optionRep]

private def layoutNode (id : Nat) (code : MonoCode) (vars : VarMap) : LowerNode :=
  { id := id, srcCode := code, irLoc := ⟨none, 0, 0⟩, varMap := vars, jpMap := []
    callDepth? := some 0, rule := .layout, succs := [id + 1] }

def roundtripNodes : Array LowerNode := #[
  layoutNode 0 roundtripCode [],
  layoutNode 1 (.letBind 2 (.ctor 0 [.lit (.uint64 7), .var 1])
    (.letBind 3 (.proj 0 2) (.letBind 4 (.proj 1 2) (.ret 3)))) [(1, optionRep)],
  layoutNode 2 (.letBind 3 (.proj 0 2) (.letBind 4 (.proj 1 2) (.ret 3)))
    [(2, productRep), (1, optionRep)],
  layoutNode 3 (.letBind 4 (.proj 1 2) (.ret 3))
    [(3, .constScalar 7), (2, productRep)],
  layoutNode 4 (.ret 3) [(4, optionRep), (3, .constScalar 7)]]

def roundtripCtx : LowerCtx :=
  { valueContext roundtripNodes[0] roundtripNodes[1] #[] with
    source := mkProg roundtripCode
    cert := { nodes := roundtripNodes, entry := 0, helpers := #[] } }

/-- All four bindings are checked by kernel reduction, including the nested constructor. -/
theorem roundtrip_ok :
    checkLayout roundtripCtx roundtripNodes[0] = true ∧
    checkLayout roundtripCtx roundtripNodes[1] = true ∧
    checkLayout roundtripCtx roundtripNodes[2] = true ∧
    checkLayout roundtripCtx roundtripNodes[3] = true := by decide

theorem roundtrip_simulation :
    NodeSimulation roundtripCtx roundtripNodes[0] ∧
    NodeSimulation roundtripCtx roundtripNodes[1] ∧
    NodeSimulation roundtripCtx roundtripNodes[2] ∧
    NodeSimulation roundtripCtx roundtripNodes[3] :=
  ⟨checkLayout_sound _ _ roundtrip_ok.1, checkLayout_sound _ _ roundtrip_ok.2.1,
    checkLayout_sound _ _ roundtrip_ok.2.2.1, checkLayout_sound _ _ roundtrip_ok.2.2.2⟩

/-- The source witness is reachable and projects the original scalar back out. -/
theorem roundtrip_halts (x : Input) :
    MonoHalts roundtripCtx.source [] x ⟨7, x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  exact .step (.retTop rfl) (.refl _)

def swappedSucc : LowerNode :=
  { roundtripNodes[3] with varMap := [(3, optionRep), (2, productRep)] }

theorem swapped_projection_rejected :
    checkLayout (valueContext roundtripNodes[2] swappedSucc #[])
      { roundtripNodes[2] with succs := [1] } = false := by decide

def wrongTagSucc : LowerNode :=
  { roundtripNodes[1] with varMap := [(1, .ctorTag 0 [.constScalar 9])] }

theorem wrong_tag_rejected :
    checkLayout (valueContext roundtripNodes[0] wrongTagSucc #[]) roundtripNodes[0] = false := by
  decide

/-- A register-backed field can be projected into a fresh register with one move. -/
def copyNode : LowerNode :=
  layoutNode 0 (.letBind 3 (.proj 0 2) (.ret 3)) [(2, .ctorTag 0 [.reg 1])]

def copySucc : LowerNode :=
  { layoutNode 1 (.ret 3) [(3, .reg 2), (2, .ctorTag 0 [.reg 1])] with
    irLoc := ⟨none, 0, 1⟩ }

theorem copy_ok : checkLayout (valueContext copyNode copySucc #[.mov 2 1]) copyNode = true := by
  simp [checkLayout, valueContext, copyNode, copySucc, layoutNode, isLayout, action?,
    IRLoc.func?, findBlock?, Action.write, Action.input, checkResult, VarMap.lookup?,
    avoids, jpProtected, jpClosure]
  decide

theorem copy_simulation : NodeSimulation (valueContext copyNode copySucc #[.mov 2 1]) copyNode :=
  checkLayout_sound _ _ copy_ok

/-- Packing retains an already materialized field without emitting another instruction. -/
def registerPack : LowerNode :=
  layoutNode 0 (.letBind 2 (.ctor 0 [.var 0]) (.ret 2)) [(0, .reg 1)]

def registerPackSucc : LowerNode :=
  layoutNode 1 (.ret 2) [(2, .ctorTag 0 [.reg 1]), (0, .reg 1)]

theorem register_pack_ok :
    checkLayout (valueContext registerPack registerPackSucc #[]) registerPack = true := by decide

theorem register_pack_simulation :
    NodeSimulation (valueContext registerPack registerPackSucc #[]) registerPack :=
  checkLayout_sound _ _ register_pack_ok

theorem out_of_bounds_rejected :
    checkLayout (valueContext copyNode copySucc #[.mov 2 1])
      { copyNode with srcCode := .letBind 3 (.proj 1 2) (.ret 3) } = false := by decide

theorem live_field_clobber_rejected :
    checkLayout (valueContext copyNode
      { copySucc with varMap := [(3, .reg 1), (2, .ctorTag 0 [.reg 1])] } #[.mov 1 1])
      copyNode = false := by
  simp [checkLayout, valueContext, copyNode, copySucc, layoutNode, isLayout, action?,
    IRLoc.func?, findBlock?, Action.write, Action.input, checkResult, VarMap.lookup?, avoids]

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerLayout."

end LeanSVM.Compiler.LowerLayout
