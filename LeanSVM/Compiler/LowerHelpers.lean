import LeanSVM.Compiler.LowerLayout
import LeanSVM.Compiler.LowerHelpersSupport
import LeanSVM.Verify.Hygiene
namespace LeanSVM.Compiler.LowerHelpers
open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerValue LeanSVM.Compiler.LowerLayout
open LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.LowerHelpers.Support
attribute [local instance] instDecidableEqVarRep instDecidableEqMonoCode
/-- A resume node records the destination and protects all retained caller values and closures. -/
def resumeSafe (ctx : LowerCtx) (n s : LowerNode) (dst : MonoVar) (rd : Option VReg) : Prop :=
  s.srcCode = (match n.srcCode with | .letBind _ _ b => b | c => c) ∧
  s.irLoc = { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 1 } ∧
  (s.callDepth? = none ∨ s.callDepth? = n.callDepth?) ∧
  (∀ q ∈ s.jpMap, q ∈ n.jpMap) ∧
  (∃ p ∈ s.varMap, p.1 = dst) ∧
  (∀ p ∈ s.varMap, if p.1 = dst then ∃ r, rd = some r ∧ p.2 = .reg r else p ∈ n.varMap) ∧
  (∀ r ∈ rd.toList,
    (∀ p ∈ s.varMap, p.1 ≠ dst → avoids r p.2 = true) ∧ jpProtected ctx r s.jpMap)

instance (ctx : LowerCtx) (n s : LowerNode) (dst : MonoVar) (rd : Option VReg) :
    Decidable (resumeSafe ctx n s dst rd) := by
  unfold resumeSafe
  infer_instance
/-- The payload register retains Bool evidence across a scalarized successful call. -/
def okResultRep (boolMode : Bool) (r : VReg) : VarRep :=
  if boolMode then .boolReg r else .reg r

/-- Extract the payload of a successful step with its erased state field. -/
def okPayload? : VarRep → Option VarRep
  | .ctorTag 0 [payload, .erased] => some payload
  | _ => none

/-- Check a scalar hardware return against the source payload and certified register facts. -/
def checkPayloadReturn (boolMode : Bool) (facts : List LowerRegFacts.RegFact)
    (rep : VarRep) (r : VReg) : Bool :=
  match rep with
  | .reg s => s == r && (!boolMode || decide (.isBit r ∈ facts))
  | .constScalar w => decide (.eqImm r w ∈ facts) && (!boolMode || (w == 0 || w == 1))
  | .ctorTag t [] => boolMode && decide (t ≤ 1) && decide (.eqImm r (UInt64.ofNat t) ∈ facts)
  | .boolReg s => s == r
  | _ => false

/-- Scalar mode cannot erase the constructor interpretation of an existing Bool register. -/
def payloadModeCompatible (boolMode : Bool) : VarRep → Bool
  | .boolReg _ => boolMode
  | _ => true

/-- The payload checker preserves the actual source value, including nullary Bool constructors. -/
theorem payloadReturn_sound {boolMode facts rep r st v}
    (hc : checkPayloadReturn boolMode facts rep r = true)
    (hmode : payloadModeCompatible boolMode rep = true)
    (hf : LowerRegFacts.FactsHold facts st) (hm : rep.Matches st v) :
    (okResultRep boolMode r).Matches st v := by
  cases rep with
  | reg s =>
    simp only [checkPayloadReturn, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨rfl, hb⟩ := hc
    cases v
    all_goals try simp [VarRep.Matches] at hm
    next w =>
      cases boolMode with
      | false => exact hm
      | true =>
        have hbit := hf (.isBit s) (of_decide_eq_true hb)
        exact ⟨hm, hm ▸ hbit⟩
  | constScalar w =>
    simp only [checkPayloadReturn, Bool.and_eq_true, decide_eq_true_eq] at hc
    have he := hf (.eqImm r w) hc.1
    cases v
    all_goals try simp [VarRep.Matches] at hm
    next val =>
      have hv : w = val := hm
      subst val
      cases boolMode
      · exact he
      · exact ⟨he, by simpa using hc.2⟩
  | boolReg s =>
    have he : s = r := by simpa [checkPayloadReturn] using hc
    have hb : boolMode = true := hmode
    simpa [he, hb, okResultRep] using hm
  | ctorTag t fs =>
    cases fs with
    | cons _ _ => simp [checkPayloadReturn] at hc
    | nil =>
      simp only [checkPayloadReturn, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨hb, ht⟩, he⟩ := hc
      have hr := hf (.eqImm r (UInt64.ofNat t)) he
      cases v
      all_goals try simp [VarRep.Matches] at hm
      next tag vs =>
        obtain ⟨rfl, hm⟩ := hm
        cases vs
        · rw [hb]
          exact ⟨rfl, ht, hr⟩
        · simp [VarRep.MatchesList] at hm
  | constNat _ => simp [checkPayloadReturn] at hc
  | erased => simp [checkPayloadReturn] at hc
  | joinedStep _ _ => simp [checkPayloadReturn] at hc
  | joinedPair _ _ _ => simp [checkPayloadReturn] at hc

/- Scalarized successful steps retain their erased state field. -/
def scalarizedOkResumeSafe (ctx : LowerCtx) (n s : LowerNode) (dst : MonoVar) (rd : Option VReg)
    (boolMode : Bool := false) (erasedMode : Bool := false) : Prop :=
  s.srcCode = (match n.srcCode with | .letBind _ _ b => b | c => c) ∧
  s.irLoc = { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 1 } ∧
  (s.callDepth? = none ∨ s.callDepth? = n.callDepth?) ∧
  (∀ q ∈ s.jpMap, q ∈ n.jpMap) ∧
  (∃ p ∈ s.varMap, p.1 = dst) ∧
  (∀ p ∈ s.varMap, if p.1 = dst then
    if erasedMode then p.2 = .ctorTag 0 [.erased, .erased]
    else ∃ r, rd = some r ∧ p.2 = .ctorTag 0 [okResultRep boolMode r, .erased]
    else p ∈ n.varMap) ∧
  (∀ r ∈ rd.toList,
    (∀ p ∈ s.varMap, p.1 ≠ dst → avoids r p.2 = true) ∧ jpProtected ctx r s.jpMap)

instance (ctx : LowerCtx) (n s : LowerNode) (dst : MonoVar) (rd : Option VReg)
    (boolMode erasedMode : Bool) :
    Decidable (scalarizedOkResumeSafe ctx n s dst rd boolMode erasedMode) := by
  unfold scalarizedOkResumeSafe
  infer_instance
/-- Exact declaration-to-label binding, positional scalar arguments, erased parameters,
    and both graph successors are checked using only finite syntax. -/
def checkHelperCall (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .helperCall && match n.srcCode, n.succs with
  | .letBind dst (.app fn args) _, [jc, jr] => Id.run do
    let some decl := findDecl ctx.source fn | return false
    let some f := n.irLoc.func? ctx.target | return false
    let some b := findBlock? f.blocks.toList n.irLoc.blockId | return false
    let .call rd lbl regs :: _ := b.stmts.toList.drop n.irLoc.stmtIdx | return false
    let some hf := findHelper? ctx.target.helpers.toList lbl | return false
    let some _cb := findBlock? hf.blocks.toList 0 | return false
    let some c := ctx.cert.nodes[jc]? | return false
    let some s := ctx.cert.nodes[jr]? | return false
    let some rs := argumentReps n.varMap args regs.toList | return false
    let some sm := bindReps [] decl.params rs | return false
    let some im := bindReps [] hf.params.toList (regs.toList.map VarRep.reg) | return false
    return ctx.cert.helpers.toList.any (fun hb =>
      decide (hb.declName = fn ∧ hb.helperLabel = lbl ∧ hb.entryNode = jc)) &&
      decide (hf.isEntry = false ∧ decl.params.length = args.length ∧ regs.size = hf.params.size ∧
      c.srcCode = decl.body ∧ c.irLoc = ⟨some lbl, 0, 0⟩ ∧
      (c.callDepth? = none ∨ c.callDepth? = n.callDepth?.map (· + 1)) ∧
      c.jpMap = [] ∧ c.kont.site = none ∧ Flow n s ∧ resumeSafe ctx n s dst rd ∧
      (∀ p ∈ decl.params, ∃ e ∈ c.varMap, e.1 = p) ∧
      (∀ p ∈ n.varMap, p.1 ≠ dst → p ∈ s.varMap) ∧ n.jpMap = s.jpMap) &&
      c.varMap.all (fun p => match p.2 with
        | .reg r => decide (sm.lookup? p.1 = some ((im.lookup? r).getD (.constScalar 0)) ∧
            (im.lookup? r).getD (.constScalar 0) ≠ .erased)
        | .erased => decide (sm.lookup? p.1 = some .erased)
        | _ => false)
  | _, _ => false
/-- Every accepted helper call pushes the real IR frame and establishes callee correspondence. -/
theorem checkHelperCall_sound : RuleSound checkHelperCall := by
  intro ctx n h
  simp only [checkHelperCall, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  all_goals try contradiction
  next dst fn args body jc jr hcode hsucc =>
    dsimp only [Id.run, Bind.bind, Pure.pure] at h
    split at h
    all_goals try contradiction
    rename_i decl hdecl
    split at h
    all_goals try contradiction
    rename_i f hf
    split at h
    all_goals try contradiction
    rename_i b hblk
    split at h
    all_goals try contradiction
    rename_i rd lbl regs rest hcall
    split at h
    all_goals try contradiction
    rename_i callee hhelper
    split at h
    all_goals try contradiction
    rename_i cb hcb
    split at h
    all_goals try contradiction
    rename_i c hc
    split at h
    all_goals try contradiction
    rename_i s hs
    split at h
    all_goals try contradiction
    rename_i rs hrs
    split at h
    all_goals try contradiction
    rename_i sm hsm
    split at h
    all_goals try contradiction
    rename_i im him
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨_, _, harity, hsize, hbody, hloc, hdepth, hj, hcsite, hflow, hresume, _⟩, hv⟩ := h
    intro ks x ms ic cs hrel
    obtain ⟨code, env, k, mc, hms, he, hk, hd, hfunc, hb,
      ⟨blk, hblock, hstmts⟩, hm, hh, hsp, hro, hvars, hjps⟩ := hrel
    have hff : f = ic.func := Option.some.inj (hf.symm.trans hfunc)
    subst f
    rw [← hb, hblock] at hblk
    have heq : b = blk := (Option.some.inj hblk).symm
    subst b
    have hcall' := hstmts.trans hcall
    have heval := arguments_sound hvars hrs
    have hbind := bind_source ic.st hsm
    change bindAll MonoEnv.empty decl.params (rs.map (value ic.st)) =
      some (symbolicEnv ic.st sm) at hbind
    have happ : evalRhs ctx.source ctx.rodata env mc (.app fn args) =
        .call decl.body (symbolicEnv ic.st sm) := by
      simp only [evalRhs, heval, hdecl, hbind]
    have hrest : rest = blk.stmts.toList.drop s.irLoc.stmtIdx := by
      rw [hresume.2.1]
      simp [List.drop_add_one_eq_tail_drop, hcall]
    have hresumeDepth : ∀ d, s.callDepth? = some d → ks.length = d := by
      intro d heq
      rcases hresume.2.2.1 with hz | hz
      · simp [hz] at heq
      · exact hd d (hz ▸ heq)
    have hk' : KontRel ctx x (calleeInit ic callee cb regs) c.kont (.call dst body env :: k)
        (⟨jr, rd⟩ :: ks) (ic :: cs) := by
      apply KontRel.start hcsite
      apply KontRel.cons hcall' hs
      · simpa [resumeSafe, hcode] using hresume.1
      · simpa [hresume.2.1, IRLoc.func?] using hfunc
      · simpa [hresume.2.1] using hb.symm
      · exact ⟨blk, hblock, hrest⟩
      · exact hsp
      · exact hro
      · intro p hp heq
        have hvp := hresume.2.2.2.2.2.1 p hp
        simp only [heq, ↓reduceIte] at hvp
        exact hvars p hvp
      · exact jp_subset hresume.2.2.2.1 hjps
      · exact hresumeDepth
      · intro p hp heq
        simpa only [heq, ↓reduceIte] using hresume.2.2.2.2.2.1 p hp
      · intro r hr
        have hr' : rd = some r := hr
        exact hresume.2.2.2.2.2.2 r (by simp [hr'])
      · exact hflow.move hk
    subst ms
    rw [he, hcode]
    refine ⟨?_, ?_⟩
    · intro y hstep
      cases hstep
    · intro code' env' k' mc' hstep
      cases hstep with
      | letVal heq => cases happ.symm.trans heq
      | letCall heq =>
        cases happ.symm.trans heq
        refine ⟨jc, by simp [hsucc], c, ⟨jr, rd⟩ :: ks,
          calleeInit ic callee cb regs, ic :: cs, hc,
          .step (.push hcall' hhelper (by simpa using hsize) hcb) (.refl _), ?_⟩
        refine ⟨_, _, _, _, rfl, hbody.symm, hk', ?_, ?_, ?_,
          ⟨cb, hcb, ?_⟩, ?_, hh, ?_, ?_, ?_, ?_⟩
        · intro d heq
          rcases hdepth with hz | hz
          · simp [hz] at heq
          · cases hn : n.callDepth? with
            | none => simp [hz, hn] at heq
            | some depth =>
              simp only [hn, Option.map_some] at hz
              have hdd := Option.some.inj (hz.symm.trans heq)
              simp [List.length_cons, hd depth hn, hdd]
        · simpa [hloc, IRLoc.func?, calleeInit] using hhelper
        · simp [hloc, calleeInit]
        · simp [hloc, calleeInit]
        · simpa [calleeInit, initFuncIRState] using hm
        · simpa [List.length_cons] using calleeInit_depth ic callee cb regs x ks.length hsp
        · simpa [calleeInit, initFuncIRState] using hro
        · intro p hp
          have hvp := hv p hp
          cases hr : p.2 with
          | reg r =>
            simp only [hr, decide_eq_true_eq] at hvp
            refine ⟨value ic.st ((im.lookup? r).getD (.constScalar 0)), ?_, ?_⟩
            · simp [symbolicEnv, hvp.1]
            · rw [value_word ic.st hvp.2]
              have hi := bind_regs ic.st
                { vregs := fun _ => 0, mem := ic.st.mem,
                  stackPtr := ic.st.stackPtr + 4096,
                  rodataBase := ic.st.rodataBase, rodataBytes := ic.st.rodataBytes }
                (m := []) (ps := callee.params.toList)
                (rs := regs.toList.map VarRep.reg) (by
                  intro reg
                  rfl) him r
              simpa [calleeInit, initFuncIRState, VarRep.Matches,
                List.map_map, Function.comp_def, word] using hi
          | erased =>
            simp only [hr, decide_eq_true_eq] at hvp
            exact ⟨.erased, by simp [symbolicEnv, hvp, value], True.intro⟩
          | constScalar => simp [hr] at hvp
          | constNat => simp [hr] at hvp
          | boolReg => simp [hr] at hvp
          | joinedStep => simp [hr] at hvp
          | joinedPair => simp [hr] at hvp
          | ctorTag => simp [hr] at hvp
        · rw [hj]
          exact JpEnvRel.nil _ _ _
/-- Only a scalar register or its immediate materialization may feed a helper return. -/
def returnSite? (ctx : LowerCtx) (n : LowerNode) (v : MonoVar) : Option (VReg × Action) := do
  let f ← n.irLoc.func? ctx.target
  let b ← findBlock? f.blocks.toList n.irLoc.blockId
  let .ret r := b.term | none
  match b.stmts.toList.drop n.irLoc.stmtIdx with
  | [] => if (v, .reg r) ∈ n.varMap then some (r, .zero) else none
  | [.constImm d c] =>
    if d = r ∧ (v, .constScalar c) ∈ n.varMap then some (r, .imm d c) else none
  | _ => none
/-- Canonical replay edges take a linear equality check before the general coverage test. -/
def canonicalReturnCoverage (size : Nat) (succs : List Nat) : Bool :=
  succs == List.range size || (List.range size).all (succs.contains ·)

@[simp] theorem canonicalReturnCoverage_iff (size : Nat) (succs : List Nat) :
    canonicalReturnCoverage size succs = true ↔
      (List.range size).all (succs.contains ·) = true := by
  simp only [canonicalReturnCoverage, Bool.or_eq_true, beq_iff_eq]
  constructor
  · intro h
    rcases h with h | h
    · subst succs
      simp
    · exact h
  · exact Or.inr

/-- Dynamic return edges conservatively cover every certificate node. The saved frame selects
    the actual resume node. The call depth must be pinned and positive. -/
def checkHelperReturn (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .helperRet && decide (n.kont = .direct none) && n.irLoc.helperLabel?.isSome &&
  (match n.irLoc.func? ctx.target with | some hf => hf.isEntry == false | none => false) &&
  (match n.callDepth? with | some (_ + 1) => true | _ => false) &&
  canonicalReturnCoverage ctx.cert.nodes.size n.succs &&
  match n.srcCode with
  | .ret v => (returnSite? ctx n v).isSome
  | _ => false

private theorem return_run {ctx : LowerCtx} {n : LowerNode} {v : MonoVar} {r : VReg} {a : Action}
    (h : returnSite? ctx n v = some (r, a)) (ic : IRCursor) (blk : Block)
    (hf : n.irLoc.func? ctx.target = some ic.func) (hb : ic.bid = n.irLoc.blockId)
    (hblk : findBlock? ic.func.blocks.toList ic.bid = some blk)
    (hst : ic.stmts = blk.stmts.toList.drop n.irLoc.stmtIdx)
    {env : MonoEnv} (hv : ∀ p ∈ n.varMap, ∃ val, env.vars p.1 = some val ∧ p.2.Matches ic.st val) :
    ∃ ce rv, env.vars v = some (.scalar rv) ∧ IRSegs ctx.target ic ce ∧
      ce.Ret rv ic.st.mem ic.env := by
  simp only [returnSite?, hf, Bind.bind, Option.bind, ← hb, hblk] at h
  split at h
  next rt hterm =>
    split at h
    next hnil =>
      split at h
      next hmem =>
        cases h
        obtain ⟨val, hval, hm⟩ := hv (v, .reg r) hmem
        cases val
        all_goals try contradiction
        next w =>
          exact ⟨ic, w, hval, .refl _, hst.trans hnil, blk, hblk, by
              simpa only [hterm, evalIRTerm, IRTermResult.ret.injEq, VarRep.Matches] using hm,
            rfl, rfl⟩
      next => contradiction
    next d c htail =>
      split at h
      next hc =>
        cases h
        obtain ⟨val, hval, hm⟩ := hv (v, .constScalar c) hc.2
        cases val
        all_goals try contradiction
        next w =>
          have hw : c = w := hm
          subst w
          refine ⟨{ ic with stmts := [], st := ic.st.setVReg d c }, c, hval,
            IRSegs.single (.plain (hst.trans htail) rfl rfl), rfl, blk, hblk, ?_, rfl, rfl⟩
          simp [hterm, evalIRTerm, hc.1, IRState.setVReg]
      next => contradiction
    next => contradiction
  next => contradiction
/-- An accepted scalar return pops the waiting frame and restores its live caller environment. -/
theorem checkHelperReturn_sound : RuleSound checkHelperReturn := by
  intro ctx n h
  simp only [checkHelperReturn, Bool.and_eq_true, canonicalReturnCoverage_iff, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨_, hmode⟩, _⟩, _⟩, hdepth⟩, hedges⟩, h⟩ := h
  have hpositive : ∃ d, n.callDepth? = some (d + 1) := by
    cases heq : n.callDepth? with
    | none => simp [heq] at hdepth
    | some depth =>
      cases depth with
      | zero => simp [heq] at hdepth
      | succ d => exact ⟨d, rfl⟩
  obtain ⟨d, hpositive⟩ := hpositive
  split at h
  next v hcode =>
    obtain ⟨⟨r, a⟩, hsite⟩ := Option.isSome_iff_exists.mp h
    intro ks x ms ic cs hrel
    obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb,
      ⟨blk, hblk, hstmts⟩, hm, hh, hsp, hro, hv, hj⟩ := hrel
    rw [of_decide_eq_true hmode] at hk
    obtain ⟨ce, rv, heval, hseg, hret⟩ := return_run hsite ic blk hf hb hblk hstmts hv
    subst ms
    rw [hc, hcode]
    refine ⟨?_, ?_⟩
    · intro y hstep
      cases hstep with
      | retTop he =>
        have hlength : ks.length = d + 1 := hd _ hpositive
        cases hk with
        | nil => simp at hlength
    · intro code' env' k' mc' hstep
      cases hstep with
      | retFrame he =>
        rw [heval] at he
        cases he
        cases hk with
        | @cons dst body e0 k fr ks caller cs lbl args rest s _ hcall hs hbody hfunc hb'
            hrest hstack hro' hvars hjps hdepth hdst hprotected hkont =>
          rename_i dst e0
          have hj : fr.retNode ∈ n.succs := by
            have hlt := Array.getElem?_eq_some_iff.mp hs
            exact List.contains_iff_mem.mp (hedges fr.retNode (List.mem_range.mpr hlt.1))
          refine ⟨fr.retNode, hj, s, ks, callRet caller fr.dst? rest rv ic.st.mem ic.env, cs,
            hs, (StackSegs.of_segs hseg _).trans (.step (.pop hcall hret) (.refl _)), ?_⟩
          refine ⟨_, _, _, _, rfl, hbody.symm, hkont.transport (.call hcall), hdepth, hfunc, hb'.symm,
            ?_, ?_, hh, ?_, ?_, ?_, ?_⟩
          · obtain ⟨b, hb, htail⟩ := hrest
            exact ⟨b, hb, htail⟩
          · cases fr.dst?
            all_goals exact hm
          · cases fr.dst?
            all_goals exact hstack
          · cases fr.dst?
            all_goals exact hro'
          · intro p hp
            by_cases he : p.1 = dst
            · obtain ⟨r, hr, hrep⟩ := hdst p hp he
              refine ⟨.scalar rv, by simp [MonoEnv.bind, he], ?_⟩
              simp [callRet, hostResult, hr, hrep, VarRep.Matches, IRState.setVReg]
            · obtain ⟨val, hval, hmatch⟩ := hvars p hp he
              refine ⟨val, by simpa [MonoEnv.bind, he] using hval, ?_⟩
              cases hr : fr.dst? with
              | none => exact matches_mem caller.st ic.st.mem p.2 val hmatch
              | some r =>
                exact matches_write r rv _ p.2 val ((hprotected r hr).1 p hp he)
                  (matches_mem caller.st ic.st.mem p.2 val hmatch)
          · cases hr : fr.dst? with
            | none => exact jp_mem hjps ic.st.mem
            | some r => exact jp_write (hprotected r hr).2 (jp_mem hjps ic.st.mem) rv
  next => contradiction

/-- A genuine outlined helper, with a live caller register surviving its return. -/
def incBody : MonoCode := .letBind 11 (.app `UInt64.add [.var 10, .lit (.uint64 1)]) (.ret 11)
def entryBody : MonoCode :=
  .letBind 1 (.atom (.lit (.uint64 41))) (.letBind 2 (.app `inc [.var 1]) (.ret 2))
def incSource : MonoProgram :=
  ⟨`entry, [⟨`entry, [0], entryBody⟩, ⟨`inc, [10], incBody⟩]⟩
def incBlock : Block := ⟨0, #[], #[.binImm .add64 4 3 1], .ret 4⟩
def incFunc : Func :=
  { name := "inc", labelPrefix := "inc", params := #[3], blocks := #[incBlock], isEntry := false }
def entryBlock : Block :=
  ⟨0, #[], #[.constImm 1 41, .call (some 2) "inc" #[1]], .ret 2⟩
def incTarget : Program :=
  { entry := { name := "entry", params := #[0], blocks := #[entryBlock] },
    helpers := #[incFunc], rodata := ByteArray.empty }
def callNode : LowerNode :=
  ⟨0, .letBind 2 (.app `inc [.var 1]) (.ret 2), ⟨none, 0, 1⟩,
    [(1, .reg 1)], [], some 0, .helperCall, [1, 2], .direct none⟩
def calleeNode : LowerNode :=
  ⟨1, incBody, ⟨some "inc", 0, 0⟩, [(10, .reg 3)], [], some 1, .arith, [3], .direct none⟩
def resumeNode : LowerNode :=
  ⟨2, .ret 2, ⟨none, 0, 2⟩, [(2, .reg 2), (1, .reg 1)], [], some 0, .ret, [], .direct none⟩
def returnNode : LowerNode :=
  ⟨3, .ret 11, ⟨some "inc", 0, 1⟩, [(11, .reg 4)], [], some 1, .helperRet, [0, 1, 2, 3], .direct none⟩
def incCtx : LowerCtx :=
  ⟨incSource, [], incTarget, ⟨#[callNode, calleeNode, resumeNode, returnNode], 0, #[⟨`inc, "inc", 1⟩]⟩⟩
theorem inc_checked : checkMonoProgram incSource = true ∧
    checkHelperCall incCtx callNode = true ∧ checkHelperReturn incCtx returnNode = true := by decide
theorem inc_cfg_checked : checkProgramCFG incTarget = true := by decide
theorem inc_simulations : NodeSimulation incCtx callNode ∧ NodeSimulation incCtx returnNode :=
  ⟨checkHelperCall_sound _ _ inc_checked.2.1, checkHelperReturn_sound _ _ inc_checked.2.2⟩
theorem inc_source_halts (x : Input) : MonoHalts incSource [] x ⟨42, x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.letCall rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.retFrame rfl) ?_
  exact .step (.retTop rfl) (.refl _)
/-- Both checked source points occur on the concrete run from the real initial state. -/
theorem inc_nodes_reachable (x : Input) :
    (∃ env k mc, MonoStepStar incSource [] (MonoState.init incSource x)
      (.running callNode.srcCode env k mc)) ∧
    (∃ env k mc, MonoStepStar incSource [] (MonoState.init incSource x)
      (.running returnNode.srcCode env k mc)) := by
  constructor
  · exact ⟨_, _, _, .step (.letVal rfl) (.refl _)⟩
  · exact ⟨_, _, _, .step (.letVal rfl) (.step (.letCall rfl) (.step (.letVal rfl) (.refl _)))⟩
/-- The target executes the actual `.call`, callee addition, and caller continuation. -/
theorem inc_target_halts (x : Input) : IRHalts incTarget x ⟨42, x.initMem, x.hostState⟩ := by
  apply (irRun_iff_evalIRProg _ _ _).mp
  refine ⟨entryBlock, rfl, ?_⟩
  let c := initCursor incTarget x entryBlock
  let c1 : IRCursor := { c with stmts := [.call (some 2) "inc" #[1]], st := c.st.setVReg 1 41 }
  let ci := calleeInit c1 incFunc incBlock #[1]
  let ce : IRCursor := { ci with stmts := [], st := ci.st.setVReg 4 42 }
  let cr := callRet c1 (some 2) [] 42 ce.st.mem ce.env
  refine ⟨cr, .step (.plain (c := c) rfl rfl rfl) ?_, ?_⟩
  · refine .step (IRStep.call (c := c1) (ce := ce) rfl rfl rfl rfl ?_ ?_) (.refl _)
    · exact .step (.plain (c := ci) rfl rfl rfl) (.refl _)
    · exact ⟨rfl, incBlock, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, entryBlock, rfl, rfl, rfl, rfl⟩
/-- Redirecting to a real, same-arity helper still fails the exact certificate binding. -/
def redirectedCtx : LowerCtx :=
  { incCtx with
    target := { incTarget with
      entry := { incTarget.entry with blocks := #[{ entryBlock with
        stmts := #[.constImm 1 41, .call (some 2) "wrong_helper" #[1]] }] }
      helpers := #[incFunc, { incFunc with name := "wrong", labelPrefix := "wrong_helper" }] }
    cert := { incCtx.cert with nodes := #[callNode,
      { calleeNode with irLoc := ⟨some "wrong_helper", 0, 0⟩ }, resumeNode,
      { returnNode with irLoc := ⟨some "wrong_helper", 0, 1⟩ }] } }
theorem redirected_rejected : checkHelperCall redirectedCtx callNode = false := by decide
theorem entry_return_rejected :
    checkHelperReturn incCtx { returnNode with irLoc := ⟨none, 0, 2⟩ } = false := by decide
theorem zero_depth_rejected :
    checkHelperReturn incCtx { returnNode with callDepth? := some 0 } = false := by decide
theorem unpinned_depth_rejected :
    checkHelperReturn incCtx { returnNode with callDepth? := none } = false := by decide
def entryHelperCtx : LowerCtx :=
  { incCtx with target := { incTarget with helpers := #[{ incFunc with isEntry := true }] } }
theorem entry_helper_call_rejected : checkHelperCall entryHelperCtx callNode = false := by decide
theorem entry_helper_return_rejected : checkHelperReturn entryHelperCtx returnNode = false := by decide
/-- Erasure consumes a source parameter without shifting the scalar IR parameter. -/
def erasedCall : LowerNode :=
  { callNode with srcCode := .letBind 2 (.app `inc [.erased, .var 1]) (.ret 2) }
def erasedCtx : LowerCtx :=
  { incCtx with
    source := ⟨`entry, [⟨`entry, [0], entryBody⟩, ⟨`inc, [9, 10], incBody⟩]⟩
    cert := { incCtx.cert with nodes := #[erasedCall,
      { calleeNode with varMap := [(9, .erased), (10, .reg 3)] }, resumeNode, returnNode] } }
theorem erased_call_checked : checkHelperCall erasedCtx erasedCall = true := by decide
theorem argument_mismatch_rejected :
    checkHelperCall incCtx { callNode with
      srcCode := .letBind 2 (.app `inc [.var 0]) (.ret 2) } = false := by decide
/-- A constant scalar return emits its immediate before popping the frame. -/
def constantReturn : LowerNode :=
  { returnNode with irLoc := ⟨some "inc", 0, 0⟩, varMap := [(11, .constScalar 42)] }
def constantCtx : LowerCtx :=
  { incCtx with target := { incTarget with helpers := #[{ incFunc with
    blocks := #[{ incBlock with stmts := #[.constImm 4 42] }] }] } }
theorem constant_return_checked : checkHelperReturn constantCtx constantReturn = true := by decide
theorem constant_return_simulates : NodeSimulation constantCtx constantReturn :=
  checkHelperReturn_sound _ _ constant_return_checked
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerHelpers."
end LeanSVM.Compiler.LowerHelpers

#print axioms LeanSVM.Compiler.LowerHelpers.canonicalReturnCoverage_iff

#print axioms LeanSVM.Compiler.LowerHelpers.payloadReturn_sound
