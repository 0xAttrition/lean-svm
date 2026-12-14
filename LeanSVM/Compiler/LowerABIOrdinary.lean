import LeanSVM.Compiler.LowerABIBase

namespace LeanSVM.Compiler.LowerABIEndToEnd

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerValue LeanSVM.Compiler.LowerLayout
open LeanSVM.Compiler.LowerHelpers LeanSVM.Compiler.LowerHelpers.Support
open LeanSVM.Compiler.LowerHelperABI LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.LowerScratchObs
open LeanSVM.Compiler.LowerRegFacts

attribute [local instance] instDecidableEqVarRep instDecidableEqMonoCode

namespace MemoryLift

open LeanSVM.Compiler.LowerMemory

def check (ctx : LowerCtx) (n : LowerNode) : Bool :=
  pendingNotAt ctx n.kont.site n.irLoc &&
    (checkMemory ctx n && match access? ctx n, modeOf ctx n.irLoc.helperLabel? with
  | some a, some sg => !a.load || decide (sg.out ≠ a.reg)
  | some _, none => true
  | none, _ => false)

theorem frames {ctx n x ic k ks cs a rest} {s : LowerNode}
    (h : check ctx n = true) (ha : access? ctx n = some a)
    (hloc : s.irLoc = { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 1 })
    (hflow : Flow n s) (hk : abiK ctx n x ic k ks cs)
    (hfuture : GuardedFuture ctx n.kont.site ic { ic with stmts := rest, st := a.apply ic.st }) :
    ABIFramesScoped ctx x (modeOf ctx s.irLoc.helperLabel?)
      { ic with stmts := rest, st := a.apply ic.st } s.irLoc.helperLabel? s.kont k ks cs := by
  have hlabel : s.irLoc.helperLabel? = n.irLoc.helperLabel? := by simp [hloc]
  rw [hlabel, hflow.1]
  apply ABIFramesScoped.transport hk hfuture
  intro sg hm
  have hg := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2
  rw [ha, hm] at hg
  cases hl : a.load with
  | false => simp [Access.apply, hl, IRState.setMem]
  | true =>
    have hne : sg.out ≠ a.reg := by simpa [hl] using hg
    simp [Access.apply, hl, IRState.setVReg, hne]

private theorem matches_regs {s t : IRState} (h : s.vregs = t.vregs) (r : VarRep) :
    ∀ v, r.Matches s v → r.Matches t v := by
  induction r using VarRep.rec
    (motive_2 := fun rs => ∀ vs, VarRep.MatchesList s rs vs → VarRep.MatchesList t rs vs)
  all_goals intros
  all_goals rename_i v hv
  all_goals cases v
  all_goals simp_all [VarRep.Matches, VarRep.MatchesList]
private theorem jp_regs {ctx : LowerCtx} {jm js} {s t : IRState} (h : s.vregs = t.vregs)
    (hj : JpEnvRel ctx jm js s) : JpEnvRel ctx jm js t := by
  induction hj with
  | mk hv _ ih =>
    refine .mk ?_ (fun q hq jp n hf hn => ih q hq jp n hf hn h)
    intro q hq
    obtain ⟨jp, n, hf, hn, hb, hp, hv⟩ := hv q hq
    refine ⟨jp, n, hf, hn, hb, hp, ?_⟩
    intro p hpm hnot
    obtain ⟨v, he, hm⟩ := hv p hpm hnot
    exact ⟨v, he, matches_regs h p.2 v hm⟩

/-- Identical stores preserve outside agreement without any address-visibility restriction. -/
theorem store_agree {P : UInt64 → Prop} {m₁ m₂ : UInt64 → UInt8}
    (h : MemAgreeOutside P m₁ m₂) (addr : UInt64) (w : MemSize) (v : UInt64) :
    MemAgreeOutside P (storeBytes m₁ addr w v) (storeBytes m₂ addr w v) := by
  intro p hp
  have hw (m n : UInt64 → UInt8) (a : UInt64) (b : UInt8) (he : m p = n p) :
      writeByte m a b p = writeByte n a b p := by
    simp only [writeByte]
    split
    · rfl
    · exact he
  cases w
  all_goals simp only [storeBytes]
  all_goals repeat first | apply hw | exact h p hp
private theorem operand_value {m : VarMap} {env : MonoEnv} {st : IRState}
    (hv : ∀ p ∈ m, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    {p : MonoAtom} {r : VReg} (h : ValueRel m p (.reg r)) :
    evalAtom env p = some (.scalar (st.vregs r)) := by
  obtain ⟨v, he, hm⟩ := value_sound hv h
  cases v
  all_goals simp_all [VarRep.Matches]
private theorem token_value {m : VarMap} {env : MonoEnv} {st : IRState}
    (hv : ∀ p ∈ m, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    {t : MonoAtom} (ht : StateToken m t) : evalAtom env t = some .erased := by
  cases t with
  | erased => rfl
  | lit _ => contradiction
  | var v =>
    unfold StateToken VarMap.lookup? at ht
    obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp ht
    have hm := List.mem_of_find?_eq_some hp
    have hk := List.find?_some hp
    have hk' : p.1 = v := by simpa using hk
    obtain ⟨val, hv', hr⟩ := hv p hm
    rw [he] at hr
    cases val
    all_goals try contradiction
    simpa [evalAtom, hk'] using hv'

private theorem access_eval {ctx : LowerCtx} {a : Access} {env : MonoEnv} {st : IRState}
    {m : VarMap} {args : List MonoAtom} (mc : MonoMach)
    (hv : ∀ p ∈ m, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    (ha : a.operands m args) (hn : findDecl ctx.source a.name = none) :
    evalRhs ctx.source ctx.rodata env mc (.app a.name args) =
      .val (a.result st mc) (a.machine st mc) := by
  rcases a with ⟨ld, w, base, reg⟩
  cases ld
  · simp only [Access.operands] at ha
    split at ha
    all_goals try contradiction
    all_goals try (have ht' := token_value hv ha.2
                   replace ha := ha.1)
    all_goals obtain ⟨hp, hv'⟩ := ha
    all_goals have he := operand_value hv hp
    all_goals have he' := operand_value hv hv'
    all_goals simp only [evalRhs, evalAtoms, he, he', hn]
    all_goals try simp only [ht']
    all_goals change evalPrim _ _ _ _ = _
    all_goals cases w
    all_goals rfl
  · simp only [Access.operands] at ha
    split at ha
    all_goals try contradiction
    all_goals try (have ht' := token_value hv ha.2
                   replace ha := ha.1)
    all_goals have he := operand_value hv ha
    all_goals simp only [evalRhs, evalAtoms, he, hn]
    all_goals try simp only [ht']
    all_goals change evalPrim _ _ _ _ = _
    all_goals cases w
    all_goals rfl
private theorem access_run {ctx : LowerCtx} {n : LowerNode} {a : Access}
    (ha : access? ctx n = some a) (ic : IRCursor) (blk : Block)
    (hf : n.irLoc.func? ctx.target = some ic.func) (hb : ic.bid = n.irLoc.blockId)
    (hblk : findBlock? ic.func.blocks.toList ic.bid = some blk)
    (hs : ic.stmts = blk.stmts.toList.drop n.irLoc.stmtIdx) :
    ∃ rest, blk.stmts.toList.drop (n.irLoc.stmtIdx + 1) = rest ∧
      IRStep ctx.target ic { ic with stmts := rest, st := a.apply ic.st } := by
  unfold access? at ha
  rw [hf] at ha
  dsimp only [Bind.bind, Option.bind] at ha
  rw [← hb, hblk] at ha
  dsimp only [Bind.bind, Option.bind] at ha
  cases hd : blk.stmts.toList.drop n.irLoc.stmtIdx with
  | nil => simp [hd] at ha
  | cons stmt rest =>
    simp only [hd] at ha
    split at ha
    all_goals try contradiction
    all_goals rename_i heq
    all_goals injection heq with hstmt htail
    all_goals subst stmt
    all_goals cases ha
    all_goals refine ⟨rest, ?_, .plain (hs.trans hd) rfl ?_⟩
    all_goals try simp [List.drop_add_one_eq_tail_drop, hd]
    all_goals simp [evalIRStmt, Access.apply, show signExt16 ({ toUInt16 := OfNat.ofNat 0 } : Int16) = 0 from rfl]

private theorem sourceLoads {K : KontSpec} {ctx n ks x ms ic cs}
    (h : checkMemory ctx n = true) (hr : StateRelWith K ctx n ks x ms ic cs)
    (hp : LoadsOutsidePrivate x ms) : ObservableLoads ctx n x ic := by
  intro a ha hl i hi
  obtain ⟨code, env, k, mc, hms, hc, _, _, _, _, _, _, _, _, _, hv, _⟩ := hr
  have hc' := h
  simp only [checkMemory, Bool.and_eq_true] at hc'
  obtain ⟨_, hc'⟩ := hc'
  split at hc'
  next dst fn args body j a' hcode _ ha' =>
    have he : a' = a := Option.some.inj (ha'.symm.trans ha)
    subst a'
    split at hc'
    next => contradiction
    next s _ =>
      simp only [decide_eq_true_eq] at hc'
      obtain ⟨hfn, _, hops, _⟩ := hc'
      have haddr : args.head?.bind (evalAtom env) = some (.scalar (ic.st.vregs a.base)) := by
        simp only [Access.operands, hl] at hops
        split at hops
        all_goals try contradiction
        · exact operand_value hv hops
        · exact operand_value hv hops.1
      have hw : loadOps.lookup fn = some a.width := by
        rw [hfn]
        cases a with
        | mk ld w base reg =>
          cases ld
          · contradiction
          · cases w
            all_goals rfl
      exact hp dst fn args body env k mc a.width (ic.st.vregs a.base)
        (hms.trans (by rw [hc, hcode])) hw haddr i hi
  next => contradiction

theorem sound (ctx : LowerCtx) (n : LowerNode)
    (hABI : check ctx n = true) : NodeSimulationABI ctx n := by
  obtain ⟨hguard, hABI'⟩ := Bool.and_eq_true_iff.mp hABI
  have h := (Bool.and_eq_true_iff.mp hABI').1
  simp only [checkMemory, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  next dst fn args body j a hcode hsucc ha =>
    split at h
    next => contradiction
    next s hn =>
      simp only [decide_eq_true_eq] at h
      obtain ⟨hfn, hdecl, hops, hbody, hloc, hdepth, _, hjps, hjwrite, hvars⟩ := h
      subst fn
      intro ks x ms ic cs hrel hp
      have hobs := sourceLoads (Bool.and_eq_true_iff.mp hABI').1 hrel hp.2
      obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩,
        hm, hh, hsp, hro, hv, hj⟩ := hrel
      subst ms
      rw [hc, hcode]
      have heval := access_eval (ctx := ctx) mc hv hops hdecl
      refine ⟨?_, ?_⟩
      · intro y hs
        cases hs
      · intro code' env' k' mc' hs
        cases hs with
        | letVal he =>
          cases heval.symm.trans he
          obtain ⟨rest, hrest, hseg⟩ := access_run ha ic blk hf hb hblk hstmts
          refine ⟨j, by simp [hsucc], s, ks, _, cs, hn, StackSegs.of_segs (.single hseg) cs, ?_⟩
          refine ⟨body, env.bind dst (a.result ic.st mc), k, a.machine ic.st mc, rfl,
            hbody.symm, frames hABI ha hloc hdepth hk
              (.single_checked hguard ⟨hf, hb, blk, hblk, hstmts⟩ hseg), hdepth.depth hd,
            ?_, ?_, ⟨blk, hblk, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simpa [hloc, IRLoc.func?] using hf
          · simpa [hloc] using hb
          · simpa [hloc] using hrest.symm
          · cases hl : a.load
            · simpa [Access.machine, Access.apply, hl] using
                store_agree hm (ic.st.vregs a.base) a.width (ic.st.vregs a.reg)
            · simpa [Access.machine, Access.apply, hl] using hm
          · cases hl : a.load
            all_goals simpa [Access.machine, hl] using hh
          · cases hl : a.load
            all_goals simpa [Access.apply, hl, IRState.setVReg, IRState.setMem] using hsp
          · cases hl : a.load
            all_goals simpa [Access.apply, hl, IRState.setVReg, IRState.setMem] using hro
          · intro p hp
            have hpv := hvars p hp
            by_cases he : p.1 = dst
            · simp only [he, ↓reduceIte] at hpv
              refine ⟨a.result ic.st mc, by simp [MonoEnv.bind, he], ?_⟩
              rw [hpv]
              have hload (hl : a.load = true) :
                  loadBytes mc.mem (ic.st.vregs a.base) a.width =
                    loadBytes ic.st.mem (ic.st.vregs a.base) a.width :=
                loadBytes_congr_bytes _ _ _ _ _ (fun k hk => hm _ (hobs a ha hl k hk))
              cases hl : a.load
              all_goals simp [Access.rep, Access.result, Access.apply, hl, okVal,
                VarRep.Matches, VarRep.MatchesList, hload]
            · simp only [he, ↓reduceIte] at hpv
              obtain ⟨v, hev, hmatch⟩ := hv p hpv.1
              refine ⟨v, by simpa [MonoEnv.bind, he] using hev, ?_⟩
              change p.2.Matches (a.apply ic.st) v
              cases hl : a.load
              all_goals simp only [Access.apply, hl, Bool.false_eq_true, ↓reduceIte]
              · exact matches_regs (s := ic.st)
                  (t := ic.st.setMem (storeBytes ic.st.mem (ic.st.vregs a.base) a.width (ic.st.vregs a.reg)))
                  rfl p.2 v hmatch
              · exact matches_write _ _ _ _ v (hpv.2 hl) hmatch
          · have hj' := jp_subset hjps hj
            change JpEnvRel ctx s.jpMap env.jps (a.apply ic.st)
            cases hl : a.load
            all_goals simp only [Access.apply, hl, Bool.false_eq_true, ↓reduceIte]
            · exact jp_regs (s := ic.st) rfl hj'
            · exact jp_write (hjwrite hl) hj' _
        | letCall he => cases heval.symm.trans he
  next => contradiction


end MemoryLift

namespace OrdinaryLift

abbrev StateRel := StateRelWith abiK
abbrev NodeSimulation (ctx : LowerCtx) (n : LowerNode) :=
  NodeSimulationWith abiK (fun _ _ => True) ctx n
abbrev RuleSound (check : LowerCtx → LowerNode → Bool) :=
  ∀ ctx n, check ctx n = true → NodeSimulation ctx n

/-- Parallel branch parameters may not overwrite the hidden output pointer. -/
def checkJumpSafe (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match modeOf ctx n.irLoc.helperLabel?, n.irLoc.func? ctx.target with
  | some sg, some f => f.blocks.toList.all (fun b => decide (sg.out ∉ b.params.toList))
  | _, _ => true

def JumpSafe (ctx : LowerCtx) (n : LowerNode) : Prop :=
  checkJumpSafe ctx n = true

instance (ctx : LowerCtx) (n : LowerNode) : Decidable (JumpSafe ctx n) :=
  inferInstanceAs (Decidable (checkJumpSafe ctx n = true))

class JumpGuard (ctx : LowerCtx) (n : LowerNode) : Prop where
  out : JumpSafe ctx n
  departure : pendingNotAt ctx n.kont.site n.irLoc = true

namespace Control
open LeanSVM.Compiler.LowerControl
theorem jump_rel {ctx : LowerCtx} {n s : LowerNode} [JumpGuard ctx n] {ks : List CallFrameRel} {x : Input}
    {env env' : MonoEnv} {k : MonoKont} {mc : MonoMach} {ic : IRCursor} {cs : List IRCursor}
    {tb : Block} {tgt : BlockId} {args : Array VReg} {code' : MonoCode}
    (hrel : StateRel ctx n ks x (.running n.srcCode env k mc) ic cs)
    (hfind : findBlock? ic.func.blocks.toList tgt = some tb)
    (hloc : s.irLoc = ⟨n.irLoc.helperLabel?, tgt, 0⟩)
    (hdep : Flow n s)
    (hcode : code' = s.srcCode)
    (hv : ∀ p ∈ s.varMap, ∃ val, env'.vars p.1 = some val ∧
      p.2.Matches (jumpCursor ic tb tgt args).st val)
    (hj : JpEnvRel ctx s.jpMap env'.jps (jumpCursor ic tb tgt args).st)
    (hfuture : GuardedFuture ctx n.kont.site ic (jumpCursor ic tb tgt args)) :
    StateRel ctx s ks x (.running code' env' k mc) (jumpCursor ic tb tgt args) cs := by
  obtain ⟨code, env0, k0, mc0, hms, _, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩, hm, hh, hsp, hro,
    _, _⟩ := hrel
  cases hms
  unfold jumpCursor
  refine ⟨code', env', k, mc, rfl, hcode, (by
    change ABIFramesScoped ctx x (modeOf ctx s.irLoc.helperLabel?) _ s.irLoc.helperLabel? s.kont k ks cs
    rw [hloc, hdep.1]
    apply ABIFramesScoped.transport hk hfuture
    intro sg hsg
    apply Eq.symm
    apply bindParallelVals_vregs_not_mem
    intro q v hq heq
    have hs := JumpGuard.out (ctx := ctx) (n := n)
    simp only [JumpSafe, checkJumpSafe, hsg, hf] at hs
    have hn := of_decide_eq_true
      (List.all_eq_true.mp hs tb (List.mem_of_find?_eq_some hfind))
    exact hn (heq ▸ (List.of_mem_zip hq).1)),
    hdep.depth hd, ?_, ?_, ⟨tb, hfind, ?_⟩, ?_, hh, ?_, ?_, hv, hj⟩
  · rw [hloc]
    exact hf
  · rw [hloc]
  · rw [hloc]
    rfl
  · simpa [LowerProofs.bindBlockParams, LowerProofs.bindParallelVals_mem] using hm
  · simpa [LowerProofs.bindBlockParams, LowerProofs.bindParallelVals_stackPtr] using hsp
  · simpa [LowerProofs.bindBlockParams] using hro


theorem same_rel {ctx : LowerCtx} {n s : LowerNode} {ks : List CallFrameRel} {x : Input}
    {env env' : MonoEnv} {k : MonoKont} {mc : MonoMach} {ic : IRCursor} {cs : List IRCursor}
    {code' : MonoCode}
    (hrel : StateRel ctx n ks x (.running n.srcCode env k mc) ic cs)
    (hloc : s.irLoc = n.irLoc) (hdep : Flow n s)
    (hcode : code' = s.srcCode)
    (hv : ∀ p ∈ s.varMap, ∃ val, env'.vars p.1 = some val ∧ p.2.Matches ic.st val)
    (hj : JpEnvRel ctx s.jpMap env'.jps ic.st) :
    StateRel ctx s ks x (.running code' env' k mc) ic cs := by
  obtain ⟨code, env0, k0, mc0, hms, _, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩, hm, hh, hsp, hro,
    _, _⟩ := hrel
  cases hms
  refine ⟨code', env', k, mc, rfl, hcode, (by simpa only [abiK, abiScopedK, hloc, hdep.1] using hk), hdep.depth hd,
    (hloc ▸ hf), (hloc ▸ hb),
    ⟨blk, hblk, hloc ▸ hstmts⟩, hm, hh, hsp, hro, hv, hj⟩


theorem arm_sound {ctx : LowerCtx} {n : LowerNode} [JumpGuard ctx n] {body : MonoCode} {tgt : BlockId}
    {args : Array VReg} {ks : List CallFrameRel} {x : Input} {env : MonoEnv} {k : MonoKont}
    {mc : MonoMach} {ic : IRCursor} {cs : List IRCursor} {t : Term}
    (hA : armTo ctx n body tgt args = true)
    (hrel : StateRel ctx n ks x (.running n.srcCode env k mc) ic cs)
    (hT : termAt ctx n = some t) (hE : evalIRTerm t ic.st = .jump tgt args) :
    ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
      StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
      StateRel ctx n' ks' x (.running body env k mc) ic' cs' := by
  unfold armTo at hA
  simp only [List.any_eq_true] at hA
  obtain ⟨i, hi, hA⟩ := hA
  cases hn : ctx.cert.nodes[i]? with
  | none => simp [hn] at hA
  | some s =>
    simp only [hn, Bool.and_eq_true, decide_eq_true_eq] at hA
    obtain ⟨hbody, hArm⟩ := hA
    unfold armCheck at hArm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hArm
    obtain ⟨⟨hEdge, hjpsub⟩, hvm⟩ := hArm
    have hrel0 := hrel
    obtain ⟨_, env0, k0, mc0, hms, _, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩, hm, hh, hsp, hro,
      hv, hj⟩ := hrel0
    cases hms
    obtain ⟨tb, hbt, hfind, _, hnd, hprot, hloc, hdep, hstep⟩ :=
      edge_run hT hE hEdge hf hb hblk hstmts
    simp only [hbt, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.any_eq_true] at hvm
    refine ⟨i, hi, s, ks, _, cs, hn, StackSegs.of_segs (IRSegs.single hstep) cs, ?_⟩
    refine jump_rel hrel hfind hloc hdep hbody.symm ?_ ?_
      (.single_checked JumpGuard.departure ⟨hf, hb, blk, hblk, hstmts⟩ hstep)
    · intro p hp
      rcases hvm p hp with ⟨hpn, hav⟩ | ⟨q, hq, hq1, hq2⟩
      · obtain ⟨val, hval, hmt⟩ := hv p hpn
        exact ⟨val, hval, matches_bbp tb.params args ic.st (fun pr hpr => by simpa using hav pr hpr) hmt⟩
      · obtain ⟨val, hval, hmt⟩ := hv _ hq2
        cases val with
        | scalar w =>
          have hw : ic.st.vregs q.2 = w := hmt
          refine ⟨.scalar w, hval, ?_⟩
          rw [hq1]
          have hz := bpv_zip ic.st.vregs tb.params.toList args.toList ic.st hnd q.1 q.2 hq
          exact hz.trans hw
        | nat _ => exact absurd hmt (by simp [VarRep.Matches])
        | ctor _ _ => exact absurd hmt (by simp [VarRep.Matches])
        | erased => exact absurd hmt (by simp [VarRep.Matches])
    · exact jp_bbp tb.params args hprot (jp_subset hjpsub hj)


theorem sim_intro {ctx : LowerCtx} {n : LowerNode} (hnr : ∀ v, n.srcCode ≠ .ret v)
    (h : ∀ (ks : List CallFrameRel) (x : Input) (env : MonoEnv) (k : MonoKont) (mc : MonoMach)
      (ic : IRCursor) (cs : List IRCursor),
      StateRel ctx n ks x (.running n.srcCode env k mc) ic cs →
      ∀ code' env' k' mc', MonoStep ctx.source ctx.rodata (.running n.srcCode env k mc)
        (.running code' env' k' mc') →
      ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
        StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
        StateRel ctx n' ks' x (.running code' env' k' mc') ic' cs') :
    NodeSimulation ctx n := by
  intro ks x ms ic cs hrel _
  have hrel0 := hrel
  obtain ⟨code, env, k, mc, hms, hcode, _⟩ := hrel0
  subst hms
  subst hcode
  exact ⟨fun y hy => (noRet_noHalt hnr hy).elim, fun code' env' k' mc' hs =>
    h ks x env k mc ic cs hrel code' env' k' mc' hs⟩


theorem checkBranch_sound {ctx : LowerCtx} {n : LowerNode} [JumpGuard ctx n] {d : MonoVar}
    {alts : List (Nat × List MonoVar × MonoCode)} {dflt : Option MonoCode}
    (hc : n.srcCode = .cases d alts dflt) (h : checkBranch ctx n d alts dflt = true) :
    NodeSimulation ctx n := by
  refine sim_intro (fun v hv => nomatch hc.symm.trans hv) ?_
  intro ks x env k mc ic cs hrel code' env' k' mc' hstep
  rw [hc] at hstep
  cases hstep with
  | casesTake hJ =>
    unfold checkBranch at h
    cases hl : n.varMap.lookup? d with
    | none => simp [hl] at h
    | some rep =>
      cases rep with
      | reg r =>
        cases hT : termAt ctx n with
        | none => simp [hl, hT] at h
        | some t =>
          simp only [hl, hT] at h
          cases hs : branchShape alts dflt t with
          | none => simp [hs] at h
          | some sh =>
            obtain ⟨r', bT, bF, T, E⟩ := sh
            simp only [hs, Bool.and_eq_true, beq_iff_eq] at h
            obtain ⟨⟨hr, hTo⟩, hFo⟩ := h
            subst hr
            obtain ⟨_, env0, k0, mc0, hms, _, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩, hm, hh, hsp, hro,
              hv, hj⟩ := (id hrel)
            cases hms
            obtain ⟨val, hval, hmt⟩ := hv _ (lookup_mem hl)
            unfold casesTarget at hJ
            rw [hval] at hJ
            cases val with
            | scalar w =>
              have hw : ic.st.vregs r = w := hmt
              obtain ⟨rfl, hor⟩ := branchShape_sound hs env w _ _ hJ ic.st hw
              rcases hor with ⟨hE, rfl⟩ | ⟨hE, rfl⟩
              · exact arm_sound hTo hrel hT hE
              · exact arm_sound hFo hrel hT hE
            | nat _ => exact absurd hmt (by simp [VarRep.Matches])
            | ctor _ _ => exact absurd hmt (by simp [VarRep.Matches])
            | erased => exact absurd hmt (by simp [VarRep.Matches])
      | boolReg r =>
        cases hT : termAt ctx n with
        | none => simp [hl, hT] at h
        | some t =>
          simp only [hl, hT] at h
          cases hs : branchShape alts dflt t with
          | none => simp [hs] at h
          | some sh =>
            obtain ⟨r', bT, bF, T, E⟩ := sh
            simp only [hs, Bool.and_eq_true, beq_iff_eq] at h
            obtain ⟨⟨hr, hTo⟩, hFo⟩ := h
            subst hr
            obtain ⟨_, env0, k0, mc0, hms, _, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩, hm, hh, hsp, hro,
              hv, hj⟩ := (id hrel)
            cases hms
            obtain ⟨val, hval, hmt⟩ := hv _ (lookup_mem hl)
            unfold casesTarget at hJ
            rw [hval] at hJ
            obtain ⟨w, hw, hsel⟩ := selectAlt_boolReg hmt env alts dflt
            dsimp only at hJ
            rw [hsel] at hJ
            obtain ⟨rfl, hor⟩ := branchShape_sound hs env w _ _ hJ ic.st hw
            rcases hor with ⟨hE, rfl⟩ | ⟨hE, rfl⟩
            · exact arm_sound hTo hrel hT hE
            · exact arm_sound hFo hrel hT hE
      | constScalar _ => simp [hl] at h
      | constNat _ => simp [hl] at h
      | erased => simp [hl] at h
      | joinedStep _ _ => simp [hl] at h
      | joinedPair _ _ _ => simp [hl] at h
      | ctorTag _ _ => simp [hl] at h


/-- Only comparison-block departures decoded by this switch are checked. -/
def switchGuards (ctx : LowerCtx) (site : Option (Nat × MonoVar)) (label : Option String) (f : Func) :
    List (Nat × List MonoVar × MonoCode) → Option MonoCode → Term → BlockId → Bool
  | [], _, _, _ => true
  | a :: rest, dflt, t, bid =>
    (match findBlock? f.blocks.toList bid with
    | some blk => pendingNotAt ctx site ⟨label, bid, blk.stmts.size⟩
    | none => false) &&
    match branchShape (a :: rest) dflt t with
    | some _ => true
    | none => match t with
      | .brCmpImm .eq _ _ _ _ next _ => match findBlock? f.blocks.toList next with
        | some nb => switchGuards ctx site label f rest dflt nb.term next
        | none => false
      | _ => false

theorem switch_guarded {f : Func} {r : VReg} {alts : List (Nat × List MonoVar × MonoCode)}
    {dflt : Option MonoCode} {t : Term} {arms : List (MonoCode × BlockId)}
    (h : switchChain? f r alts dflt t = some arms) {ctx : LowerCtx}
    {site : Option (Nat × MonoVar)} {label : Option String} {ic : IRCursor} {blk : Block}
    (hf : ic.func = f) (hb : findBlock? f.blocks.toList ic.bid = some blk)
    (ht : blk.term = t) (hnil : ic.stmts = [])
    (ha : ∀ a ∈ arms, ∃ tb, findBlock? f.blocks.toList a.2 = some tb ∧ tb.params = #[])
    (env : MonoEnv) (v : UInt64) (env' : MonoEnv) (body : MonoCode)
    (hs : selectAlt env alts dflt (.scalar v) = some (env', body)) (hv : ic.st.vregs r = v)
    (hlabel : (IRLoc.mk label 0 0).func? ctx.target = some f)
    (hguard : switchGuards ctx site label f alts dflt t ic.bid = true) :
    env' = env ∧ ∃ tgt tb, (body, tgt) ∈ arms ∧
      findBlock? f.blocks.toList tgt = some tb ∧ tb.params = #[] ∧
      IRSegs ctx.target ic { ic with bid := tgt, stmts := tb.stmts.toList } ∧
        GuardedFuture ctx site ic { ic with bid := tgt, stmts := tb.stmts.toList } := by
  induction alts generalizing t arms ic blk with
  | nil => simp [switchChain?] at h
  | cons a rest ih =>
    obtain ⟨k, ps, b⟩ := a
    obtain ⟨hstart, hguard⟩ := Bool.and_eq_true_iff.mp hguard
    have hstart : pendingNotAt ctx site ⟨label, ic.bid, blk.stmts.size⟩ = true := by
      simpa only [hb] using hstart
    have hnot := pendingNotAt_sound hstart
      (show (IRLoc.mk label ic.bid blk.stmts.size).AtCursor ctx.target ic from
        ⟨by simpa only [IRLoc.func?, hf] using hlabel, rfl, blk, hf ▸ hb, by simp [hnil]⟩)
    simp only [switchChain?] at h
    cases hshape : branchShape ((k, ps, b) :: rest) dflt t with
    | some sh =>
      obtain ⟨r', yes, no, T, E⟩ := sh
      simp only [hshape] at h
      simp only [hshape] at hguard
      split at h
      next hok =>
        obtain ⟨rfl, hT, hE⟩ := hok
        cases h
        obtain ⟨henv, hor⟩ := branchShape_sound hshape env v env' body hs ic.st hv
        refine ⟨henv, ?_⟩
        rcases hor with ⟨heval, rfl⟩ | ⟨heval, rfl⟩
        · obtain ⟨tb, htb, hp⟩ := ha (body, T.1) (by simp)
          refine ⟨T.1, tb, by simp, htb, hp, ?_⟩
          have hj : IRStep ctx.target ic (jumpCursor ic tb T.1 #[]) :=
            .jump hnil (hf ▸ hb) (by simpa [ht, hT] using heval) (hf ▸ htb) (by simp [hp])
          simpa [jumpCursor, hp, LowerProofs.bindBlockParams, bindParallelVals] using
            And.intro (IRSegs.single hj) (GuardedFuture.single hnot hj)
        · obtain ⟨tb, htb, hp⟩ := ha (body, E.1) (by simp)
          refine ⟨E.1, tb, by simp, htb, hp, ?_⟩
          have hj : IRStep ctx.target ic (jumpCursor ic tb E.1 #[]) :=
            .jump hnil (hf ▸ hb) (by simpa [ht, hE] using heval) (hf ▸ htb) (by simp [hp])
          simpa [jumpCursor, hp, LowerProofs.bindBlockParams, bindParallelVals] using
            And.intro (IRSegs.single hj) (GuardedFuture.single hnot hj)
      next => simp at h
    | none =>
      simp only [hshape] at h
      simp only [hshape] at hguard
      split at h
      next r' imm hit ys nextBid ns hguardBranch =>
        split at h
        next hok =>
          obtain ⟨rfl, himm, rfl, rfl⟩ := hok
          cases hnb : findBlock? f.blocks.toList nextBid with
          | none => simp [hnb] at h
          | some nb =>
            simp only [hnb] at h
            split at h
            next hempty =>
              obtain ⟨hp, hstmts⟩ := hempty
              obtain ⟨tail, htail, rfl⟩ := Option.map_eq_some_iff.mp h
              by_cases heq : v = signExt32 imm
              · have htag : k = v.toNat := by simpa [heq] using himm.symm
                simp [selectAlt, htag, bindAll] at hs
                obtain ⟨rfl, rfl⟩ := hs
                obtain ⟨tb, htb, hparams⟩ := ha (b, hit) (by simp)
                refine ⟨rfl, hit, tb, by simp, htb, hparams, ?_⟩
                have hj : IRStep ctx.target ic (jumpCursor ic tb hit #[]) :=
                  .jump hnil (hf ▸ hb) (by simp [ht, evalIRTerm, hv, heq, CmpOp.evalU64])
                    (hf ▸ htb) (by simp [hparams])
                simpa [jumpCursor, hparams, LowerProofs.bindBlockParams, bindParallelVals] using
                  And.intro (IRSegs.single hj) (GuardedFuture.single hnot hj)
              · have htag : k ≠ v.toNat := by
                  intro he
                  exact heq (UInt64.toNat_inj.mp (he.symm.trans himm.symm))
                have hsel : selectAlt env rest dflt (.scalar v) = some (env', body) := by
                  simpa [selectAlt, htag] using hs
                let ci : IRCursor := { ic with bid := nextBid, stmts := [] }
                have hj : IRStep ctx.target ic ci := by
                  have hj0 : IRStep ctx.target ic (jumpCursor ic nb nextBid #[]) :=
                    .jump hnil (hf ▸ hb) (by simp [ht, evalIRTerm, hv, heq, CmpOp.evalU64])
                      (hf ▸ hnb) (by simp [hp])
                  simpa [jumpCursor, ci, hp, hstmts, LowerProofs.bindBlockParams, bindParallelVals] using hj0
                obtain ⟨henv, tgt, tb, hm, htb, hparams, hrun⟩ :=
                  ih htail (ic := ci) hf hnb rfl rfl
                    (fun a ha' => ha a (List.mem_cons_of_mem _ ha')) hsel hv
                    (by simpa only [hnb] using hguardBranch)
                refine ⟨henv, tgt, tb, List.mem_cons_of_mem _ hm, htb, hparams, ?_⟩
                exact ⟨(IRSegs.single hj).trans hrun.1, (GuardedFuture.single hnot hj).trans hrun.2⟩
            next => simp at h
        next => simp at h
      next => simp at h

theorem switchArm_sound {ctx : LowerCtx} {n : LowerNode} [JumpGuard ctx n] {body : MonoCode} {tgt : BlockId}
    {ks : List CallFrameRel} {x : Input} {env : MonoEnv} {k : MonoKont} {mc : MonoMach}
    {ic : IRCursor} {cs : List IRCursor} {tb : Block}
    (hA : armTo ctx n body tgt #[] = true)
    (hrel : StateRel ctx n ks x (.running n.srcCode env k mc) ic cs)
    (hfind : findBlock? ic.func.blocks.toList tgt = some tb) (hp : tb.params = #[])
    (hrun : IRSegs ctx.target ic (jumpCursor ic tb tgt #[]))
    (hguarded : GuardedFuture ctx n.kont.site ic (jumpCursor ic tb tgt #[])) :
    ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
      StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
      StateRel ctx n' ks' x (.running body env k mc) ic' cs' := by
  unfold armTo at hA
  obtain ⟨i, hi, hA⟩ := List.any_eq_true.mp hA
  cases hn : ctx.cert.nodes[i]? with
  | none => simp [hn] at hA
  | some s =>
    simp only [hn, Bool.and_eq_true, decide_eq_true_eq] at hA
    obtain ⟨hbody, hArm⟩ := hA
    obtain ⟨_, env0, k0, mc0, hms, _, hk, hd, hf, hb, hblk, hm, hh, hsp, hro, hv, hj⟩ := id hrel
    cases hms
    have hbt : blockAt ctx n tgt = some tb := by
      simpa [blockAt, hf] using hfind
    simp only [armCheck, edgeCheck, hbt, hp, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] at hArm
    obtain ⟨⟨⟨⟨hloc, hdep⟩, _⟩, hjpsub⟩, hvm⟩ := hArm
    refine ⟨i, hi, s, ks, _, cs, hn, StackSegs.of_segs hrun cs, ?_⟩
    refine jump_rel hrel hfind hloc hdep hbody.symm ?_ ?_ hguarded
    · intro p hmem
      have hpn : p ∈ n.varMap := by simpa using hvm p hmem
      obtain ⟨val, hval, hmt⟩ := hv p hpn
      exact ⟨val, hval, by simpa [jumpCursor, hp, LowerProofs.bindBlockParams, bindParallelVals] using hmt⟩
    · simpa [jumpCursor, hp, LowerProofs.bindBlockParams, bindParallelVals] using jp_subset hjpsub hj

def checkSwitchChain (ctx : LowerCtx) (n : LowerNode) (d : MonoVar)
    (alts : List (Nat × List MonoVar × MonoCode)) (dflt : Option MonoCode) : Bool :=
  LowerControl.checkSwitchChain ctx n d alts dflt &&
    match n.irLoc.func? ctx.target, termAt ctx n with
    | some f, some t => switchGuards ctx n.kont.site n.irLoc.helperLabel? f alts dflt t n.irLoc.blockId
    | _, _ => false

theorem checkSwitchChain_sound {ctx : LowerCtx} {n : LowerNode} [JumpGuard ctx n] {d : MonoVar}
    {alts : List (Nat × List MonoVar × MonoCode)} {dflt : Option MonoCode}
    (hc : n.srcCode = .cases d alts dflt) (h : checkSwitchChain ctx n d alts dflt = true) :
    NodeSimulation ctx n := by
  obtain ⟨h, hguard⟩ := Bool.and_eq_true_iff.mp h
  refine sim_intro (fun v hv => nomatch hc.symm.trans hv) ?_
  intro ks x env k mc ic cs hrel code' env' k' mc' hstep
  rw [hc] at hstep
  cases hstep with
  | casesTake hJ =>
    unfold LowerControl.checkSwitchChain at h
    split at h
    next r f t hl hf hT =>
      cases hs : switchChain? f r alts dflt t with
      | none => simp [hs] at h
      | some arms =>
        simp only [hs, List.all_eq_true] at h
        obtain ⟨_, env0, k0, mc0, hms, _, hk, hd, hfunc, hb, ⟨blk, hblk, hstmts⟩,
          hm, hh, hsp, hro, hv, hj⟩ := id hrel
        cases hms
        have hff : ic.func = f := Option.some.inj (hfunc.symm.trans hf)
        have hterm := hT
        unfold termAt at hterm
        simp only [hfunc] at hterm
        rw [← hb, hblk] at hterm
        dsimp only at hterm
        split at hterm
        next hle =>
          have ht : blk.term = t := Option.some.inj hterm
          have hnil : ic.stmts = [] := by
            rw [hstmts]
            exact List.drop_eq_nil_of_le (by simpa using hle)
          have ha : ∀ a ∈ arms, ∃ tb, findBlock? f.blocks.toList a.2 = some tb ∧ tb.params = #[] := by
            intro a ha
            have hcheck := (Bool.and_eq_true_iff.mp (h a ha)).2
            cases hbt : blockAt ctx n a.2 with
            | none => simp [hbt] at hcheck
            | some tb =>
              refine ⟨tb, ?_, ?_⟩
              · simpa [blockAt, hf] using hbt
              · simpa [hbt] using hcheck
          obtain ⟨val, hval, hmt⟩ := hv _ (lookup_mem hl)
          unfold casesTarget at hJ
          rw [hval] at hJ
          cases val with
          | scalar w =>
            obtain ⟨rfl, tgt, tb, hmem, hfind, hp, hrun, hguarded⟩ :=
              switch_guarded hs hff (hff ▸ hblk) ht hnil ha env w env' code' hJ hmt hf
                (by simpa only [hf, hT, ← hb] using hguard)
            have hA := (Bool.and_eq_true_iff.mp (h (code', tgt) hmem)).1
            apply switchArm_sound hA hrel (hff ▸ hfind) hp
            · simpa [jumpCursor, hp, LowerProofs.bindBlockParams, bindParallelVals] using hrun
            · simpa [jumpCursor, hp, LowerProofs.bindBlockParams, bindParallelVals] using hguarded
          | nat _ => exact absurd hmt (by simp [VarRep.Matches])
          | ctor _ _ => exact absurd hmt (by simp [VarRep.Matches])
          | erased => exact absurd hmt (by simp [VarRep.Matches])
        next => simp_all
    next => simp at h


theorem checkFold_sound {ctx : LowerCtx} {n : LowerNode} {d : MonoVar}
    {alts : List (Nat × List MonoVar × MonoCode)} {dflt : Option MonoCode}
    (hc : n.srcCode = .cases d alts dflt) (h : checkFold ctx n d alts dflt = true) :
    NodeSimulation ctx n := by
  refine sim_intro (fun v hv => nomatch hc.symm.trans hv) ?_
  intro ks x env k mc ic cs hrel code' env' k' mc' hstep
  rw [hc] at hstep
  cases hstep with
  | casesTake hJ =>
    unfold checkFold at h
    cases hl : n.varMap.lookup? d with
    | none => simp [hl] at h
    | some rep =>
      cases rep with
      | ctorTag tag fields =>
        cases hsu : n.succs with
        | nil => simp [hl, hsu] at h
        | cons i rest =>
          cases rest with
          | cons _ _ => simp [hl, hsu] at h
          | nil =>
            cases hn : ctx.cert.nodes[i]? with
            | none => simp [hl, hsu, hn] at h
            | some s =>
              simp only [hl, hsu, hn, Bool.and_eq_true, decide_eq_true_eq] at h
              obtain ⟨⟨⟨hloc, hdep⟩, hjpsub⟩, hsel⟩ := h
              obtain ⟨_, env0, k0, mc0, hms, _, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩, hm, hh, hsp, hro,
                hv, hj⟩ := (id hrel)
              cases hms
              obtain ⟨val, hval, hmt⟩ := hv _ (lookup_mem hl)
              unfold casesTarget at hJ
              rw [hval] at hJ
              cases val with
              | ctor t vs =>
                obtain ⟨rfl, hml⟩ := hmt
                simp only [selectAlt] at hJ
                refine ⟨i, by simp, s, ks, ic, cs, hn, .refl _, ?_⟩
                cases hf1 : alts.find? (fun a => a.1 == tag) with
                | none =>
                  rw [hf1] at hJ hsel
                  cases hd1 : dflt with
                  | none =>
                    rw [hd1] at hsel
                    simp at hsel
                  | some b0 =>
                    rw [hd1] at hJ hsel
                    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hJ
                    obtain ⟨rfl, rfl⟩ := hJ
                    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hsel
                    exact same_rel hrel hloc hdep hsel.1.symm
                      (fun p hp => hv p (hsel.2 p hp)) (jp_subset hjpsub hj)
                | some alt =>
                  obtain ⟨a0, ps, b⟩ := alt
                  rw [hf1] at hJ hsel
                  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hJ
                  obtain ⟨e1, hbind, rfl, rfl⟩ := hJ
                  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hsel
                  obtain ⟨⟨⟨hsb, hnd⟩, _⟩, hall⟩ := hsel
                  refine same_rel hrel hloc hdep hsb.symm ?_ ?_
                  · intro p hp
                    have hp' := hall p hp
                    by_cases hpp : p.1 ∈ ps
                    · simp only [hpp, ↓reduceIte, decide_eq_true_eq] at hp'
                      exact bindAll_zip_matches ps fields vs env _ hbind hnd hml p.1 p.2 hp'
                    · simp only [hpp, ↓reduceIte, decide_eq_true_eq] at hp'
                      obtain ⟨v0, hv0, hm0⟩ := hv p hp'
                      exact ⟨v0, (bindAll_not_mem ps vs env _ hbind hpp).trans hv0, hm0⟩
                  · rw [bindAll_jps env ps vs _ hbind]
                    exact jp_subset hjpsub hj
              | scalar _ => exact absurd hmt (by simp [VarRep.Matches])
              | nat _ => exact absurd hmt (by simp [VarRep.Matches])
              | erased => exact absurd hmt (by simp [VarRep.Matches])
      | reg _ => simp [hl] at h
      | boolReg _ => simp [hl] at h
      | constScalar _ => simp [hl] at h
      | constNat _ => simp [hl] at h
      | erased => simp [hl] at h
      | joinedStep _ _ => simp [hl] at h
      | joinedPair _ _ _ => simp [hl] at h


theorem checkJp_sound {ctx : LowerCtx} {n : LowerNode} {j : MonoVar} {ps : List MonoVar}
    {jb body : MonoCode} (hc : n.srcCode = .jp j ps jb body)
    (h : checkJp ctx n j ps jb body = true) : NodeSimulation ctx n := by
  refine sim_intro (fun v hv => nomatch hc.symm.trans hv) ?_
  intro ks x env k mc ic cs hrel code' env' k' mc' hstep
  rw [hc] at hstep
  cases hstep with
  | jpDef =>
    unfold checkJp at h
    cases hsu : n.succs with
    | nil => simp [hsu] at h
    | cons i rest =>
      cases rest with
      | cons _ _ => simp [hsu] at h
      | nil =>
        cases hn : ctx.cert.nodes[i]? with
        | none => simp [hsu, hn] at h
        | some s =>
          simp only [hsu, hn, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
          obtain ⟨⟨⟨⟨⟨hbody, hloc⟩, hdep⟩, hvars⟩, _⟩, hjps⟩ := h
          obtain ⟨_, env0, k0, mc0, hms, _, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩, hm, hh, hsp, hro,
            hv, hj⟩ := (id hrel)
          cases hms
          refine ⟨i, by simp, s, ks, ic, cs, hn, .refl _, ?_⟩
          refine same_rel hrel hloc hdep hbody.symm
            (fun p hp => hv p (hvars p hp)) ?_
          cases hj with
          | mk h1 h2 =>
            refine .mk ?_ ?_
            · intro q hq
              by_cases hqj : q.1 = j
              · have he := hjps q hq
                simp only [hqj, ↓reduceIte] at he
                unfold jpEntryOK at he
                cases hq2 : ctx.cert.nodes[q.2]? with
                | none => simp [hq2] at he
                | some e =>
                  simp only [hq2, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                    Bool.or_eq_true] at he
                  obtain ⟨⟨⟨⟨⟨⟨hes, _⟩, _⟩, hfst⟩, hall⟩, _⟩, _⟩ := he
                  refine ⟨⟨ps, jb, env.vars, env.jps⟩, e, ?_, rfl, hes, hfst, ?_⟩
                  · rw [hqj]
                    exact findJpIn_head j _ _
                  · intro p hp hpn
                    rcases hall p hp with hpp | hpp
                    · exact absurd hpp (by simpa using hpn)
                    · exact hv p hpp
              · have hqn : q ∈ n.jpMap := by
                  have he := hjps q hq
                  simpa [hqj] using he
                obtain ⟨jp, n', hfi, hn', hb', hpar, hcap⟩ := h1 q hqn
                exact ⟨jp, n', (findJpIn_tail j q.1 _ _ hqj).trans hfi, hn', hb', hpar, hcap⟩
            · intro q hq jp n' hfi hn'
              by_cases hqj : q.1 = j
              · have he := hjps q hq
                simp only [hqj, ↓reduceIte] at he
                unfold jpEntryOK at he
                cases hq2 : ctx.cert.nodes[q.2]? with
                | none => simp [hq2] at he
                | some e =>
                  simp only [hq2, Bool.and_eq_true, decide_eq_true_eq] at he
                  obtain ⟨⟨⟨⟨⟨⟨_, hsub⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := he
                  have hfi' : findJpIn ((j, (⟨ps, jb, env.vars, env.jps⟩ : MonoJp)) :: env.jps)
                      q.1 = some jp := hfi
                  rw [hqj, findJpIn_head] at hfi'
                  have hjp : (⟨ps, jb, env.vars, env.jps⟩ : MonoJp) = jp := Option.some.inj hfi'
                  have hne : e = n' := Option.some.inj (hq2.symm.trans hn')
                  subst hjp
                  subst hne
                  exact jp_subset hsub (.mk h1 h2)
              · have hqn : q ∈ n.jpMap := by
                  have he := hjps q hq
                  simpa [hqj] using he
                exact h2 q hqn jp n' ((findJpIn_tail j q.1 _ _ hqj).symm.trans hfi) hn'


theorem checkJmp_sound {ctx : LowerCtx} {n : LowerNode} [JumpGuard ctx n] {j : MonoVar} {args : List MonoAtom}
    (hc : n.srcCode = .jmp j args) (h : checkJmp ctx n j args = true) :
    NodeSimulation ctx n := by
  refine sim_intro (fun v hv => nomatch hc.symm.trans hv) ?_
  intro ks x env k mc ic cs hrel code' env' k' mc' hstep
  rw [hc] at hstep
  cases hstep with
  | jmp hJ =>
    have hJ0 := hJ
    unfold checkJmp at h
    cases hT : termAt ctx n with
    | none => simp [hT] at h
    | some t =>
      cases t with
      | jmp tgt irArgs =>
        cases hq : n.jpMap.find? (fun q => q.1 == j) with
        | none => simp [hT, hq] at h
        | some q =>
          cases hs : ctx.cert.nodes[q.2]? with
          | none => simp [hT, hq, hs] at h
          | some s =>
            cases hbt : blockAt ctx n tgt with
            | none => simp [hT, hq, hs, hbt] at h
            | some tb =>
              cases hfields : joinFields ((s.varMap.take args.length).map Prod.snd)
                  tb.params.toList irArgs.toList with
              | none => simp only [hT, hq, hs, hbt, hfields, Bool.and_false, Bool.false_eq_true] at h
              | some fields =>
                simp only [hT, hq, hs, hbt, hfields, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                  List.contains_iff_mem] at h
                obtain ⟨hsucc, ⟨⟨⟨hEdge, hflds⟩, hsnd⟩, hnd⟩, hdrop⟩ := h
                have hqm : q ∈ n.jpMap := List.mem_of_find?_eq_some hq
                have hqj : q.1 = j := by simpa using List.find?_some hq
                obtain ⟨_, env0, k0, mc0, hms, _, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩, hm, hh, hsp,
                  hro, hv, hj⟩ := (id hrel)
                cases hms
                have hj0 := hj
                obtain ⟨tb', hbt', hfind, _, hndp, hprot, hloc, hdep, hstep⟩ :=
                  edge_run hT rfl hEdge hf hb hblk hstmts
                have htb : tb' = tb := Option.some.inj (hbt'.symm.trans hbt)
                subst htb
                refine ⟨q.2, hsucc, s, ks, _, cs, hs, StackSegs.of_segs (IRSegs.single hstep) cs, ?_⟩
                unfold jmpTarget at hJ
                cases hfj : env.findJp j with
                | none => simp [hfj] at hJ
                | some jp =>
                  cases hev : evalAtoms env args with
                  | none => simp [hfj, hev] at hJ
                  | some xs =>
                    simp only [hfj, hev, Option.map_eq_some_iff, Prod.mk.injEq] at hJ
                    obtain ⟨e1, hbind, rfl, rfl⟩ := hJ
                    cases hj0 with
                    | mk h1 h2 =>
                      obtain ⟨jp0, s0, hfi, hn0, hb0, hpar, hcap⟩ := h1 q hqm
                      have hfi' : findJpIn env.jps j = some jp0 := hqj ▸ hfi
                      have hjp : jp0 = jp := Option.some.inj (hfi'.symm.trans hfj)
                      have hs0 : s0 = s := Option.some.inj (hn0.symm.trans hs)
                      subst hjp
                      subst hs0
                      obtain ⟨vs, hevs, hml⟩ := fields_sound' hv hflds
                      have hvs : vs = xs := Option.some.inj (hevs.symm.trans hev)
                      subst hvs
                      have hlen : jp0.params.length = args.length :=
                        (bindAll_length _ _ _ _ hbind).trans
                          ((matchesList_length _ _ hml).symm.trans
                            (checkFields_length _ _ _ hflds).symm)
                      rw [hlen] at hpar
                      have hndps : listNoDup jp0.params = true := hpar ▸ hnd
                      have htake : s0.varMap.take args.length =
                          jp0.params.zip ((s0.varMap.take args.length).map Prod.snd) := by
                        rw [← hpar]
                        exact (zip_fst_snd _).symm
                      have hpost := joinFields_matches _ _ _ _ _ hfields
                        (bpv_zip ic.st.vregs tb'.params.toList irArgs.toList ic.st hndp) hml
                      refine jump_rel hrel hfind hloc hdep hb0.symm ?_ ?_
                        (.single_checked JumpGuard.departure ⟨hf, hb, blk, hblk, hstmts⟩ hstep)
                      · intro p hp
                        have hsplit : p ∈ s0.varMap.take args.length ∨ p ∈ s0.varMap.drop args.length := by
                          rw [← List.mem_append, List.take_append_drop]
                          exact hp
                        rcases hsplit with ht | hdr
                        · rw [htake] at ht
                          exact bindAll_zip_matches jp0.params _ vs _ e1 hbind hndps hpost p.1 p.2 ht
                        · have hdp := hdrop p hdr
                          have hpn : p.1 ∉ jp0.params := hpar ▸ hdp.1
                          obtain ⟨val, hjv, hmt⟩ := hcap p (List.mem_of_mem_drop hdr) hpn
                          exact ⟨val, (bindAll_not_mem jp0.params vs _ e1 hbind hpn).trans hjv,
                            matches_bbp tb'.params irArgs ic.st hdp.2 hmt⟩
                      · have hjr := JpEnvRel.jmp hj hqm (by simpa only [hqj] using hJ0) hs
                        exact jp_bbp tb'.params irArgs hprot hjr
      | _ => simp [hT] at h

theorem joinedArm_sound {ctx : LowerCtx} {n : LowerNode} [JumpGuard ctx n] {payload : VReg}
    {ps : List MonoVar} {body : MonoCode} {tgt : BlockId}
    {ks : List CallFrameRel} {x : Input} {env env' : MonoEnv} {k : MonoKont}
    {mc : MonoMach} {ic : IRCursor} {cs : List IRCursor} {t : Term}
    (hA : joinedArm ctx n payload ps body tgt = true)
    (hrel : StateRel ctx n ks x (.running n.srcCode env k mc) ic cs)
    (hbind : bindAll env ps [.scalar (ic.st.vregs payload), .erased] = some env')
    (hT : termAt ctx n = some t) (hE : evalIRTerm t ic.st = .jump tgt #[]) :
    ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
      StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
      StateRel ctx n' ks' x (.running body env' k mc) ic' cs' := by
  simp only [joinedArm, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hA
  obtain ⟨⟨hnd, _⟩, i, hi, ha⟩ := hA
  split at ha
  next s tb hn htb =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ha
    obtain ⟨⟨⟨⟨hbody, hparams⟩, hedge⟩, hjpsub⟩, hvars⟩ := ha
    have hrel0 := hrel
    obtain ⟨_, _, _, _, hms, _, _, _, hf, hb, ⟨blk, hblk, hstmts⟩, _, _, _, _, hv, hj⟩ := hrel0
    cases hms
    obtain ⟨tb', htb', hfind, _, _, hprot, hloc, hflow, hstep⟩ :=
      edge_run hT hE hedge hf hb hblk hstmts
    cases Option.some.inj (htb.symm.trans htb')
    have hst : (jumpCursor ic tb tgt #[]).st = ic.st := by
      simp [jumpCursor, hparams, bindBlockParams_empty]
    refine ⟨i, hi, s, ks, _, cs, hn, StackSegs.of_segs (IRSegs.single hstep) cs, ?_⟩
    refine jump_rel hrel hfind hloc hflow hbody.symm ?_ ?_
      (.single_checked JumpGuard.departure ⟨hf, hb, blk, hblk, hstmts⟩ hstep)
    · intro p hp
      rw [hst]
      by_cases hmem : p.1 ∈ ps
      · have hzip := hvars p hp
        simp only [hmem, ↓reduceIte, decide_eq_true_eq] at hzip
        exact bindAll_zip_matches ps [.reg payload, .erased] _ env env' hbind hnd
          (by simp [VarRep.MatchesList, VarRep.Matches]) p.1 p.2 hzip
      · have hmem' := hvars p hp
        simp only [hmem, ↓reduceIte, decide_eq_true_eq] at hmem'
        obtain ⟨v, he, hm⟩ := hv p hmem'
        exact ⟨v, (bindAll_not_mem ps _ env env' hbind hmem).trans he, hm⟩
    · rw [hst, bindAll_jps env ps _ env' hbind]
      exact jp_subset hjpsub hj
  next => contradiction

theorem checkJoinedStepCases_sound {ctx : LowerCtx} {n : LowerNode} [JumpGuard ctx n]
    (h : checkJoinedStepCases ctx n = true) : NodeSimulation ctx n := by
  unfold checkJoinedStepCases at h
  split at h
  next d ps okBody qs errBody hc =>
    split at h
    next tag payload r imm ok ys err ns hl ht =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl, rfl, rfl, rfl⟩, hok⟩, herr⟩ := h
      refine sim_intro (fun v hv => nomatch hc.symm.trans hv) ?_
      intro ks x env k mc ic cs hr code' env' k' mc' hs
      have hr0 := hr
      obtain ⟨_, _, _, _, hms, _, _, _, _, _, _, _, _, _, _, hv, _⟩ := hr0
      cases hms
      obtain ⟨v, he, hm⟩ := hv _ (lookup_mem hl)
      change v = .ctor (if ic.st.vregs tag = 0 then 0 else 1)
        [.scalar (ic.st.vregs payload), .erased] at hm
      subst v
      rw [hc] at hs
      cases hs with
      | casesTake htake =>
        have hzext : signExt32 0 = 0 := rfl
        by_cases hz : ic.st.vregs tag = 0
        · simp [casesTarget, he, hz, selectAlt] at htake
          obtain ⟨e, hb, rfl, rfl⟩ := htake
          exact joinedArm_sound hok hr hb ht (by simp [evalIRTerm, CmpOp.evalU64, hzext, hz])
        · simp [casesTarget, he, hz, selectAlt] at htake
          obtain ⟨e, hb, rfl, rfl⟩ := htake
          exact joinedArm_sound herr hr hb ht (by simp [evalIRTerm, CmpOp.evalU64, hzext, hz])
    next => contradiction
  next => contradiction

theorem joinedPairOkArm_sound {ctx : LowerCtx} {n : LowerNode} [JumpGuard ctx n]
    {v1 v2 : VReg} {ps : List MonoVar} {body : MonoCode} {tgt : BlockId}
    {ks : List CallFrameRel} {x : Input} {env env' : MonoEnv} {k : MonoKont}
    {mc : MonoMach} {ic : IRCursor} {cs : List IRCursor} {t : Term}
    (hA : joinedPairOkArm ctx n v1 v2 ps body tgt = true)
    (hrel : StateRel ctx n ks x (.running n.srcCode env k mc) ic cs)
    (hbind : bindAll env ps
      [.ctor LowerSource.pairTag [.scalar (ic.st.vregs v1), .scalar (ic.st.vregs v2)], .erased] =
      some env')
    (hT : termAt ctx n = some t) (hE : evalIRTerm t ic.st = .jump tgt #[]) :
    ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
      StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
      StateRel ctx n' ks' x (.running body env' k mc) ic' cs' := by
  simp only [joinedPairOkArm, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hA
  obtain ⟨⟨hnd, _⟩, i, hi, ha⟩ := hA
  split at ha
  next s tb hn htb =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ha
    obtain ⟨⟨⟨⟨hbody, hparams⟩, hedge⟩, hjpsub⟩, hvars⟩ := ha
    have hrel0 := hrel
    obtain ⟨_, _, _, _, hms, _, _, _, hf, hb, ⟨blk, hblk, hstmts⟩, _, _, _, _, hv, hj⟩ := hrel0
    cases hms
    obtain ⟨tb', htb', hfind, _, _, hprot, hloc, hflow, hstep⟩ :=
      edge_run hT hE hedge hf hb hblk hstmts
    cases Option.some.inj (htb.symm.trans htb')
    have hst : (jumpCursor ic tb tgt #[]).st = ic.st := by
      simp [jumpCursor, hparams, bindBlockParams_empty]
    refine ⟨i, hi, s, ks, _, cs, hn, StackSegs.of_segs (IRSegs.single hstep) cs, ?_⟩
    refine jump_rel hrel hfind hloc hflow hbody.symm ?_ ?_
      (.single_checked JumpGuard.departure ⟨hf, hb, blk, hblk, hstmts⟩ hstep)
    · intro p hp
      rw [hst]
      by_cases hmem : p.1 ∈ ps
      · have hzip := hvars p hp
        simp only [hmem, ↓reduceIte, decide_eq_true_eq] at hzip
        exact bindAll_zip_matches ps [.ctorTag LowerSource.pairTag [.reg v1, .reg v2], .erased] _
          env env' hbind hnd (by simp [VarRep.MatchesList, VarRep.Matches]) p.1 p.2 hzip
      · have hmem' := hvars p hp
        simp only [hmem, ↓reduceIte, decide_eq_true_eq] at hmem'
        obtain ⟨v, he, hm⟩ := hv p hmem'
        exact ⟨v, (bindAll_not_mem ps _ env env' hbind hmem).trans he, hm⟩
    · rw [hst, bindAll_jps env ps _ env' hbind]
      exact jp_subset hjpsub hj
  next => contradiction

theorem checkJoinedPairCases_sound {ctx : LowerCtx} {n : LowerNode} [JumpGuard ctx n]
    (h : checkJoinedPairCases ctx n = true) : NodeSimulation ctx n := by
  unfold checkJoinedPairCases at h
  split at h
  next d ps okBody qs errBody hc =>
    split at h
    next tag v1 v2 r imm ok ys err ns hl ht =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl, rfl, rfl, rfl⟩, hok⟩, herr⟩ := h
      refine sim_intro (fun v hv => nomatch hc.symm.trans hv) ?_
      intro ks x env k mc ic cs hr code' env' k' mc' hs
      have hr0 := hr
      obtain ⟨_, _, _, _, hms, _, _, _, _, _, _, _, _, _, _, hv, _⟩ := hr0
      cases hms
      obtain ⟨v, he, hm⟩ := hv _ (lookup_mem hl)
      rw [hc] at hs
      cases hs with
      | casesTake htake =>
        have hzext : signExt32 0 = 0 := rfl
        by_cases hz : ic.st.vregs tag = 0
        · simp only [VarRep.Matches, hz, ↓reduceIte] at hm
          subst v
          simp [casesTarget, he, selectAlt] at htake
          obtain ⟨e, hb, rfl, rfl⟩ := htake
          exact joinedPairOkArm_sound hok hr hb ht (by simp [evalIRTerm, CmpOp.evalU64, hzext, hz])
        · simp only [VarRep.Matches, hz, ↓reduceIte] at hm
          subst v
          simp [casesTarget, he, selectAlt] at htake
          obtain ⟨e, hb, rfl, rfl⟩ := htake
          exact joinedArm_sound herr hr hb ht (by simp [evalIRTerm, CmpOp.evalU64, hzext, hz])
    next => contradiction
  next => contradiction

theorem checkFoldedJoinedStepCases_sound {ctx : LowerCtx} {n : LowerNode} [JumpGuard ctx n]
    (h : checkFoldedJoinedStepCases ctx n = true) : NodeSimulation ctx n := by
  unfold checkFoldedJoinedStepCases at h
  split at h
  next d alts dflt hc =>
    split at h
    next tag payload b tgt args hl hb ht =>
      obtain ⟨hshape, hArm⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨rfl, _⟩ := of_decide_eq_true hshape
      split at hArm
      next armTag ps body hfind =>
        refine sim_intro (fun v hv => nomatch hc.symm.trans hv) ?_
        intro ks x env k mc ic cs hr code' env' k' mc' hs
        have hr0 := hr
        obtain ⟨_, _, _, _, hms, _, _, _, _, _, _, _, _, _, _, hv, _⟩ := hr0
        cases hms
        obtain ⟨v, he, hm⟩ := hv _ (lookup_mem hl)
        have hm := ctor_payload_match hm
        subst v
        rw [hc] at hs
        cases hs with
        | casesTake htake =>
          simp [casesTarget, he, selectAlt, hfind] at htake
          obtain ⟨e, hbind, rfl, rfl⟩ := htake
          exact joinedArm_sound hArm hr hbind ht rfl
      next => contradiction
    next => contradiction
  next => contradiction

theorem joinedArmWith_sound {boolMode : Bool} {ctx : LowerCtx} {n : LowerNode} [JumpGuard ctx n] {payload : VReg}
    {ps : List MonoVar} {body : MonoCode} {tgt : BlockId}
    {ks : List CallFrameRel} {x : Input} {env env' : MonoEnv} {k : MonoKont}
    {mc : MonoMach} {ic : IRCursor} {cs : List IRCursor} {t : Term} {v : MonoVal}
    (hA : joinedArmWith boolMode ctx n payload ps body tgt = true)
    (hrel : StateRel ctx n ks x (.running n.srcCode env k mc) ic cs)
    (hval : (okResultRep boolMode payload).Matches ic.st v)
    (hbind : bindAll env ps [v, .erased] = some env')
    (hT : termAt ctx n = some t) (hE : evalIRTerm t ic.st = .jump tgt #[]) :
    ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
      StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
      StateRel ctx n' ks' x (.running body env' k mc) ic' cs' := by
  simp only [joinedArmWith, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hA
  obtain ⟨⟨hnd, _⟩, i, hi, ha⟩ := hA
  split at ha
  next s tb hn htb =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ha
    obtain ⟨⟨⟨⟨hbody, hparams⟩, hedge⟩, hjpsub⟩, hvars⟩ := ha
    have hrel0 := hrel
    obtain ⟨_, _, _, _, hms, _, _, _, hf, hb, ⟨blk, hblk, hstmts⟩, _, _, _, _, hv, hj⟩ := hrel0
    cases hms
    obtain ⟨tb', htb', hfind, _, _, hprot, hloc, hflow, hstep⟩ :=
      edge_run hT hE hedge hf hb hblk hstmts
    cases Option.some.inj (htb.symm.trans htb')
    have hst : (jumpCursor ic tb tgt #[]).st = ic.st := by
      simp [jumpCursor, hparams, bindBlockParams_empty]
    refine ⟨i, hi, s, ks, _, cs, hn, StackSegs.of_segs (IRSegs.single hstep) cs, ?_⟩
    refine jump_rel hrel hfind hloc hflow hbody.symm ?_ ?_
      (.single_checked JumpGuard.departure ⟨hf, hb, blk, hblk, hstmts⟩ hstep)
    · intro p hp
      rw [hst]
      by_cases hmem : p.1 ∈ ps
      · have hzip := hvars p hp
        simp only [hmem, ↓reduceIte, decide_eq_true_eq] at hzip
        exact bindAll_zip_matches ps [okResultRep boolMode payload, .erased] _ env env' hbind hnd
          (by simp [VarRep.MatchesList, VarRep.Matches, hval]) p.1 p.2 hzip
      · have hmem' := hvars p hp
        simp only [hmem, ↓reduceIte, decide_eq_true_eq] at hmem'
        obtain ⟨v, he, hm⟩ := hv p hmem'
        exact ⟨v, (bindAll_not_mem ps _ env env' hbind hmem).trans he, hm⟩
    · rw [hst, bindAll_jps env ps _ env' hbind]
      exact jp_subset hjpsub hj
  next => contradiction

theorem checkFoldedBoolJoinedStepCases_sound {ctx : LowerCtx} {n : LowerNode} [JumpGuard ctx n]
    (h : checkFoldedBoolJoinedStepCases ctx n = true) : NodeSimulation ctx n := by
  unfold checkFoldedBoolJoinedStepCases at h
  split at h
  next d alts dflt hc =>
    split at h
    next tag payload b tgt args hl hb ht =>
      obtain ⟨hshape, hArm⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨rfl, _⟩ := of_decide_eq_true hshape
      split at hArm
      next armTag ps body hfind =>
        refine sim_intro (fun v hv => nomatch hc.symm.trans hv) ?_
        intro ks x env k mc ic cs hr code' env' k' mc' hs
        have hr0 := hr
        obtain ⟨_, _, _, _, hms, _, _, _, _, _, _, _, _, _, _, hv, _⟩ := hr0
        cases hms
        obtain ⟨v, he, hm⟩ := hv _ (lookup_mem hl)
        obtain ⟨a, rfl, hval⟩ := ctor_pair_match hm
        rw [hc] at hs
        cases hs with
        | casesTake htake =>
          simp [casesTarget, he, selectAlt, hfind] at htake
          obtain ⟨e, hbind, rfl, rfl⟩ := htake
          exact joinedArmWith_sound hArm hr hval hbind ht rfl
      next => contradiction
    next => contradiction
  next => contradiction

def checkControl (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .control &&
  match n.srcCode with
  | .cases d alts dflt =>
    checkFoldedBoolJoinedStepCases ctx n ||
      (checkFoldedJoinedStepCases ctx n || checkJoinedStepCases ctx n || checkJoinedPairCases ctx n) ||
      (checkFold ctx n d alts dflt || checkBranch ctx n d alts dflt || checkSwitchChain ctx n d alts dflt)
  | .jp j ps jb body => checkJp ctx n j ps jb body
  | .jmp j args => checkJmp ctx n j args
  | _ => false

theorem checkControl_sound (ctx : LowerCtx) (n : LowerNode) [JumpGuard ctx n]
    (h : checkControl ctx n = true) : NodeSimulation ctx n := by
  unfold checkControl at h
  obtain ⟨_, h⟩ := Bool.and_eq_true_iff.mp h
  cases hc : n.srcCode with
  | cases d alts dflt =>
    simp only [hc, Bool.or_eq_true] at h
    rcases h with (h | ((h | h) | h)) | (h | h) | h
    · exact checkFoldedBoolJoinedStepCases_sound h
    · exact checkFoldedJoinedStepCases_sound h
    · exact checkJoinedStepCases_sound h
    · exact checkJoinedPairCases_sound h
    · exact checkFold_sound hc h
    · exact checkBranch_sound hc h
    · exact checkSwitchChain_sound hc h
  | jp j ps jb body =>
    simp only [hc] at h
    exact checkJp_sound hc h
  | jmp j args =>
    simp only [hc] at h
    exact checkJmp_sound hc h
  | letBind _ _ _ => simp [hc] at h
  | ret _ => simp [hc] at h
  | unreach => simp [hc] at h

end Control

namespace Fold
open LeanSVM.Compiler.LowerFold
private theorem matchesList_nil {st : IRState} {vs : List MonoVal}
    (h : VarRep.MatchesList st [] vs) : vs = [] := by
  cases vs with
  | nil => rfl
  | cons _ _ => simp [VarRep.MatchesList] at h

private theorem resolve_target {rep : VarRep} {st : IRState} {val : MonoVal}
    {alts : List (Nat × List MonoVar × MonoCode)} {dflt : Option MonoCode}
    {body : MonoCode} {env : MonoEnv} {scrut : MonoVar}
    (hm : rep.Matches st val) (hv : env.vars scrut = some val)
    (hr : resolveBody rep alts dflt = some body) :
    casesTarget env scrut alts dflt = some (env, body) := by
  cases rep with
  | joinedStep _ _ => simp [resolveBody, repTag?] at hr
  | joinedPair _ _ _ => simp [resolveBody, repTag?] at hr
  | reg _ => simp [resolveBody, repTag?] at hr
  | boolReg _ => simp [resolveBody, repTag?] at hr
  | erased => simp [resolveBody, repTag?] at hr
  | constScalar v =>
    cases val with
    | scalar a =>
      simp only [VarRep.Matches] at hm
      subst hm
      unfold resolveBody at hr
      simp only [repTag?] at hr
      cases hfind : alts.find? (fun x => x.1 == v.toNat) with
      | none =>
        simp only [hfind] at hr
        unfold casesTarget
        rw [hv]
        simp [selectAlt, hfind, hr]
      | some triple =>
        obtain ⟨_, ps, b⟩ := triple
        simp only [hfind, payloadFree, Bool.and_true] at hr
        cases hps : decide (ps = [])
        · simp [hps] at hr
        · simp only [hps, ite_true, Option.some.injEq] at hr
          subst hr
          have hnil : ps = [] := of_decide_eq_true hps
          subst ps
          unfold casesTarget
          rw [hv]
          simp [selectAlt, hfind, bindAll]
    | nat _ => exact absurd hm (by simp [VarRep.Matches])
    | ctor _ _ => exact absurd hm (by simp [VarRep.Matches])
    | erased => exact absurd hm (by simp [VarRep.Matches])
  | constNat n =>
    cases val with
    | nat a =>
      simp only [VarRep.Matches] at hm
      subst hm
      unfold resolveBody at hr
      simp only [repTag?] at hr
      cases hfind : alts.find? (fun x => x.1 == n) with
      | none =>
        simp only [hfind] at hr
        unfold casesTarget
        rw [hv]
        simp [selectAlt, hfind, hr]
      | some triple =>
        obtain ⟨_, ps, b⟩ := triple
        simp only [hfind, payloadFree, Bool.and_true] at hr
        cases hps : decide (ps = [])
        · simp [hps] at hr
        · simp only [hps, ite_true, Option.some.injEq] at hr
          subst hr
          have hnil : ps = [] := of_decide_eq_true hps
          subst ps
          unfold casesTarget
          rw [hv]
          simp [selectAlt, hfind, bindAll]
    | scalar _ => exact absurd hm (by simp [VarRep.Matches])
    | ctor _ _ => exact absurd hm (by simp [VarRep.Matches])
    | erased => exact absurd hm (by simp [VarRep.Matches])
  | ctorTag t fs =>
    cases val with
    | ctor t' vs =>
      simp only [VarRep.Matches] at hm
      obtain ⟨rfl, hfs⟩ := hm
      unfold resolveBody at hr
      simp only [repTag?] at hr
      cases hfind : alts.find? (fun x => x.1 == t) with
      | none =>
        simp only [hfind] at hr
        unfold casesTarget
        rw [hv]
        simp [selectAlt, hfind, hr]
      | some triple =>
        obtain ⟨_, ps, b⟩ := triple
        simp only [hfind, payloadFree] at hr
        cases hcond : decide (ps = []) && decide (fs = [])
        · simp [hcond] at hr
        · simp only [hcond, ite_true, Option.some.injEq] at hr
          subst hr
          obtain ⟨hps, hfree⟩ := Bool.and_eq_true_iff.mp hcond
          have hps' : ps = [] := of_decide_eq_true hps
          have hfs' : fs = [] := of_decide_eq_true hfree
          subst ps
          subst fs
          have hvs : vs = [] := matchesList_nil hfs
          subst vs
          unfold casesTarget
          rw [hv]
          simp [selectAlt, hfind, bindAll]
    | scalar _ => exact absurd hm (by simp [VarRep.Matches])
    | nat _ => exact absurd hm (by simp [VarRep.Matches])
    | erased => exact absurd hm (by simp [VarRep.Matches])

private theorem drop_stmts {b : Block} {idx : Nat} (h : idx = b.stmts.size) :
    b.stmts.toList.drop idx = [] := by
  rw [h, ← Array.length_toList]
  exact List.drop_length

private theorem jmp_run {ctx : LowerCtx} {n s : LowerNode} {ic : IRCursor}
    {f : Func} {b : Block}
    (hf : n.irLoc.func? ctx.target = some ic.func)
    (hblk : findBlock? ic.func.blocks.toList ic.bid = some b)
    (hst : ic.stmts = b.stmts.toList.drop n.irLoc.stmtIdx)
    (hloc : locBlock? ctx n = some (f, b))
    (hjmp : checkJmp f b n s = true) :
    ∃ tgt tb, b.term = .jmp tgt #[] ∧ tb.params = #[] ∧
      findBlock? ic.func.blocks.toList tgt = some tb ∧
      s.irLoc = { n.irLoc with blockId := tgt, stmtIdx := 0 } ∧
      IRStep ctx.target ic
        { ic with bid := tgt, stmts := tb.stmts.toList, st := ic.st } := by
  unfold locBlock? at hloc
  cases hf' : n.irLoc.func? ctx.target with
  | none => simp [hf'] at hloc
  | some f0 =>
    cases hb' : findBlock? f0.blocks.toList n.irLoc.blockId with
    | none => simp [hf', hb'] at hloc
    | some b0 =>
      simp only [hf', hb', Option.some.injEq] at hloc
      have hf0 : f0 = f := (Prod.mk.inj hloc).1
      have hfeq : f = ic.func := by
        have hfunc : n.irLoc.func? ctx.target = some f := by
          simpa [hf0] using hf'
        exact Option.some.inj (hfunc.symm.trans hf)
      unfold checkJmp at hjmp
      obtain ⟨hidx, hrest⟩ := Bool.and_eq_true_iff.mp hjmp
      have hidx' : n.irLoc.stmtIdx = b.stmts.size := of_decide_eq_true hidx
      have hempty : ic.stmts = [] := by
        rw [hst]
        exact drop_stmts hidx'
      cases hterm : b.term with
      | jmp tgt args =>
        simp only [hterm] at hrest
        cases htb0 : findBlock? f.blocks.toList tgt with
        | none => simp [htb0] at hrest
        | some tb =>
          simp only [htb0, Bool.and_eq_true, decide_eq_true_eq] at hrest
          obtain ⟨⟨hargs, hparams⟩, hsil⟩ := hrest
          subst hargs
          have htb : findBlock? ic.func.blocks.toList tgt = some tb := by
            rw [← hfeq]
            exact htb0
          refine ⟨tgt, tb, rfl, hparams, htb, hsil, ?_⟩
          have hsz : ((#[] : Array VReg).size == tb.params.size) = true := by
            rw [hparams]
            rfl
          have heval : evalIRTerm b.term ic.st = .jump tgt #[] := by
            rw [hterm]
            rfl
          have hstep :=
            IRStep.jump (p := ctx.target) (c := ic) (blk := b) (tb := tb) (tgt := tgt)
              (args := #[]) hempty hblk heval htb hsz
          have hbind : bindBlockParams tb.params #[] ic.st = ic.st := by
            rw [hparams]
            exact bindBlockParams_empty ic.st
          simpa [hbind] using hstep
      | br _ _ _ _ _ => simp [hterm] at hrest
      | brCmp _ _ _ _ _ _ _ => simp [hterm] at hrest
      | brCmpImm _ _ _ _ _ _ _ => simp [hterm] at hrest
      | ret _ => simp [hterm] at hrest
      | unreach => simp [hterm] at hrest

/-- An accepted zero-fold node steps the source `cases` and the IR `jmp` together. -/
def checkZeroFold (ctx : LowerCtx) (n : LowerNode) : Bool :=
  pendingNotAt ctx n.kont.site n.irLoc && LowerFold.checkZeroFold ctx n

theorem checkZeroFold_sound : RuleSound checkZeroFold := by
  intro ctx n h
  obtain ⟨hguard, h⟩ := Bool.and_eq_true_iff.mp h
  unfold LowerFold.checkZeroFold at h
  cases hrule : n.rule == .zeroFold
  · simp [hrule] at h
  · simp only [hrule, Bool.true_and] at h
    cases hcode : n.srcCode with
    | cases scrut alts dflt =>
      cases hsucc : n.succs with
      | nil => simp [hcode, hsucc] at h
      | cons j rest =>
        cases rest with
        | cons _ _ => simp [hcode, hsucc] at h
        | nil =>
          simp only [hcode, hsucc] at h
          cases hn : ctx.cert.nodes[j]? with
          | none => simp [hn] at h
          | some s =>
            simp only [hn] at h
            cases hlook : n.varMap.lookup? scrut with
            | none =>
              cases hblock : locBlock? ctx n
              · simp [hlook, hblock] at h
              · simp [hlook, hblock] at h
            | some rep =>
              cases hblock : locBlock? ctx n with
              | none => simp [hlook, hblock] at h
              | some pair =>
                obtain ⟨f, b⟩ := pair
                simp only [hlook, hblock] at h
                cases hz : repIsZero? rep with
                | none =>
                  cases hbody : resolveBody rep alts dflt
                  · simp [hz, hbody] at h
                  · simp [hz, hbody] at h
                | some z =>
                  cases hbody : resolveBody rep alts dflt with
                  | none => simp [hz, hbody] at h
                  | some body =>
                    simp only [hz, hbody, Bool.and_eq_true] at h
                    obtain ⟨⟨_, hsuccOk⟩, hjmp⟩ := h
                    intro ks x ms ic cs hrel _
                    obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hbid, ⟨blk, hblk, hstmts⟩,
                      hm, hh, hsp, hro, hv, hj⟩ := hrel
                    subst hms
                    rw [hc, hcode]
                    refine ⟨?_, ?_⟩
                    · intro y hstep
                      cases hstep
                    · intro code' env' k' mc' hstep
                      cases hstep with
                      | casesTake ht =>
                        have hmem := lookup_mem hlook
                        obtain ⟨val, hval, hmatch⟩ := hv _ hmem
                        have hgood := resolve_target hmatch hval hbody
                        have hpair := Option.some.inj (hgood.symm.trans ht)
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
                        unfold succOk at hsuccOk
                        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hsuccOk
                        obtain ⟨⟨⟨hsrc, hdepth⟩, hjps⟩, hvars⟩ := hsuccOk
                        have hbb : blk = b := by
                          unfold locBlock? at hblock
                          rw [hf] at hblock
                          have hfind :
                              findBlock? ic.func.blocks.toList n.irLoc.blockId = some blk := by
                            rw [← hbid]
                            exact hblk
                          simp [hfind] at hblock
                          exact hblock.2
                        subst hbb
                        obtain ⟨tgt, tb, _, _, htb, hsil, hseg⟩ :=
                          jmp_run hf hblk hstmts hblock hjmp
                        refine ⟨j, by simp [hsucc], s, ks,
                          { ic with bid := tgt, stmts := tb.stmts.toList, st := ic.st }, cs,
                          hn, StackSegs.of_segs (.single hseg) cs, ?_⟩
                        refine ⟨body, env, k, mc, rfl, hsrc.symm, (by
                          simpa only [abiK, abiScopedK, hsil, hdepth.1] using
                            ABIFramesScoped.transport hk
                              (.single_checked hguard ⟨hf, hbid, blk, hblk, hstmts⟩ hseg) (fun _ _ => rfl)),
                          hdepth.depth hd, ?_, ?_, ?_, hm, hh,
                          hsp, hro, ?_, ?_⟩
                        · rw [hsil]
                          simp [IRLoc.func?]
                          exact hf
                        · rw [hsil]
                        · refine ⟨tb, htb, ?_⟩
                          · rw [hsil]
                            simp
                        · intro p hp
                          exact hv p (hvars p hp)
                        · exact jp_subset hjps hj
    | letBind _ _ _ => simp [hcode] at h
    | jp _ _ _ _ => simp [hcode] at h
    | jmp _ _ => simp [hcode] at h
    | ret _ => simp [hcode] at h
    | unreach => simp [hcode] at h


end Fold

namespace Arithmetic
open LeanSVM.Compiler.LowerArithmetic
/-- All prelude, guard, and selected-arm departures of the arithmetic diamond. -/
def checkDiamondGuards (ctx : LowerCtx) (n : LowerNode) (p : Plan) : Bool :=
  (checkSliceGuard ctx n.kont.site n.irLoc p.pre.length &&
    pendingNotAt ctx n.kont.site { n.irLoc with stmtIdx := n.irLoc.stmtIdx + p.pre.length }) &&
    checkSliceGuard ctx n.kont.site ⟨n.irLoc.helperLabel?, p.bZ, 0⟩ (p.zStmts.length + 1) &&
    checkSliceGuard ctx n.kont.site ⟨n.irLoc.helperLabel?, p.bN, 0⟩ 2

theorem pre_guarded (p : Plan) (ctx : LowerCtx) (site : Option (Nat × MonoVar))
    (ic : IRCursor) (hs : ic.stmts = p.pre)
    (hreg : p.regsOk = true) {a b : UInt64} (ha : ic.st.vregs p.rNum = a)
    (hb : ic.st.vregs p.rDen = b) (loc : IRLoc)
    (hloc : loc.AtCursor ctx.target ic) (hg : checkSliceGuard ctx site loc p.pre.length = true) :
    ∃ c1 : IRCursor, ScopedSegs ctx site ic c1 ∧ c1.stmts = [] ∧ c1.func = ic.func ∧ c1.bid = ic.bid ∧
      c1.env = ic.env ∧ Writes p.written ic.st c1.st ∧ c1.st.vregs p.eN = a &&& p.mask ∧
      c1.st.vregs p.eD = b &&& p.mask := by
  by_cases hn : p.narrow = true
  · have hpre : p.pre = [.constImm p.rM p.mask, .binOp .and64 p.eN p.rNum p.rM,
        .binOp .and64 p.eD p.rDen p.rM] := by simp [Plan.pre, hn]
    simp only [Plan.regsOk, hn, ite_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hreg
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hreg
    rw [hpre] at hs
    let s1 := ic.st.setVReg p.rM p.mask
    let s2 := s1.setVReg p.eN (a &&& p.mask)
    let s3 := s2.setVReg p.eD (b &&& p.mask)
    refine ⟨{ ic with stmts := [], st := s3 }, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · have he1 : evalIRStmt (.constImm p.rM p.mask) ic.st = some s1 := rfl
      have he2 : evalIRStmt (.binOp .and64 p.eN p.rNum p.rM) s1 = some s2 := by
        simp [eval_and64, s1, s2, Ne.symm h1, ha]
      have he3 : evalIRStmt (.binOp .and64 p.eD p.rDen p.rM) s2 = some s3 := by
        simp [eval_and64, s1, s2, s3, Ne.symm h2, Ne.symm h6, h3, hb]
      have he : evalIRStmts p.pre ic.st = some s3 := by
        simp [hpre, evalIRStmts, he1, he2, he3]
      exact ⟨LowerScalar.segs_of_eval ctx.target p.pre ic [] s3 (by simpa [hpre] using hs)
        (by
          rw [hpre]
          intro stmt hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl
          all_goals rfl) he,
        guarded_eval p.pre ic [] s3 loc (by simpa [hpre] using hs)
          (by
          rw [hpre]
          intro stmt hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl
          all_goals rfl) he hloc hg⟩
    · exact (((Writes.refl _ _).trans (Writes.set (by simp [Plan.written, hn]) _)).trans
        (Writes.set (by simp [Plan.written, hn]) _)).trans (Writes.set (by simp [Plan.written, hn]) _)
    · simp [s3, s2, s1, h5]
    · simp [s3]
  · have hpre : p.pre = [] := by simp [Plan.pre, hn]
    have hm : p.mask = 0xFFFFFFFFFFFFFFFF := by simpa [Plan.narrow] using hn
    have hn' : p.narrow = false := by simpa using hn
    simp only [Plan.regsOk, hn', Bool.false_eq_true, ite_false, Bool.and_eq_true,
      beq_iff_eq] at hreg
    refine ⟨ic, .refl _, hs.trans hpre, rfl, rfl, rfl, Writes.refl _ _, ?_, ?_⟩
    · rw [hreg.1, hm, and_max, ha]
    · rw [hreg.2, hm, and_max, hb]

theorem diamond_guarded (p : Plan) (ctx : LowerCtx) (n : LowerNode) (ic : IRCursor) (b0 zb nb jb : Block)
    (hb0 : findBlock? ic.func.blocks.toList ic.bid = some b0) (hs : ic.stmts = p.pre)
    (hterm : b0.term = p.guard)
    (hz : findBlock? ic.func.blocks.toList p.bZ = some zb) (hzp : zb.params = #[])
    (hzs : zb.stmts.toList = p.zStmts) (hzt : zb.term = .jmp p.bJ #[p.zOut])
    (hn : findBlock? ic.func.blocks.toList p.bN = some nb) (hnp : nb.params = #[])
    (hns : nb.stmts.toList = [.binOp p.nzOp p.rRes p.eN p.eD])
    (hnt : nb.term = .jmp p.bJ #[p.rRes])
    (hj : findBlock? ic.func.blocks.toList p.bJ = some jb) (hjp : jb.params = #[p.rOut])
    (hreg : p.regsOk = true) {a b : UInt64} (ha : ic.st.vregs p.rNum = a)
    (hb : ic.st.vregs p.rDen = b) (hloc : n.irLoc.AtCursor ctx.target ic)
    (hg : checkDiamondGuards ctx n p = true) :
    ∃ ic' : IRCursor, ScopedSegs ctx n.kont.site ic ic' ∧ ic'.func = ic.func ∧ ic'.bid = p.bJ ∧
      ic'.stmts = jb.stmts.toList ∧ ic'.env = ic.env ∧ Writes p.written ic.st ic'.st ∧
      ic'.st.vregs p.rOut = opFn p.mask p.isDiv a b := by
  simp only [checkDiamondGuards, Bool.and_eq_true] at hg
  obtain ⟨⟨⟨hpreGuard, htermGuard⟩, hzGuard⟩, hnGuard⟩ := hg
  obtain ⟨c1, hseg, hc1s, hc1f, hc1b, hc1e, hw1, hN, hD⟩ :=
    pre_guarded p ctx n.kont.site ic hs hreg ha hb n.irLoc hloc hpreGuard
  have hb1 : findBlock? c1.func.blocks.toList c1.bid = some b0 := by simpa [hc1f, hc1b] using hb0
  have hc1loc := advance_loc hloc hc1f hc1b
    (show c1.stmts = ic.stmts.drop p.pre.length by simp [hc1s, hs])
  have hgZ0 := slice_guard hzGuard (i := 0) (by omega)
  have hn0 := slice_guard hnGuard (i := 0) (by decide)
  have hn1 := slice_guard hnGuard (i := 1) (by decide)
  have hOut : p.rOut ∈ p.written := by simp [Plan.written]
  by_cases hd : c1.st.vregs p.eD = 0
  · have hev : evalIRTerm b0.term c1.st = .jump p.bZ #[] := by
      simp [hterm, guard_eval, hd]
    have hst := jump_empty ctx.target c1 b0 zb p.bZ hc1s hb1 hev (by simpa [hc1f] using hz) hzp
    let c2 : IRCursor := { c1 with bid := p.bZ, stmts := zb.stmts.toList }
    have hbz : findBlock? c2.func.blocks.toList c2.bid = some zb := by
      show findBlock? c1.func.blocks.toList p.bZ = some zb
      rw [hc1f]
      exact hz
    have hc2loc : (IRLoc.mk n.irLoc.helperLabel? p.bZ 0).AtCursor ctx.target c2 :=
      ⟨by simpa only [IRLoc.func?, c2, hc1f] using hloc.1, rfl, zb, hbz, rfl⟩
    have hbj : findBlock? c2.func.blocks.toList p.bJ = some jb := by
      show findBlock? c1.func.blocks.toList p.bJ = some jb
      rw [hc1f]
      exact hj
    have hdz : b &&& p.mask = 0 := hD.symm.trans hd
    cases hdiv : p.isDiv
    · have hz0 : c2.stmts = [] := by
        show zb.stmts.toList = []
        rw [hzs]
        simp [Plan.zStmts, hdiv]
      obtain ⟨c3, hjs, hf3, hb3, hs3, he3, hw3, hv3⟩ :=
        jump_out ctx.target c2 zb jb p.bJ p.eN p.rOut hz0 hbz (by simp [hzt, Plan.zOut, hdiv]) hbj hjp
      refine ⟨c3, hseg.trans ((ScopedSegs.single_checked htermGuard hc1loc hst).trans
        (.single_checked (by simpa using hgZ0) hc2loc hjs)), ?_, hb3, hs3, ?_, ?_, ?_⟩
      · exact hf3.trans hc1f
      · rw [he3]
        exact hc1e
      · exact hw1.trans (hw3.mono (by simp [Plan.written]))
      · rw [hv3]
        show c1.st.vregs p.eN = _
        simp [hN, opFn, hdz]
    · have hz1 : c2.stmts = [.constImm p.rZ 0] := by
        show zb.stmts.toList = _
        rw [hzs]
        simp [Plan.zStmts, hdiv]
      let c3 : IRCursor := { c2 with stmts := [], st := c1.st.setVReg p.rZ 0 }
      have hb3 : findBlock? c3.func.blocks.toList c3.bid = some zb := hbz
      have hbj3 : findBlock? c3.func.blocks.toList p.bJ = some jb := hbj
      obtain ⟨c4, hjs, hf4, hb4, hs4, he4, hw4, hv4⟩ :=
        jump_out ctx.target c3 zb jb p.bJ p.rZ p.rOut rfl hb3 (by simp [hzt, Plan.zOut, hdiv]) hbj3 hjp
      have hz1guard := slice_guard hzGuard (i := 1) (by simp [Plan.zStmts, hdiv])
      have hc3loc := advance_loc hc2loc (d := c3) (count := 1) rfl rfl (by simp [c3, hz1])
      refine ⟨c4, hseg.trans ((ScopedSegs.single_checked htermGuard hc1loc hst).trans
        ((ScopedSegs.single_checked (by simpa using hgZ0) hc2loc
          (.plain (s := .constImm p.rZ 0) hz1 rfl rfl)).trans
            (.single_checked (by simpa using hz1guard) hc3loc hjs))), ?_, hb4, hs4, ?_, ?_, ?_⟩
      · exact hf4.trans hc1f
      · rw [he4]
        exact hc1e
      · exact hw1.trans ((Writes.set (by simp [Plan.written]) 0).trans
          (hw4.mono (by simp [Plan.written])))
      · rw [hv4]
        simp [c3, opFn, hdz]
  · have hev : evalIRTerm b0.term c1.st = .jump p.bN #[] := by
      simp [hterm, guard_eval, hd]
    have hst := jump_empty ctx.target c1 b0 nb p.bN hc1s hb1 hev (by simpa [hc1f] using hn) hnp
    let c2 : IRCursor := { c1 with bid := p.bN, stmts := nb.stmts.toList }
    have hbn : findBlock? c2.func.blocks.toList c2.bid = some nb := by
      show findBlock? c1.func.blocks.toList p.bN = some nb
      rw [hc1f]
      exact hn
    have hc2loc : (IRLoc.mk n.irLoc.helperLabel? p.bN 0).AtCursor ctx.target c2 :=
      ⟨by simpa only [IRLoc.func?, c2, hc1f] using hloc.1, rfl, nb, hbn, rfl⟩
    have hbj : findBlock? c2.func.blocks.toList p.bJ = some jb := by
      show findBlock? c1.func.blocks.toList p.bJ = some jb
      rw [hc1f]
      exact hj
    have hres : ∃ r : UInt64, r = opFn p.mask p.isDiv a b ∧
        evalIRStmt (.binOp p.nzOp p.rRes p.eN p.eD) c1.st = some (c1.st.setVReg p.rRes r) := by
      cases hdiv : p.isDiv
      · refine ⟨_, rfl, ?_⟩
        simp only [Plan.nzOp, hdiv, Bool.false_eq_true, ite_false]
        rw [eval_mod64 _ _ _ _ hd, hN, hD]
        simp [opFn]
      · refine ⟨_, rfl, ?_⟩
        simp only [Plan.nzOp, hdiv, ite_true]
        rw [eval_div64 _ _ _ _ hd, hN, hD]
        simp [opFn]
    obtain ⟨r, hr, hev3⟩ := hres
    let c3 : IRCursor := { c2 with stmts := [], st := c1.st.setVReg p.rRes r }
    have hb3 : findBlock? c3.func.blocks.toList c3.bid = some nb := hbn
    have hbj3 : findBlock? c3.func.blocks.toList p.bJ = some jb := hbj
    obtain ⟨c4, hjs, hf4, hb4, hs4, he4, hw4, hv4⟩ :=
      jump_out ctx.target c3 nb jb p.bJ p.rRes p.rOut rfl hb3 hnt hbj3 hjp
    have hc3loc := advance_loc hc2loc (d := c3) (count := 1) rfl rfl (by simp [c3, c2, hns])
    refine ⟨c4, hseg.trans ((ScopedSegs.single_checked htermGuard hc1loc hst).trans
      ((ScopedSegs.single_checked (by simpa using hn0) hc2loc
        (.plain (s := .binOp p.nzOp p.rRes p.eN p.eD) (rest := []) hns rfl hev3)).trans
          (.single_checked (by simpa using hn1) hc3loc hjs))), ?_, hb4, hs4, ?_, ?_, ?_⟩
    · exact hf4.trans hc1f
    · rw [he4]
      exact hc1e
    · exact hw1.trans ((Writes.set (by simp [Plan.written]) r).trans
        (hw4.mono (by simp [Plan.written])))
    · rw [hv4]
      simp [c3, hr]

def checkArithmeticDiamond (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .arithDiamond && match n.srcCode, n.succs with
  | .letBind dst (.app fn [a0, a1]) body, [j] =>
    (findDecl ctx.source fn).isNone &&
    match ctx.cert.nodes[j]?, arithTable.find? (fun t => t.1 == fn) with
    | some s, some t =>
      match extract ctx n s t.2 with
      | none => false
      | some p =>
        checkDiamondGuards ctx n p && ((match modeOf ctx n.irLoc.helperLabel? with
        | none => true
        | some sg => decide (sg.out ∉ p.written)) &&
        decide (ValueRel n.varMap a0 (.reg p.rNum)) && decide (ValueRel n.varMap a1 (.reg p.rDen)) &&
        decide (∃ q ∈ s.varMap, q.1 = dst) && decide (s.srcCode = body) &&
        decide (Flow n s) &&
        decide (∀ q ∈ s.jpMap, q ∈ n.jpMap) &&
        p.written.all (fun r => decide (jpProtected ctx r s.jpMap)) &&
        s.varMap.all (fun q =>
          if q.1 = dst then decide (q.2 = .reg p.rOut)
          else decide (q ∈ n.varMap) && p.written.all (fun r => avoidsB r q.2)))
    | _, _ => false
  | _, _ => false

theorem scalar_of_reg {st : IRState} {r : VReg} {v : MonoVal} (h : (VarRep.reg r).Matches st v) :
    v = .scalar (st.vregs r) := by
  cases v
  all_goals simp_all [VarRep.Matches]

theorem checkArithmeticDiamond_sound : RuleSound checkArithmeticDiamond := by
  intro ctx n h
  simp only [checkArithmeticDiamond, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  next dst fn a0 a1 body j hcode hsucc =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hdecl, h⟩ := h
    split at h
    next s t hs ht =>
      split at h
      · contradiction
      next p hp =>
        obtain ⟨hguard, h⟩ := Bool.and_eq_true_iff.mp h
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨houtSafe, hv0⟩, hv1⟩, hdst⟩, hbody⟩, hdepth⟩, hjps⟩, hprot⟩, hvars⟩ := h
        obtain ⟨⟨⟨f, hf, ⟨b0, hb0, hpre, hterm⟩, ⟨zb, hz, hzp, hzs, hzt⟩, ⟨nb, hn, hnp, hns, hnt⟩,
          ⟨jb, hj, hjp⟩⟩, hloc, hregs⟩, hdiv, hmask⟩ := extract_sound hp
        have hfn : findDecl ctx.source fn = none := Option.isNone_iff_eq_none.mp hdecl
        have hmem := List.mem_of_find?_eq_some ht
        have hbt := List.find?_some ht
        have hbeq : t.1 = fn := eq_of_beq hbt
        have hprim : ∃ nm, (nm, (p.mask, p.isDiv)) ∈ arithTable ∧ nm = fn := by
          refine ⟨t.1, ?_, hbeq⟩
          rw [hmask, hdiv]
          exact hmem
        intro ks x ms ic cs hrel _
        obtain ⟨code, env, k, mc, hms, hc, hk, hd, hF, hB, ⟨blk, hblk, hstmts⟩,
          hm, hh, hsp, hro, hvm, hj'⟩ := hrel
        subst hms
        rw [hc, hcode]
        refine ⟨?_, ?_⟩
        · intro y hstep
          cases hstep
        · intro code' env' k' mc' hstep
          cases hstep with
          | letVal heval =>
            rename_i val
            obtain ⟨v0, he0, hm0⟩ := value_sound hvm hv0
            obtain ⟨v1, he1, hm1⟩ := value_sound hvm hv1
            have e0 := scalar_of_reg hm0
            have e1 := scalar_of_reg hm1
            subst e0
            subst e1
            have hev : evalRhs ctx.source ctx.rodata env mc (.app fn [a0, a1]) =
                .val (.scalar (opFn p.mask p.isDiv (ic.st.vregs p.rNum) (ic.st.vregs p.rDen))) mc := by
              have := evalPrim_arith (ro := ctx.rodata) (e := (p.mask, p.isDiv)) hprim
                (ic.st.vregs p.rNum) (ic.st.vregs p.rDen) mc
              simp [evalRhs, evalAtoms, he0, he1, hfn, this]
            rw [hev] at heval
            simp only [RhsOut.val.injEq] at heval
            obtain ⟨rfl, rfl⟩ := heval
            have hf1 : ic.func = f := by
              have := hF.symm.trans hf
              exact Option.some.inj this
            have hb0' : b0 = blk := by
              have h1 : findBlock? f.blocks.toList n.irLoc.blockId = some blk := by
                rw [← hf1, ← hB]
                exact hblk
              exact Option.some.inj (hb0.symm.trans h1)
            subst hb0'
            have hst : ic.stmts = p.pre := hstmts.trans hpre
            rw [← hf1] at hz hn hj
            obtain ⟨ic', ⟨hsegs, hguarded⟩, hf', hb', hs', he', hw, hout⟩ := diamond_guarded p ctx n ic b0 zb nb jb
              hblk hst hterm hz hzp hzs hzt hn hnp hns hnt hj hjp hregs
              (a := ic.st.vregs p.rNum) (b := ic.st.vregs p.rDen) rfl rfl ⟨hF, hB, b0, hblk, hstmts⟩ hguard
            obtain ⟨hwm, hwsp, hwro⟩ := hw.mem
            have hfs : s.irLoc.func? ctx.target = some ic'.func := by
              have : IRLoc.func? ctx.target s.irLoc = IRLoc.func? ctx.target n.irLoc := by
                rw [hloc]
                rfl
              rw [this, hf', hF]
            refine ⟨j, by simp [hsucc], s, ks, ic', cs, hs, StackSegs.of_segs hsegs cs, ?_⟩
            refine ⟨body, env.bind dst _, k, mc, rfl, hbody.symm, (by
              change ABIFramesScoped ctx x (modeOf ctx s.irLoc.helperLabel?) _ s.irLoc.helperLabel? s.kont k ks cs
              rw [hloc, hdepth.1]
              apply ABIFramesScoped.transport hk hguarded
              intro sg hsg
              rw [hsg] at houtSafe
              obtain ⟨bs, hbs, hws⟩ := hw
              rw [hbs]
              apply Eq.symm
              apply bindParallelVals_vregs_not_mem
              intro q v hq heq
              exact of_decide_eq_true houtSafe (heq ▸ hws (q, v) hq)), hdepth.depth hd, hfs, ?_,
              ⟨jb, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hloc, hb']
            · rw [hf', hb']
              exact hj
            · rw [hs', hloc]
              rfl
            · rw [hwm]
              exact hm
            · rw [he']
              exact hh
            · rw [hwsp]
              exact hsp
            · rw [hwro]
              exact hro
            · intro q hq
              have hpv := hvars q hq
              by_cases hq1 : q.1 = dst
              · simp only [hq1, ↓reduceIte, decide_eq_true_eq] at hpv
                refine ⟨.scalar (opFn p.mask p.isDiv (ic.st.vregs p.rNum) (ic.st.vregs p.rDen)),
                  by simp [MonoEnv.bind, hq1], ?_⟩
                rw [hpv]
                exact hout
              · simp only [hq1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
                  List.all_eq_true] at hpv
                obtain ⟨v, hev, hmatch⟩ := hvm q hpv.1
                refine ⟨v, by simpa [MonoEnv.bind, hq1] using hev, ?_⟩
                exact hw.matches (fun r hr => avoidsB_sound _ _ (hpv.2 r hr)) hmatch
            · exact hw.jp hprot (jp_subset hjps hj')
          | letCall heval =>
            obtain ⟨v0, he0, hm0⟩ := value_sound hvm hv0
            obtain ⟨v1, he1, hm1⟩ := value_sound hvm hv1
            have e0 := scalar_of_reg hm0
            have e1 := scalar_of_reg hm1
            subst e0
            subst e1
            have := evalPrim_arith (ro := ctx.rodata) (e := (p.mask, p.isDiv)) hprim
              (ic.st.vregs p.rNum) (ic.st.vregs p.rDen) mc
            simp [evalRhs, evalAtoms, he0, he1, hfn, this] at heval
    · contradiction
  · contradiction


end Arithmetic

namespace Rodata
open LeanSVM.Compiler.LowerRodata
def checkRodataGet (ctx : LowerCtx) (n : LowerNode) : Bool :=
  (n.rule == .rodata) && match n.srcCode, n.succs with
  | .letBind dst (.app fn [tblA, idxA]) body, [j] =>
    match ctx.cert.nodes[j]? with
    | some s =>
      match rodataSizeOf fn with
      | some sz =>
        match tblIdOf n.varMap tblA with
        | some tbl =>
          match idxA with
          | .var idxVar =>
            match regIdOf n.varMap idxVar with
            | some rIdx =>
              match ctx.rodata.find? (fun t => t.1 == tbl) with
              | some (eid, bytes) =>
                match n.irLoc.func? ctx.target with
                | some f =>
                  match findBlock? f.blocks.toList n.irLoc.blockId with
                  | some b0 =>
                    match guardIdsOf b0 with
                    | some (_rG, _imm, bOob, bIn) =>
                      match findBlock? f.blocks.toList bIn with
                      | some bInBlk =>
                        match loadOf bInBlk with
                        | some (szI, v, rIdxI, off, lenI) =>
                          match findBlock? f.blocks.toList bOob with
                          | some bOobBlk =>
                            match constOf bOobBlk with
                            | some (z, zVal) =>
                              match findBlock? f.blocks.toList
                                  (match bInBlk.term with | .jmp t _ => t | _ => 0) with
                              | some bJoinBlk =>
                                match paramOf bJoinBlk with
                                | some rOut =>
                                  (pendingNotAt ctx n.kont.site n.irLoc &&
                                    pendingNotAt ctx n.kont.site ⟨n.irLoc.helperLabel?, bIn, 0⟩ &&
                                    pendingNotAt ctx n.kont.site ⟨n.irLoc.helperLabel?, bIn, 1⟩ &&
                                    pendingNotAt ctx n.kont.site ⟨n.irLoc.helperLabel?, bOob, 0⟩ &&
                                    pendingNotAt ctx n.kont.site ⟨n.irLoc.helperLabel?, bOob, 1⟩) &&
                                  ((match modeOf ctx n.irLoc.helperLabel? with
                                  | none => true
                                  | some sg => decide (sg.out ∉ [v, z, rOut])) &&
                                  decide (b0.term = .brCmpImm .uge rIdx
                                      (Int32.ofNat (bytes.size / rodataStride sz)) bOob #[] bIn #[]) &&
                                  decide (n.irLoc.stmtIdx = b0.stmts.size) &&
                                  decide (bInBlk.params.toList = []) &&
                                  decide (szI = sz) && decide (rIdxI = rIdx) &&
                                  decide (lenI = bytes.size / rodataStride sz) &&
                                  decide (bInBlk.term = .jmp bJoinBlk.id #[v]) &&
                                  decide (bOobBlk.params.toList = []) &&
                                  decide (zVal = 0) &&
                                  decide (bOobBlk.term = .jmp bJoinBlk.id #[z]) &&
                                  decide (eid = tbl) &&
                                  decide (bytes.size % rodataStride sz = 0) &&
                                  decide (0 < bytes.size / rodataStride sz) &&
                                  decide (bytes.size / rodataStride sz ≤ rodataMaxElems) &&
                                  decide (off.toNat % rodataStride sz = 0) &&
                                  decide (off.toNat + bytes.size ≤ ctx.target.rodata.size) &&
                                  decide (ctx.target.rodata.size ≤ rodataMaxPoolBytes) &&
                                  bytesEq ctx.target.rodata off.toNat bytes &&
                                  tableCertOf ctx.target off bytes.size (rodataStride sz) &&
                                  !(findDecl ctx.source fn).isSome &&
                                  decide (s.srcCode = body) &&
                                  decide (Flow n s) &&
                                  decide (∀ q ∈ s.jpMap, q ∈ n.jpMap) &&
                                  decide (s.irLoc.helperLabel? = n.irLoc.helperLabel?) &&
                                  decide (s.irLoc.blockId = bJoinBlk.id) &&
                                  decide (s.irLoc.stmtIdx = 0) &&
                                  decide (∃ p ∈ s.varMap, p.1 = dst) &&
                                  decide (jpProtected ctx v s.jpMap) &&
                                  decide (jpProtected ctx z s.jpMap) &&
                                  decide (jpProtected ctx rOut s.jpMap) &&
                                  s.varMap.all (fun p =>
                                    if p.1 = dst then decide (p.2 = .reg rOut)
                                    else decide (p ∈ n.varMap) && avoids v p.2 &&
                                      avoids z p.2 && avoids rOut p.2))
                                | none => false
                              | none => false
                            | none => false
                          | none => false
                        | none => false
                      | none => false
                    | none => false
                  | none => false
                | none => false
              | none => false
            | none => false
          | _ => false
        | none => false
      | none => false
    | none => false
  | _, _ => false

theorem branch_guarded {ctx : LowerCtx} {site : Option (Nat × MonoVar)}
    {label : Option String} {c : IRCursor} {bB bJ : Block} {stmt : Stmt} {st1 : IRState}
    {src rOut : VReg} {tgt : BlockId}
    (hcstmts : c.stmts = [stmt]) (hplain : isPlainStmt stmt = true)
    (heval : evalIRStmt stmt c.st = some st1)
    (hB : findBlock? c.func.blocks.toList c.bid = some bB)
    (hterm : bB.term = .jmp tgt #[src])
    (hJ : findBlock? c.func.blocks.toList tgt = some bJ) (hparams : bJ.params = #[rOut])
    (hf : (IRLoc.mk label c.bid 0).func? ctx.target = some c.func)
    (hbs : bB.stmts.toList = [stmt])
    (hzero : pendingNotAt ctx site ⟨label, c.bid, 0⟩ = true)
    (hone : pendingNotAt ctx site ⟨label, c.bid, 1⟩ = true) :
    GuardedFuture ctx site c
      { c with bid := tgt, stmts := bJ.stmts.toList, st := bindBlockParams bJ.params #[src] st1 } := by
  have hfirst : IRStep ctx.target c { c with stmts := [], st := st1 } :=
    .plain hcstmts hplain heval
  have hsecond : IRStep ctx.target { c with stmts := [], st := st1 }
      { c with bid := tgt, stmts := bJ.stmts.toList, st := bindBlockParams bJ.params #[src] st1 } := by
    apply IRStep.jump (c := { c with stmts := [], st := st1 }) (args := #[src])
      rfl hB (by simp [hterm, evalIRTerm]) hJ
    simp [hparams]
  apply (GuardedFuture.single_checked hzero ⟨hf, rfl, bB, hB, by simp [hbs, hcstmts]⟩ hfirst).trans
  exact GuardedFuture.single_checked hone ⟨hf, rfl, bB, hB, by simp [hbs]⟩ hsecond

/-- Every accepted `rodata` node simulates one source step for every input: the IR diamond
    reads only the immutable pool image, so no hypothesis on the input is needed. -/
theorem checkRodataGet_sound : RuleSound checkRodataGet := by
  intro ctx n h
  simp only [checkRodataGet, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  next dst fn tblA idxA body j hcode hsucc =>
    cases hn : ctx.cert.nodes[j]? with
    | none => simp [hn] at h
    | some s =>
      simp only [hn] at h
      cases hszE : rodataSizeOf fn with
      | none => simp [hszE] at h
      | some sz =>
        simp only [hszE] at h
        cases htblE : tblIdOf n.varMap tblA with
        | none => simp [htblE] at h
        | some tbl =>
          simp only [htblE] at h
          cases idxA with
          | var idxVar =>
            cases hregE : regIdOf n.varMap idxVar with
            | none => simp [hregE] at h
            | some rIdx =>
              simp only [hregE] at h
              cases hfindE : ctx.rodata.find? (fun t => t.1 == tbl) with
              | none => simp [hfindE] at h
              | some t =>
                obtain ⟨eid, bytes⟩ := t
                simp only [hfindE] at h
                cases hfuncE : n.irLoc.func? ctx.target with
                | none => simp [hfuncE] at h
                | some f =>
                  simp only [hfuncE] at h
                  cases hb0E : findBlock? f.blocks.toList n.irLoc.blockId with
                  | none => simp [hb0E] at h
                  | some b0 =>
                    simp only [hb0E] at h
                    cases hguardE : guardIdsOf b0 with
                    | none => simp [hguardE] at h
                    | some tg =>
                      obtain ⟨_g, _imm, bOob, bIn⟩ := tg
                      simp only [hguardE] at h
                      cases hbInE : findBlock? f.blocks.toList bIn with
                      | none => simp [hbInE] at h
                      | some bInBlk =>
                        simp only [hbInE] at h
                        cases hloadE : loadOf bInBlk with
                        | none => simp [hloadE] at h
                        | some tl =>
                          obtain ⟨szI, v, rIdxI, off, lenI⟩ := tl
                          simp only [hloadE] at h
                          cases hbOobE : findBlock? f.blocks.toList bOob with
                          | none => simp [hbOobE] at h
                          | some bOobBlk =>
                            simp only [hbOobE] at h
                            cases hconstE : constOf bOobBlk with
                            | none => simp [hconstE] at h
                            | some tc =>
                              obtain ⟨z, zVal⟩ := tc
                              simp only [hconstE] at h
                              cases hjoinE : findBlock? f.blocks.toList
                                  (match bInBlk.term with | .jmp t _ => t | _ => 0) with
                              | none => simp [hjoinE] at h
                              | some bJoinBlk =>
                                simp only [hjoinE] at h
                                cases hparamE : paramOf bJoinBlk with
                                | none => simp [hparamE] at h
                                | some rOut =>
                                  simp only [hparamE] at h
                                  obtain ⟨hguards, h⟩ := Bool.and_eq_true_iff.mp h
                                  simp only [Bool.and_eq_true] at hguards
                                  obtain ⟨⟨⟨⟨hg0, hgIn0⟩, hgIn1⟩, hgOob0⟩, hgOob1⟩ := hguards
                                  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                                    and_assoc] at h
                                  obtain ⟨houtSafe, h⟩ := h
                                  obtain ⟨hterm0, hstmtEnd, hinP, hszI, hrIdxI, hlenI, hinTerm, hoobP,
                                    hzVal, hoobTerm, heid, hmod, -, hlenMax, -, -, -, hbytes, -, hnoDecl,
                                    hbody, hkont, hdepth, hjpsub, hhelper, hjoinId, hstmtIdx, -,
                                    hjpv, hjpz, hjpr, hvars⟩ := h
                                  have hdrop : b0.stmts.toList.drop n.irLoc.stmtIdx = [] := by
                                    simp [hstmtEnd]
                                  subst szI
                                  subst rIdxI
                                  subst lenI
                                  subst zVal
                                  subst tbl
                                  have hjoinParams : bJoinBlk.params = #[rOut] := paramOf_params hparamE
                                  have hloadStmts : bInBlk.stmts.toList =
                                      [.rodataLoad sz v rIdx off (bytes.size / rodataStride sz)] := loadOf_stmts hloadE
                                  have hconstStmts : bOobBlk.stmts.toList =
                                      [.constImm z 0] := constOf_stmts hconstE
                                  have hJf : findBlock? f.blocks.toList bJoinBlk.id =
                                      some bJoinBlk := by
                                    rw [hinTerm] at hjoinE
                                    exact hjoinE
                                  have hinParams : bInBlk.params = #[] := by
                                    rw [← Array.toList_inj]
                                    exact hinP
                                  have hoobParams : bOobBlk.params = #[] := by
                                    rw [← Array.toList_inj]
                                    exact hoobP
                                  have hnone : findDecl ctx.source fn = none := by
                                    cases hd2 : findDecl ctx.source fn with
                                    | none => rfl
                                    | some d => simp [hd2] at hnoDecl
                                  intro ks x ms ic cs hrel _
                                  obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb,
                                    ⟨blk, hblk, hstmts⟩, hm, hh, hsp, hro, hv, hj⟩ := hrel
                                  subst ms
                                  have hfuncEq : ic.func = f := Option.some.inj (hf.symm.trans hfuncE)
                                  have hblkEq : blk = b0 := by
                                    have hh2 : findBlock? f.blocks.toList n.irLoc.blockId =
                                        some blk := by
                                      rw [← hfuncEq, ← hb]
                                      exact hblk
                                    exact Option.some.inj (hh2.symm.trans hb0E)
                                  subst blk
                                  have hblkIc : findBlock? ic.func.blocks.toList ic.bid =
                                      some b0 := by
                                    rw [hfuncEq, hb]
                                    exact hb0E
                                  have hInIc : findBlock? ic.func.blocks.toList bIn =
                                      some bInBlk := by
                                    rw [hfuncEq]
                                    exact hbInE
                                  have hOobIc : findBlock? ic.func.blocks.toList bOob =
                                      some bOobBlk := by
                                    rw [hfuncEq]
                                    exact hbOobE
                                  have hJIc : findBlock? ic.func.blocks.toList bJoinBlk.id =
                                      some bJoinBlk := by
                                    rw [hfuncEq]
                                    exact hJf
                                  obtain ⟨tv, htvE, htvM⟩ :=
                                    value_sound hv (tblIdOf_valueRel htblE)
                                  obtain ⟨iv, hivE, hivM⟩ :=
                                    value_sound hv (regIdOf_valueRel hregE)
                                  have htvEq : tv = .scalar eid := by
                                    cases tv with
                                    | scalar t =>
                                      simp only [VarRep.Matches] at htvM
                                      rw [← htvM]
                                    | nat t => simp [VarRep.Matches] at htvM
                                    | ctor t vs => simp [VarRep.Matches] at htvM
                                    | erased => simp [VarRep.Matches] at htvM
                                  subst htvEq
                                  have hivEq : iv = .scalar (ic.st.vregs rIdx) := by
                                    cases iv with
                                    | scalar t =>
                                      simp only [VarRep.Matches] at hivM
                                      rw [hivM]
                                    | nat t => simp [VarRep.Matches] at hivM
                                    | ctor t vs => simp [VarRep.Matches] at hivM
                                    | erased => simp [VarRep.Matches] at hivM
                                  subst hivEq
                                  have hevalapp :
                                      evalRhs ctx.source ctx.rodata env mc
                                          (.app fn [tblA, .var idxVar]) =
                                        .val (.scalar (rodataLoadVal bytes sz 0 (bytes.size / rodataStride sz)
                                          (ic.st.vregs rIdx))) mc := by
                                    simp only [evalRhs, evalAtoms, htvE, hivE, hnone]
                                    exact eval_rodataPrim hszE hfindE
                                  rw [hc, hcode]
                                  refine ⟨?_, ?_⟩
                                  · intro y hstep
                                    cases hstep
                                  · intro code' env' k' mc' hstep
                                    cases hstep with
                                    | letVal heval =>
                                      rw [hevalapp] at heval
                                      simp only [RhsOut.val.injEq] at heval
                                      obtain ⟨hval, hmcEq⟩ := heval
                                      subst hval
                                      subst hmcEq
                                      by_cases hlt : (ic.st.vregs rIdx).toNat < (bytes.size / rodataStride sz)
                                      · have hvalEq :
                                            rodataLoadVal ctx.target.rodata sz off (bytes.size / rodataStride sz)
                                                (ic.st.vregs rIdx) =
                                              rodataLoadVal bytes sz 0 (bytes.size / rodataStride sz)
                                                (ic.st.vregs rIdx) :=
                                          rodataLoadVal_congr hmod hbytes hlt rfl
                                        have htermEval : evalIRTerm b0.term ic.st =
                                            .jump bIn #[] := by
                                          have hnot : ¬ (bytes.size / rodataStride sz) ≤ (ic.st.vregs rIdx).toNat :=
                                            Nat.not_le_of_gt hlt
                                          simp [hterm0, evalIRTerm,
                                            bounds_branch (bytes.size / rodataStride sz) hlenMax (ic.st.vregs rIdx),
                                            hnot]
                                        have hstep0 : IRStep ctx.target ic
                                            ⟨ic.func, bIn, bInBlk.stmts.toList,
                                              bindBlockParams bInBlk.params #[] ic.st, ic.env⟩ := by
                                          refine IRStep.jump (hstmts.trans hdrop) hblkIc
                                            htermEval hInIc ?_
                                          simp [hinParams]
                                        have hevalStmt : evalIRStmt
                                            (.rodataLoad sz v rIdx off (bytes.size / rodataStride sz)) ic.st =
                                            some (ic.st.setVReg v
                                              (rodataLoadVal ctx.target.rodata sz off (bytes.size / rodataStride sz)
                                                (ic.st.vregs rIdx))) := by
                                          simp [evalIRStmt, hro]
                                        have hseg1 := branch_segs (p := ctx.target) (c :=
                                          ⟨ic.func, bIn, bInBlk.stmts.toList,
                                              bindBlockParams bInBlk.params #[] ic.st, ic.env⟩)
                                          (bB := bInBlk) (bJ := bJoinBlk)
                                          (s := .rodataLoad sz v rIdx off (bytes.size / rodataStride sz))
                                          (st1 := ic.st.setVReg v
                                            (rodataLoadVal ctx.target.rodata sz off (bytes.size / rodataStride sz)
                                              (ic.st.vregs rIdx)))
                                          (src := v) (rOut := rOut) (tgt := bJoinBlk.id)
                                          hloadStmts rfl (by simpa [hinParams] using hevalStmt) hInIc hinTerm hJIc
                                          hjoinParams
                                        have hguard1 := branch_guarded (ctx := ctx) (site := n.kont.site)
                                          (label := n.irLoc.helperLabel?) (c :=
                                          ⟨ic.func, bIn, bInBlk.stmts.toList,
                                              bindBlockParams bInBlk.params #[] ic.st, ic.env⟩)
                                          (bB := bInBlk) (bJ := bJoinBlk)
                                          (stmt := .rodataLoad sz v rIdx off (bytes.size / rodataStride sz))
                                          (st1 := ic.st.setVReg v
                                            (rodataLoadVal ctx.target.rodata sz off (bytes.size / rodataStride sz)
                                              (ic.st.vregs rIdx)))
                                          (src := v) (rOut := rOut) (tgt := bJoinBlk.id)
                                          hloadStmts rfl (by simpa [hinParams] using hevalStmt) hInIc hinTerm hJIc
                                          hjoinParams
                                          hf hloadStmts hgIn0 hgIn1
                                        have hseg := IRSegs.trans (IRSegs.single hstep0) hseg1
                                        refine ⟨j, by simp [hsucc], s, ks, _, cs, hn,
                                          StackSegs.of_segs hseg cs, ?_⟩
                                        refine ⟨body,
                                          env.bind dst (.scalar (rodataLoadVal bytes sz 0 (bytes.size / rodataStride sz)
                                            (ic.st.vregs rIdx))), k, mc, rfl, hbody.symm, (by
                                            change ABIFramesScoped ctx x (modeOf ctx s.irLoc.helperLabel?) _
                                              s.irLoc.helperLabel? s.kont k ks cs
                                            rw [hhelper, hkont]
                                            apply ABIFramesScoped.transport hk
                                              ((GuardedFuture.single_checked hg0
                                                ⟨hf, hb, b0, hblkIc, hstmts⟩ hstep0).trans hguard1)
                                            intro sg hsg
                                            rw [hsg] at houtSafe
                                            have hn := of_decide_eq_true houtSafe
                                            have hv' : sg.out ≠ v := fun he => hn (by simp [he])
                                            have hz' : sg.out ≠ z := fun he => hn (by simp [he])
                                            have hr' : sg.out ≠ rOut := fun he => hn (by simp [he])
                                            simp [hjoinParams, bindBlockParams_singleton, IRState.setVReg, hv', hr']),
                                          Flow.depth ⟨hkont, hdepth⟩ hd, ?_, ?_, ?_, ?_, hh, ?_, ?_, ?_, ?_⟩
                                        · simp only [IRLoc.func?, hhelper]
                                          exact hf
                                        · exact hjoinId.symm
                                        · refine ⟨bJoinBlk, hJIc, ?_⟩
                                          simp [hstmtIdx]
                                        · simpa [hjoinParams, hinParams] using hm
                                        · simpa [hjoinParams, hinParams] using hsp
                                        · simpa [hjoinParams, hinParams] using hro
                                        · intro p hp
                                          have hpv := hvars p hp
                                          by_cases he : p.1 = dst
                                          · simp only [he, ↓reduceIte] at hpv
                                            have hp2 : p.2 = .reg rOut :=
                                              of_decide_eq_true hpv
                                            refine ⟨.scalar (rodataLoadVal bytes sz 0 (bytes.size / rodataStride sz)
                                              (ic.st.vregs rIdx)),
                                              by simp [MonoEnv.bind, he], ?_⟩
                                            rw [hp2]
                                            simp [hvalEq, hjoinParams,
                                              VarRep.Matches]
                                          · simp only [he, ↓reduceIte, Bool.and_eq_true,
                                              decide_eq_true_eq, and_assoc] at hpv
                                            obtain ⟨valE, hev, hmatch⟩ := hv p hpv.1
                                            refine ⟨valE,
                                              by simpa [MonoEnv.bind, he] using hev, ?_⟩
                                            simp only [hjoinParams, bindBlockParams_singleton]
                                            exact matches_write hpv.2.2.2
                                              (matches_write hpv.2.1 hmatch)
                                        · have hj1 : JpEnvRel ctx s.jpMap env.jps ic.st :=
                                            jp_subset hjpsub hj
                                          have hj2 := jp_write hjpv hj1
                                            (rodataLoadVal ctx.target.rodata sz off (bytes.size / rodataStride sz)
                                              (ic.st.vregs rIdx))
                                          have hj3 := jp_write hjpr hj2
                                            ((ic.st.setVReg v
                                              (rodataLoadVal ctx.target.rodata sz off (bytes.size / rodataStride sz)
                                                (ic.st.vregs rIdx))).vregs v)
                                          simpa [hjoinParams, hinParams, MonoEnv.bind] using hj3
                                      · have hle : (bytes.size / rodataStride sz) ≤ (ic.st.vregs rIdx).toNat :=
                                          Nat.le_of_not_gt hlt
                                        have htermEval : evalIRTerm b0.term ic.st =
                                            .jump bOob #[] := by
                                          simp [hterm0, evalIRTerm,
                                            bounds_branch (bytes.size / rodataStride sz) hlenMax (ic.st.vregs rIdx),
                                            hle]
                                        have hstep0 : IRStep ctx.target ic
                                            ⟨ic.func, bOob, bOobBlk.stmts.toList,
                                              bindBlockParams bOobBlk.params #[] ic.st, ic.env⟩ := by
                                          refine IRStep.jump (hstmts.trans hdrop) hblkIc
                                            htermEval hOobIc ?_
                                          simp [hoobParams]
                                        have hevalStmt : evalIRStmt (.constImm z 0) ic.st =
                                            some (ic.st.setVReg z 0) := rfl
                                        have hseg1 := branch_segs (p := ctx.target) (c :=
                                          ⟨ic.func, bOob, bOobBlk.stmts.toList,
                                              bindBlockParams bOobBlk.params #[] ic.st, ic.env⟩)
                                          (bB := bOobBlk) (bJ := bJoinBlk)
                                          (s := .constImm z 0)
                                          (st1 := ic.st.setVReg z 0)
                                          (src := z) (rOut := rOut) (tgt := bJoinBlk.id)
                                          hconstStmts rfl (by simpa [hoobParams] using hevalStmt) hOobIc hoobTerm hJIc
                                          hjoinParams
                                        have hguard1 := branch_guarded (ctx := ctx) (site := n.kont.site)
                                          (label := n.irLoc.helperLabel?) (c :=
                                          ⟨ic.func, bOob, bOobBlk.stmts.toList,
                                              bindBlockParams bOobBlk.params #[] ic.st, ic.env⟩)
                                          (bB := bOobBlk) (bJ := bJoinBlk)
                                          (stmt := .constImm z 0)
                                          (st1 := ic.st.setVReg z 0)
                                          (src := z) (rOut := rOut) (tgt := bJoinBlk.id)
                                          hconstStmts rfl (by simpa [hoobParams] using hevalStmt) hOobIc hoobTerm hJIc
                                          hjoinParams
                                          hf hconstStmts hgOob0 hgOob1
                                        have hseg := IRSegs.trans (IRSegs.single hstep0) hseg1
                                        refine ⟨j, by simp [hsucc], s, ks, _, cs, hn,
                                          StackSegs.of_segs hseg cs, ?_⟩
                                        refine ⟨body,
                                          env.bind dst (.scalar (rodataLoadVal bytes sz 0 (bytes.size / rodataStride sz)
                                            (ic.st.vregs rIdx))), k, mc, rfl, hbody.symm, (by
                                            change ABIFramesScoped ctx x (modeOf ctx s.irLoc.helperLabel?) _
                                              s.irLoc.helperLabel? s.kont k ks cs
                                            rw [hhelper, hkont]
                                            apply ABIFramesScoped.transport hk
                                              ((GuardedFuture.single_checked hg0
                                                ⟨hf, hb, b0, hblkIc, hstmts⟩ hstep0).trans hguard1)
                                            intro sg hsg
                                            rw [hsg] at houtSafe
                                            have hn := of_decide_eq_true houtSafe
                                            have hv' : sg.out ≠ v := fun he => hn (by simp [he])
                                            have hz' : sg.out ≠ z := fun he => hn (by simp [he])
                                            have hr' : sg.out ≠ rOut := fun he => hn (by simp [he])
                                            simp [hjoinParams, bindBlockParams_singleton, IRState.setVReg, hz', hr']),
                                          Flow.depth ⟨hkont, hdepth⟩ hd, ?_, ?_, ?_, ?_, hh, ?_, ?_, ?_, ?_⟩
                                        · simp only [IRLoc.func?, hhelper]
                                          exact hf
                                        · exact hjoinId.symm
                                        · refine ⟨bJoinBlk, hJIc, ?_⟩
                                          simp [hstmtIdx]
                                        · simpa [hjoinParams, hoobParams] using hm
                                        · simpa [hjoinParams, hoobParams] using hsp
                                        · simpa [hjoinParams, hoobParams] using hro
                                        · intro p hp
                                          have hpv := hvars p hp
                                          by_cases he : p.1 = dst
                                          · simp only [he, ↓reduceIte] at hpv
                                            have hp2 : p.2 = .reg rOut :=
                                              of_decide_eq_true hpv
                                            refine ⟨.scalar (rodataLoadVal bytes sz 0 (bytes.size / rodataStride sz)
                                              (ic.st.vregs rIdx)),
                                              by simp [MonoEnv.bind, he], ?_⟩
                                            rw [hp2]
                                            have hoob2 : rodataLoadVal bytes sz 0 (bytes.size / rodataStride sz)
                                                (ic.st.vregs rIdx) = 0 :=
                                              rodataLoadVal_oob _ _ _ _ _ hle
                                            simp [hoob2, hjoinParams,
                                              VarRep.Matches]
                                          · simp only [he, ↓reduceIte, Bool.and_eq_true,
                                              decide_eq_true_eq, and_assoc] at hpv
                                            obtain ⟨valE, hev, hmatch⟩ := hv p hpv.1
                                            refine ⟨valE,
                                              by simpa [MonoEnv.bind, he] using hev, ?_⟩
                                            simp only [hjoinParams, bindBlockParams_singleton]
                                            exact matches_write hpv.2.2.2
                                              (matches_write hpv.2.2.1 hmatch)
                                        · have hj1 : JpEnvRel ctx s.jpMap env.jps ic.st :=
                                            jp_subset hjpsub hj
                                          have hj2 := jp_write hjpz hj1 0
                                          have hj3 := jp_write hjpr hj2
                                            ((ic.st.setVReg z 0).vregs z)
                                          simpa [hjoinParams, hoobParams, MonoEnv.bind] using hj3
                                    | letCall heval =>
                                      rw [hevalapp] at heval
                                      simp at heval
          | lit l => simp at h
          | erased => simp at h
  next => contradiction



end Rodata

namespace Effects
open LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerEffects

def checkSyscall (ctx : LowerCtx) (n : LowerNode) : Bool :=
  pendingNotAt ctx n.kont.site n.irLoc && (n.rule == .syscall && match n.srcCode, n.succs, syscall? ctx n with
  | .letBind dst (.externCall sym args) body, [j], some (d, irSym, rs) =>
    match ctx.cert.nodes[j]? with
    | none => false
    | some s =>
      (match modeOf ctx n.irLoc.helperLabel?, d with
      | some sg, some r => decide (sg.out ≠ r)
      | _, _ => true) &&
      decide (s.srcCode = body) && decide (s.irLoc = { n.irLoc with stmtIdx := n.irLoc.stmtIdx + 1 }) &&
      decide (Flow n s) &&
      decide (∀ q ∈ s.jpMap, q ∈ n.jpMap) && (irSym == sym) && decide (args.length ≤ 5) &&
      arguments n.varMap args rs &&
      (match d with
      | none => true
      | some r => decide (jpProtected ctx r s.jpMap)) &&
      s.varMap.all (fun p => if p.1 = dst then
        match d with
        | none => false
        | some r => decide (p.2 = .reg r)
        else decide (p ∈ n.varMap) && match d with
          | none => true
          | some r => avoids r p.2)
  | _, _, _ => false)

private theorem arguments_eval {m env st}
    (hv : ∀ p ∈ m, ∃ v, env.vars p.1 = some v ∧ p.2.Matches st v)
    {args rs} (ha : arguments m args rs = true) :
    evalAtoms env args = some (rs.map (fun r => MonoVal.scalar (st.vregs r))) ∧
      args.length = rs.length := by
  induction args generalizing rs with
  | nil =>
    cases rs
    all_goals simp_all [arguments, evalAtoms]
  | cons a args ih =>
    cases rs with
    | nil => simp [arguments] at ha
    | cons r rs =>
      simp only [arguments, Bool.and_eq_true, decide_eq_true_eq] at ha
      obtain ⟨v, he, hm⟩ := value_sound hv ha.1
      cases v
      all_goals simp only [VarRep.Matches] at hm
      all_goals try contradiction
      obtain ⟨hx, hl⟩ := ih ha.2
      simp [evalAtoms, he, ← hm, hx, hl]
private theorem packed (st : IRState) (rs : List VReg) (hl : rs.length ≤ 5) :
    sysArgs (rs.map (fun r => MonoVal.scalar (st.vregs r))) = some (evalCallArgs st rs.toArray) := by
  rcases rs with _ | ⟨a, rs⟩
  · rfl
  rcases rs with _ | ⟨b, rs⟩
  · simp [sysArgs, evalCallArgs]
  rcases rs with _ | ⟨c, rs⟩
  · simp [sysArgs, evalCallArgs]
  rcases rs with _ | ⟨d, rs⟩
  · simp [sysArgs, evalCallArgs]
  rcases rs with _ | ⟨e, rs⟩
  · simp [sysArgs, evalCallArgs]
  rcases rs with _ | ⟨f, rs⟩
  · simp [sysArgs, evalCallArgs]
  · simp at hl
private theorem matches_regs {a b : IRState} (h : a.vregs = b.vregs) (rep : VarRep) :
    ∀ v, rep.Matches a v → rep.Matches b v := by
  induction rep using VarRep.rec
    (motive_2 := fun rs => ∀ vs, VarRep.MatchesList a rs vs → VarRep.MatchesList b rs vs)
  all_goals intros
  all_goals rename_i v hv
  all_goals cases v
  all_goals simp_all [VarRep.Matches, VarRep.MatchesList]
private theorem jp_regs {ctx jm js a b} (h : a.vregs = b.vregs) (hj : JpEnvRel ctx jm js a) :
    JpEnvRel ctx jm js b := by
  induction hj with
  | mk hv hj ih =>
    refine .mk ?_ (fun q hq jp n hf hn => ih q hq jp n hf hn h)
    intro q hq
    obtain ⟨jp, n, hf, hn, hb, hp, hm⟩ := hv q hq
    refine ⟨jp, n, hf, hn, hb, hp, ?_⟩
    intro p hpm hnot
    obtain ⟨v, he, hv⟩ := hm p hpm hnot
    exact ⟨v, he, matches_regs h p.2 v hv⟩
private theorem syscall_run {ctx n d sym rs}
    (ha : syscall? ctx n = some (d, sym, rs)) (ic : IRCursor) (blk : Block)
    (hf : n.irLoc.func? ctx.target = some ic.func) (hb : ic.bid = n.irLoc.blockId)
    (hblk : findBlock? ic.func.blocks.toList ic.bid = some blk)
    (hs : ic.stmts = blk.stmts.toList.drop n.irLoc.stmtIdx)
    {rv mem host} (hc : solanaSyscallSem.call sym (evalCallArgs ic.st rs.toArray)
      ic.st.mem ic.env = some (rv, mem, host)) :
    IRStep ctx.target ic { ic with
      stmts := blk.stmts.toList.drop (n.irLoc.stmtIdx + 1)
      st := hostResult ic.st d rv mem
      env := host } := by
  unfold syscall? at ha
  simp only [hf] at ha
  dsimp only [Bind.bind, Option.bind] at ha
  rw [← hb, hblk] at ha
  dsimp only [Bind.bind, Option.bind] at ha
  cases hd : blk.stmts.toList.drop n.irLoc.stmtIdx with
  | nil => simp [hd] at ha
  | cons stmt rest =>
    cases stmt
    all_goals simp only [hd] at ha
    all_goals try contradiction
    next d' sym' rs' =>
      cases ha
      simp only [Array.toArray_toList] at hc
      rw [List.drop_add_one_eq_tail_drop, hd]
      exact .syscall (hs.trans hd) hc

/-- Local simulation at every input whose private region is respected by the source syscall. -/
theorem checkSyscall_sound_observable {ctx n} (hc : checkSyscall ctx n = true)
    (x : Input) (ho : ∀ dst sym args body,
      n.srcCode = .letBind dst (.externCall sym args) body → Respects x.privateRegion sym) :
    ∀ ks ms ic cs, StateRel ctx n ks x ms ic cs →
      (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
        ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧ ObsEq x y z) ∧
      (∀ code env k mc, MonoStep ctx.source ctx.rodata ms (.running code env k mc) →
        ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
          StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
          StateRel ctx n' ks' x (.running code env k mc) ic' cs') := by
  obtain ⟨hguard, hc⟩ := Bool.and_eq_true_iff.mp hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  split at hc
  next dst sym args body j d irSym rs hcode hsucc ha =>
    split at hc
    next => contradiction
    next s hn =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨houtSafe, hbody⟩, hloc⟩, hdepth⟩, hjps⟩, hsym⟩, hlen⟩, hargs⟩, hwrite⟩, hvars⟩ := hc
      subst irSym
      intro ks ms ic cs hrel
      obtain ⟨code, env, k, mc, hms, hc, hk, hd, hf, hb, ⟨blk, hblk, hstmts⟩,
        hm, hh, hsp, hro, hv, hj⟩ := hrel
      subst ms
      rw [hc, hcode]
      obtain ⟨heval, hlength⟩ := arguments_eval hv hargs
      have hpack := packed ic.st rs (hlength ▸ hlen)
      refine ⟨?_, ?_⟩
      · intro y hstep
        cases hstep
      · intro code' env' k' mc' hstep
        cases hstep with
        | letVal he =>
          simp only [evalRhs, heval, hpack] at he
          cases hcall : solanaSyscallSem.call sym (evalCallArgs ic.st rs.toArray) mc.mem mc.host with
          | none => simp [hcall] at he
          | some result =>
            rcases result with ⟨rv, mem, host⟩
            simp only [hcall, RhsOut.val.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            obtain ⟨mem', hcall', hm'⟩ := ho dst sym args body hcode _ _ _ _ _ _ _ hm hcall
            rw [← hh] at hcall'
            have hseg := syscall_run ha ic blk hf hb hblk hstmts hcall'
            refine ⟨j, by simp [hsucc], s, ks, _, cs, hn, StackSegs.of_segs (.single hseg) cs, ?_⟩
            refine ⟨body, env.bind dst (.scalar rv), k, _, rfl, hbody.symm, (by
              change ABIFramesScoped ctx x (modeOf ctx s.irLoc.helperLabel?) _ s.irLoc.helperLabel? s.kont k ks cs
              rw [hloc, hdepth.1]
              apply ABIFramesScoped.transport hk (.single_checked hguard ⟨hf, hb, blk, hblk, hstmts⟩ hseg)
              intro sg hsg
              cases d with
              | none => rfl
              | some r =>
                rw [hsg] at houtSafe
                simp [hostResult, IRState.setVReg, IRState.setMem, of_decide_eq_true houtSafe]),
              hdepth.depth hd, ?_, ?_,
              ⟨blk, hblk, ?_⟩, ?_, rfl, ?_, ?_, ?_, ?_⟩
            · simpa [hloc, IRLoc.func?] using hf
            · simpa [hloc] using hb
            · simp [hloc]
            · cases d
              all_goals exact hm'
            · cases d
              all_goals exact hsp
            · cases d
              all_goals exact hro
            · intro p hp
              have hpv := hvars p hp
              by_cases he : p.1 = dst
              · simp only [he, ↓reduceIte] at hpv
                cases d with
                | none => contradiction
                | some r =>
                  have hr := of_decide_eq_true hpv
                  refine ⟨.scalar rv, by simp [MonoEnv.bind, he], ?_⟩
                  simp [hr, VarRep.Matches, hostResult, IRState.setVReg]
              · simp only [he, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hpv
                obtain ⟨v, hev, hmatch⟩ := hv p hpv.1
                refine ⟨v, by simpa [MonoEnv.bind, he] using hev, ?_⟩
                have hmatch' := matches_regs (a := ic.st) (b := ic.st.setMem mem') rfl p.2 v hmatch
                cases d with
                | none => exact hmatch'
                | some r => exact action_preserves (.imm r rv) _ p.2 v hpv.2 hmatch'
            · have hj' := jp_regs (a := ic.st) (b := ic.st.setMem mem') rfl (jp_subset hjps hj)
              cases d with
              | none => exact hj'
              | some r =>
                  exact jp_write (of_decide_eq_true hwrite) hj' rv
        | letCall he =>
          simp only [evalRhs, heval, hpack] at he
          split at he
          all_goals contradiction
  next => contradiction

/-- These two host operations respect arbitrary compiler-private scratch. -/
def check (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkSyscall ctx n && match n.srcCode with
  | .letBind _ (.externCall sym _) _ => sym == "sol_memset_" || sym == "sol_log_64_"
  | _ => false

theorem sound (ctx : LowerCtx) (n : LowerNode) (h : check ctx n = true) :
    NodeSimulation ctx n := by
  intro ks x ms ic cs hr _
  obtain ⟨hc, hs⟩ := Bool.and_eq_true_iff.mp h
  apply checkSyscall_sound_observable hc x ?_ ks ms ic cs hr
  intro dst sym args body he
  simp only [he, Bool.or_eq_true, beq_iff_eq] at hs
  rcases hs with rfl | rfl
  · exact LowerEffects.respects_memset x.privateRegion
  · exact LowerEffects.respects_log64 x.privateRegion

end Effects

end OrdinaryLift



end LeanSVM.Compiler.LowerABIEndToEnd
