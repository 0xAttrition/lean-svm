import LeanSVM.Compiler.LowerLayout
import LeanSVM.Verify.Hygiene

/-!
  LeanSVM.Compiler.LowerFold
  Step 16 of the compiler-verification chain (`aeyakovenko/lean-svm#69`): zero-test folding.

  `foldDecidedZeroTests` rewrites a branch on a scrutinee known to be zero or nonzero into
  `Term.jmp`. `checkZeroFold` accepts a certificate node for that shape when the source is
  `.cases`, the scrutinee representation is a constant scalar, natural, or constructor tag,
  and the IR terminator is an unconditional jump to the alternative selected by that tag.
  A block parameter is a literal join: every incoming edge must carry a `constImm` of one
  shared polarity. Mixed zero and nonzero literals are rejected, and so is a jump to the
  other alternative. `Lower.lean` is not imported directly. It is already reachable through
  `LowerLayout` and does not import this module, so the chain does not cycle.
-/

namespace LeanSVM.Compiler.LowerFold

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerValue LeanSVM.Compiler.LowerLayout

attribute [local instance] instDecidableEqVarRep instDecidableEqMonoCode

/-! ## 1. Polarity and the selected alternative -/

/-- `some true` when the representation is the zero scalar, zero natural, or tag `0`. -/
def repIsZero? : VarRep → Option Bool
  | .constScalar v => some (decide (v = 0))
  | .constNat n => some (decide (n = 0))
  | .ctorTag t _ => some (decide (t = 0))
  | _ => none

/-- Tag selected by a constant representation (`UInt64.toNat` for scalars). -/
def repTag? : VarRep → Option Nat
  | .constScalar v => some v.toNat
  | .constNat n => some n
  | .ctorTag t _ => some t
  | _ => none

/-- Constructor payloads must be empty when an alternative binds no fields. -/
def payloadFree : VarRep → Bool
  | .ctorTag _ fs => decide (fs = [])
  | _ => true

/-- Body taken by `selectAlt` for `rep`, requiring empty binders on a matching arm. -/
def resolveBody (rep : VarRep) (alts : List (Nat × List MonoVar × MonoCode))
    (dflt : Option MonoCode) : Option MonoCode :=
  match repTag? rep with
  | none => none
  | some tag =>
    match alts.find? (fun a => a.1 == tag) with
    | some (_, ps, b) =>
      if decide (ps = []) && payloadFree rep then some b else none
    | none => dflt

theorem lookup_mem {m : VarMap} {k : MonoVar} {r : VarRep}
    (h : m.lookup? k = some r) : (k, r) ∈ m := by
  unfold VarMap.lookup? at h
  obtain ⟨p, hp, heq⟩ := Option.map_eq_some_iff.mp h
  have hp' := List.mem_of_find?_eq_some hp
  have hx : p.1 = k := by simpa using List.find?_some hp
  have heq' : p = (k, r) := Prod.ext hx heq
  exact heq' ▸ hp'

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

/-! ## 2. Incoming literal joins -/

/-- Agreement of incoming literal polarities. `conflict` rejects mixed or unknown edges. -/
inductive JoinInfo where
  | absent
  | agreed (isZero : Bool)
  | conflict

/-- Zero-ness of each `constImm` argument passed to parameter `i` of `b`. -/
def edgeLits (f : Func) (b : Block) (i : Nat) : Option (List Bool) :=
  let edges := f.blocks.toList.flatMap fun pred =>
    pred.term.edges.filterMap fun edge =>
      if edge.1 == b.id then some (pred, edge.2) else none
  edges.mapM fun pair =>
    match pair.2[i]? with
    | none => none
    | some arg =>
      match pair.1.stmts.toList.reverse.find? (fun s => s.defReg? == some arg) with
      | some (.constImm _ v) => some (v == 0)
      | _ => none

def agree? : List Bool → Option Bool
  | [] => none
  | z :: zs => if zs.all (· == z) then some z else none

/-- Literal join of `b`'s parameters. Empty parameters are not a join. -/
def joinInfo (f : Func) (b : Block) : JoinInfo :=
  if b.params.isEmpty then
    .absent
  else
    let pols := (List.range b.params.size).filterMap fun i => (edgeLits f b i).bind agree?
    if pols.length == b.params.size then
      match pols with
      | [] => .conflict
      | z :: zs => if zs.all (· == z) then .agreed z else .conflict
    else
      .conflict

def joinGate (isZero : Bool) : JoinInfo → Bool
  | .absent => true
  | .agreed w => isZero == w
  | .conflict => false

def locBlock? (ctx : LowerCtx) (n : LowerNode) : Option (Func × Block) :=
  match n.irLoc.func? ctx.target with
  | none => none
  | some f =>
    match findBlock? f.blocks.toList n.irLoc.blockId with
    | none => none
    | some b => some (f, b)

/-- The folded terminator is `Term.jmp` of an empty argument list, at the end of the block. -/
def checkJmp (f : Func) (b : Block) (n s : LowerNode) : Bool :=
  decide (n.irLoc.stmtIdx = b.stmts.size) &&
  match b.term with
  | .jmp tgt args =>
    match findBlock? f.blocks.toList tgt with
    | none => false
    | some tb =>
      decide (args = #[]) && decide (tb.params = #[]) &&
        decide (s.irLoc = { n.irLoc with blockId := tgt, stmtIdx := 0 })
  | _ => false

def succOk (n s : LowerNode) (body : MonoCode) : Bool :=
  decide (s.srcCode = body) &&
    decide (Flow n s) &&
    decide (∀ q ∈ s.jpMap, q ∈ n.jpMap) &&
    s.varMap.all (fun p => decide (p ∈ n.varMap))

/-- Zero-test fold validator. Rule tag is `LowerRule.zeroFold`. -/
def checkZeroFold (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .zeroFold &&
    match n.srcCode, n.succs with
    | .cases scrut alts dflt, [j] =>
      match ctx.cert.nodes[j]? with
      | none => false
      | some s =>
        match n.varMap.lookup? scrut, locBlock? ctx n with
        | some rep, some (f, b) =>
          match repIsZero? rep, resolveBody rep alts dflt with
          | some z, some body =>
            joinGate z (joinInfo f b) && succOk n s body && checkJmp f b n s
          | _, _ => false
        | _, _ => false
    | _, _ => false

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
      IRSegs ctx.target ic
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
          simpa [hbind] using IRSegs.single hstep
      | br _ _ _ _ _ => simp [hterm] at hrest
      | brCmp _ _ _ _ _ _ _ => simp [hterm] at hrest
      | brCmpImm _ _ _ _ _ _ _ => simp [hterm] at hrest
      | ret _ => simp [hterm] at hrest
      | unreach => simp [hterm] at hrest

/-- An accepted zero-fold node steps the source `cases` and the IR `jmp` together. -/
theorem checkZeroFold_sound : RuleSound checkZeroFold := by
  intro ctx n h
  unfold checkZeroFold at h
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
                    intro ks x ms ic cs hrel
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
                          hn, StackSegs.of_segs hseg cs, ?_⟩
                        refine ⟨body, env, k, mc, rfl, hsrc.symm, hdepth.move hk, hdepth.depth hd, ?_, ?_, ?_, hm, hh,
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

/-! ## 3. Concrete witnesses -/

def zeroAlt : MonoCode := .ret 0
def nzAlt : MonoCode := .ret 2

def joinBody : MonoCode := .cases 2 [(0, [], zeroAlt), (1, [], nzAlt)] none

def zeroEntry : MonoCode :=
  .jp 1 [2] joinBody
    (.letBind 4 (.atom (.lit (.bool false)))
      (.cases 4
        [(0, [], .letBind 5 (.ctor 0 []) (.jmp 1 [.var 5])),
         (1, [], .letBind 6 (.ctor 0 []) (.jmp 1 [.var 6]))]
        none))

def zeroSource : MonoProgram := mkProg zeroEntry

def headerBlk : Block :=
  { id := 0, stmts := #[.constImm 2 0], term := .brCmpImm .eq 2 (0 : Int32) 1 #[] 2 #[] }

def armBlk (i : BlockId) (r : VReg) (v : UInt64) : Block :=
  { id := i, stmts := #[.constImm r v], term := .jmp 3 #[r] }

def joinBlk (tgt : BlockId) : Block :=
  { id := 3, params := #[3], stmts := #[], term := .jmp tgt #[] }

def retBlk (i : BlockId) : Block :=
  { id := i, stmts := #[], term := .ret 0 }

def foldBlocks (second : UInt64) (tgt : BlockId) : Array Block :=
  #[headerBlk, armBlk 1 1 0, armBlk 2 4 second, joinBlk tgt, retBlk 4, retBlk 5]

def foldFunc (second : UInt64) (tgt : BlockId) : Func :=
  { name := "fold", params := #[0], blocks := foldBlocks second tgt }

def zeroNode : LowerNode :=
  { id := 0, srcCode := joinBody, irLoc := ⟨none, 3, 0⟩
    varMap := [(2, .ctorTag 0 [])], jpMap := [], callDepth? := some 0
    rule := .zeroFold, succs := [1] }

def zeroSucc : LowerNode :=
  { id := 1, srcCode := zeroAlt, irLoc := ⟨none, 4, 0⟩
    varMap := [(2, .ctorTag 0 [])], jpMap := [], callDepth? := some 0
    rule := .ret, succs := [] }

def foldCtx (second : UInt64) (tgt : BlockId) (succ : LowerNode) : LowerCtx :=
  { source := zeroSource, rodata := []
    target := { entry := foldFunc second tgt, rodata := ByteArray.empty }
    cert := { nodes := #[zeroNode, succ], entry := 0, helpers := #[] } }

def zeroCtx : LowerCtx := foldCtx 0 4 zeroSucc

def nzEntry : MonoCode :=
  .letBind 1 (.ctor 1 [])
    (.cases 1 [(0, [], .unreach), (1, [], .ret 0)] none)

def nzSource : MonoProgram := mkProg nzEntry

def nzNode : LowerNode :=
  { id := 0
    srcCode := .cases 1 [(0, [], .unreach), (1, [], .ret 0)] none
    irLoc := ⟨none, 0, 0⟩, varMap := [(1, .ctorTag 1 [])], jpMap := []
    callDepth? := some 0, rule := .zeroFold, succs := [1] }

def nzSucc : LowerNode :=
  { id := 1, srcCode := .ret 0, irLoc := ⟨none, 1, 0⟩
    varMap := [(1, .ctorTag 1 [])], jpMap := [], callDepth? := some 0
    rule := .ret, succs := [] }

def nzBlocks : Array Block :=
  #[ { id := 0, stmts := #[], term := .jmp 1 #[] }
   , { id := 1, stmts := #[], term := .ret 0 } ]

def nzCtx : LowerCtx :=
  { source := nzSource, rodata := []
    target :=
      { entry := { name := "nz", params := #[0], blocks := nzBlocks }
        rodata := ByteArray.empty }
    cert := { nodes := #[nzNode, nzSucc], entry := 0, helpers := #[] } }

def badSucc : LowerNode :=
  { zeroSucc with srcCode := nzAlt, irLoc := ⟨none, 5, 0⟩ }

def badCtx : LowerCtx := foldCtx 0 5 badSucc

def mixedCtx : LowerCtx := foldCtx 1 4 zeroSucc

theorem zero_program_checked : checkMonoProgram zeroSource = true := by decide

theorem nz_program_checked : checkMonoProgram nzSource = true := by decide

theorem mixed_program_checked : checkMonoProgram mixedCtx.source = true := by decide

theorem bad_program_checked : checkMonoProgram badCtx.source = true := by decide

/-- Equal incoming zero literals permit a fold onto the zero alternative. -/
theorem incoming_zeros_fold : checkZeroFold zeroCtx zeroNode = true := by decide

theorem incoming_zeros_sim : NodeSimulation zeroCtx zeroNode :=
  checkZeroFold_sound _ _ incoming_zeros_fold

/-- A known constructor tag `1` folds onto the nonzero alternative. -/
theorem nonzero_tag_fold : checkZeroFold nzCtx nzNode = true := by decide

theorem nonzero_tag_sim : NodeSimulation nzCtx nzNode :=
  checkZeroFold_sound _ _ nonzero_tag_fold

/-- Incoming tags `0` and `1` do not agree, so the fold is rejected. -/
theorem mixed_tags_rejected : checkZeroFold mixedCtx zeroNode = false := by decide

/-- A zero scrutinee must not jump to the nonzero alternative. -/
theorem wrong_polarity_rejected : checkZeroFold badCtx zeroNode = false := by decide

theorem zero_reachable (x : Input) :
    MonoHalts zeroSource [] x ⟨x.ptr, x.initMem, x.hostState⟩ := by
  have hI : MonoState.init zeroSource x =
      .running zeroEntry (MonoEnv.empty.bind 0 (.scalar x.ptr)) []
        ⟨x.initMem, x.hostState, x.initStackSp⟩ := rfl
  unfold MonoHalts
  rw [hI]
  refine .step .jpDef ?_
  refine .step (.letVal rfl) ?_
  refine .step (.casesTake rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.jmp rfl) ?_
  refine .step (.casesTake rfl) ?_
  exact .step (.retTop rfl) (.refl _)

theorem nonzero_reachable (x : Input) :
    MonoHalts nzSource [] x ⟨x.ptr, x.initMem, x.hostState⟩ := by
  have hI : MonoState.init nzSource x =
      .running nzEntry (MonoEnv.empty.bind 0 (.scalar x.ptr)) []
        ⟨x.initMem, x.hostState, x.initStackSp⟩ := rfl
  unfold MonoHalts
  rw [hI]
  refine .step (.letVal rfl) ?_
  refine .step (.casesTake rfl) ?_
  exact .step (.retTop rfl) (.refl _)

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerFold."

end LeanSVM.Compiler.LowerFold
