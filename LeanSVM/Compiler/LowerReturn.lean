import LeanSVM.Compiler.LowerLayout
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler.LowerReturn

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.LowerCertificate

/-- Scalar exit expressions, including the SVM error ABI's reserved zero code. -/
inductive ExitValue where
  | imm (v : UInt64)
  | reg (r : VReg)
  | error (r : VReg)
  deriving DecidableEq

def ExitValue.eval (st : IRState) : ExitValue → UInt64
  | .imm v => v
  | .reg r => st.vregs r
  | .error r => if st.vregs r == 0 then Err.customBase else st.vregs r

/-- The entry ABI interpreted over certificate representations. Dynamic constructor tags are
    not part of this checkout's `VarRep` datatype. -/
def exitValue : VarRep → Option ExitValue
  | .reg r => some (.reg r)
  | .constScalar c => some (.imm c)
  | .ctorTag 0 _ => some (.imm 0)
  | .ctorTag 1 (.constScalar c :: _) => some (.imm (if c == 0 then Err.customBase else c))
  | .ctorTag 1 (.reg r :: _) => some (.error r)
  | .ctorTag 2 (.constScalar c :: _) => some (.imm c)
  | .ctorTag 2 (.reg r :: _) => some (.reg r)
  | _ => none

private theorem exitValue_sound {st : IRState} {rep : VarRep} {v : MonoVal} {a : ExitValue}
    (h : exitValue rep = some a) (hm : rep.Matches st v) : entryCode v = some (a.eval st) := by
  cases rep with
  | joinedStep _ _ => simp [exitValue] at h
  | joinedPair _ _ _ => simp [exitValue] at h
  | boolReg _ => simp [exitValue] at h
  | reg r =>
    cases v
    all_goals simp only [exitValue, Option.some.injEq] at h
    all_goals cases h
    all_goals simp_all [VarRep.Matches, entryCode, ExitValue.eval]
  | constScalar c =>
    cases v
    all_goals simp only [exitValue, Option.some.injEq] at h
    all_goals cases h
    all_goals simp_all [VarRep.Matches, entryCode, ExitValue.eval]
  | ctorTag t fs =>
    cases v
    all_goals try contradiction
    next tag vs =>
      obtain ⟨rfl, hm⟩ := hm
      cases t with
      | zero =>
        simp only [exitValue, Option.some.injEq] at h
        cases h
        rfl
      | succ t =>
        cases t with
        | zero =>
          cases fs with
          | nil => simp [exitValue] at h
          | cons f fs =>
            cases vs with
            | nil => contradiction
            | cons w ws =>
              have hhead := hm.1
              cases f
              all_goals cases w
              all_goals simp only [exitValue, Option.some.injEq] at h
              all_goals try contradiction
              all_goals cases h
              all_goals simp_all [VarRep.Matches, entryCode, ExitValue.eval]
        | succ t =>
          cases t with
          | succ t => simp [exitValue] at h
          | zero =>
            cases fs with
            | nil => simp [exitValue] at h
            | cons f fs =>
              cases vs with
              | nil => contradiction
              | cons w ws =>
                have hhead := hm.1
                cases f
                all_goals cases w
                all_goals simp only [exitValue, Option.some.injEq] at h
                all_goals try contradiction
                all_goals cases h
                all_goals simp_all [VarRep.Matches, entryCode, ExitValue.eval]
  | constNat => simp [exitValue] at h
  | erased => simp [exitValue] at h

/-- A direct scalar exit, with at most one materialization instruction. -/
def checkScalar (ss : List Stmt) (t : Term) (a : ExitValue) : Bool :=
  match ss, t, a with
  | [], .ret r, .reg s => r == s
  | [.constImm r c], .ret s, .imm d => r == s && c == d
  | _, _, _ => false

private theorem scalar_run {p : Program} {ic : IRCursor} {blk : Block} {a : ExitValue}
    (hb : findBlock? ic.func.blocks.toList ic.bid = some blk)
    (h : checkScalar ic.stmts blk.term a = true) :
    ∃ c, IRSegs p ic c ∧ c.Ret (a.eval ic.st) ic.st.mem ic.env := by
  unfold checkScalar at h
  split at h
  next a0 r s hs ht =>
    have he : r = s := by simpa using h
    subst s
    exact ⟨ic, .refl _, hs, blk, hb, by simp [ht, evalIRTerm, ExitValue.eval], rfl, rfl⟩
  next a0 r v s d hs ht =>
    obtain ⟨he, hv⟩ := Bool.and_eq_true_iff.mp h
    have he' : r = s := by simpa using he
    have hv' : v = d := by simpa using hv
    subst s
    subst d
    refine ⟨{ ic with stmts := [], st := ic.st.setVReg r v },
      .single (.plain hs rfl rfl), rfl, blk, hb, ?_, rfl, rfl⟩
    simp [ht, evalIRTerm, ExitValue.eval]
  next => contradiction

/-- A scalar return, optionally through a singleton parameter of an empty return block. -/
def checkExit (f : Func) (ss : List Stmt) (t : Term) (a : ExitValue) : Bool :=
  match t with
  | .jmp join args =>
    match args.toList with
    | [arg] =>
      checkScalar ss (.ret arg) a &&
      match findBlock? f.blocks.toList join with
      | some b =>
        match b.params.toList, b.term with
        | [param], .ret result => b.stmts.isEmpty && param == result
        | _, _ => false
      | none => false
    | _ => false
  | _ => checkScalar ss t a

private theorem exit_run {p : Program} {ic : IRCursor} {blk : Block} {a : ExitValue}
    (hb : findBlock? ic.func.blocks.toList ic.bid = some blk)
    (h : checkExit ic.func ic.stmts blk.term a = true) :
    ∃ c, IRSegs p ic c ∧ c.Ret (a.eval ic.st) ic.st.mem ic.env := by
  unfold checkExit at h
  split at h
  next join args ht =>
    split at h
    next arg ha =>
      have ha' : args = #[arg] := by simpa using congrArg List.toArray ha
      subst args
      obtain ⟨hs, h⟩ := Bool.and_eq_true_iff.mp h
      split at h
      next b hj =>
        split at h
        next param result hp hr =>
          have hp' : b.params = #[param] := by simpa using congrArg List.toArray hp
          obtain ⟨hempty, heq⟩ := Bool.and_eq_true_iff.mp h
          have heq' : param = result := by simpa using heq
          subst result
          have hempty' : b.stmts = #[] := by simpa [Array.isEmpty] using hempty
          -- Scalar execution does not depend on the terminator until its final observation.
          unfold checkScalar at hs
          split at hs
          next r s hss hret =>
            have hrs : r = s := by simpa using hs
            cases hret
            subst s
            let z : IRCursor :=
              { ic with bid := join, stmts := [], st := LowerProofs.bindBlockParams b.params #[arg] ic.st }
            refine ⟨z, .single ?_, rfl, b, hj, ?_, ?_, rfl⟩
            · simpa [z, hempty'] using IRStep.jump hss hb (by simp [ht, evalIRTerm]) hj
                (by simp [hp'])
            · simp [z, hr, hp', evalIRTerm, LowerProofs.bindBlockParams, bindParallelVals, ExitValue.eval]
            · simp [z, LowerProofs.bindBlockParams]
          next r v s d hss hret =>
            obtain ⟨he, hv⟩ := Bool.and_eq_true_iff.mp hs
            have he' : r = s := by simpa using he
            have hv' : v = d := by simpa using hv
            cases hret
            subst r
            subst d
            let mid := { ic with stmts := [], st := ic.st.setVReg arg v }
            let z : IRCursor :=
              { mid with bid := join, stmts := [], st := LowerProofs.bindBlockParams b.params #[arg] mid.st }
            refine ⟨z, .step (.plain hss rfl rfl) (.single ?_), rfl, b, hj, ?_, ?_, rfl⟩
            · simpa [z, hempty'] using
                (IRStep.jump (c := mid) rfl hb (by simp [ht, evalIRTerm]) hj (by simp [hp']))
            · simp [z, mid, hr, hp', evalIRTerm, LowerProofs.bindBlockParams, bindParallelVals, ExitValue.eval]
            · simp [z, mid, LowerProofs.bindBlockParams]
          next => contradiction
        next => contradiction
      next => contradiction
    next => contradiction
  next => exact scalar_run hb h

/-- Both branches either return directly or jump to the same parameterized return block. -/
def sameExit (t u : Term) : Bool :=
  match t, u with
  | .ret _, .ret _ => true
  | .jmp j _, .jmp k _ => j == k
  | _, _ => false

/-- Check zero and nonzero arms in semantic order, independently of branch orientation. -/
def checkErrorArms (f : Func) (zeroId nonzero : BlockId) (r : VReg) : Bool :=
  match findBlock? f.blocks.toList zeroId, findBlock? f.blocks.toList nonzero with
  | some b, some c =>
    b.params.isEmpty && c.params.isEmpty && sameExit b.term c.term &&
    checkExit f b.stmts.toList b.term (.imm Err.customBase) &&
    checkExit f c.stmts.toList c.term (.reg r)
  | _, _ => false

/-- An error register must be tested against zero before it can be returned. -/
def checkError (f : Func) (ss : List Stmt) (t : Term) (r : VReg) : Bool :=
  match ss, t with
  | [], .brCmpImm op s imm yes ya no na =>
    decide (imm = 0 ∧ ya = #[] ∧ na = #[]) && r == s &&
    match op with
    | .eq => checkErrorArms f yes no r
    | .ne => checkErrorArms f no yes r
    | _ => false
  | _, _ => false

private theorem error_run {p : Program} {ic : IRCursor} {blk : Block} {r : VReg}
    (hb : findBlock? ic.func.blocks.toList ic.bid = some blk)
    (h : checkError ic.func ic.stmts blk.term r = true) :
    ∃ c, IRSegs p ic c ∧ c.Ret ((ExitValue.error r).eval ic.st) ic.st.mem ic.env := by
  unfold checkError at h
  split at h
  next op s imm yes ya no na hs ht =>
    obtain ⟨hgr, h⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hg, hr⟩ := Bool.and_eq_true_iff.mp hgr
    obtain ⟨hi, hya, hna⟩ := of_decide_eq_true hg
    subst imm
    subst ya
    subst na
    have hr' : r = s := by simpa using hr
    subst s
    cases op with
    | eq =>
      simp only at h
      unfold checkErrorArms at h
      split at h
      next b c hy hn =>
        simp [Array.isEmpty] at h
        obtain ⟨⟨⟨⟨hbp, hcp⟩, _⟩, hyes⟩, hno⟩ := h
        have hbp' : b.params = #[] := hbp
        have hcp' : c.params = #[] := hcp
        by_cases hz : ic.st.vregs r == 0
        · have hj : IRStep p ic { ic with bid := yes, stmts := b.stmts.toList } := by
            simpa [hbp'] using
              (IRStep.jump (p := p) (args := #[]) hs hb
                (by simp [ht, evalIRTerm, CmpOp.evalU64, show signExt32 0 = 0 from rfl, hz]) hy
                (by simp [hbp']))
          obtain ⟨z, hseg, hret⟩ := exit_run (ic := { ic with bid := yes, stmts := b.stmts.toList })
            hy hyes
          exact ⟨z, .step hj hseg, by simpa [ExitValue.eval, hz] using hret⟩
        · have hj : IRStep p ic { ic with bid := no, stmts := c.stmts.toList } := by
            simpa [hcp'] using
              (IRStep.jump (p := p) (args := #[]) hs hb
                (by simp [ht, evalIRTerm, CmpOp.evalU64, show signExt32 0 = 0 from rfl, hz]) hn
                (by simp [hcp']))
          obtain ⟨z, hseg, hret⟩ := exit_run (ic := { ic with bid := no, stmts := c.stmts.toList })
            hn hno
          exact ⟨z, .step hj hseg, by simpa [ExitValue.eval, hz] using hret⟩
      next => simp at h
    | ne =>
      simp only at h
      unfold checkErrorArms at h
      split at h
      next b c hy hn =>
        simp [Array.isEmpty] at h
        obtain ⟨⟨⟨⟨hbp, hcp⟩, _⟩, hyes⟩, hno⟩ := h
        have hbp' : b.params = #[] := hbp
        have hcp' : c.params = #[] := hcp
        by_cases hz : ic.st.vregs r = 0
        · have hj : IRStep p ic { ic with bid := no, stmts := b.stmts.toList } := by
            simpa [hbp'] using
              (IRStep.jump (p := p) (args := #[]) hs hb
                (by simp [ht, evalIRTerm, CmpOp.evalU64, show signExt32 0 = 0 from rfl, hz]) hy
                (by simp [hbp']))
          obtain ⟨z, hseg, hret⟩ := exit_run (ic := { ic with bid := no, stmts := b.stmts.toList })
            hy hyes
          exact ⟨z, .step hj hseg, by simpa [ExitValue.eval, hz] using hret⟩
        · have hj : IRStep p ic { ic with bid := yes, stmts := c.stmts.toList } := by
            simpa [hcp'] using
              (IRStep.jump (p := p) (args := #[]) hs hb
                (by simp [ht, evalIRTerm, CmpOp.evalU64, show signExt32 0 = 0 from rfl, hz]) hn
                (by simp [hcp']))
          obtain ⟨z, hseg, hret⟩ := exit_run (ic := { ic with bid := yes, stmts := c.stmts.toList })
            hn hno
          exact ⟨z, .step hj hseg, by simpa [ExitValue.eval, hz] using hret⟩
      next => simp at h
    | _ => contradiction
  next => contradiction

/-- Validate a top-level return at its exact IR cursor. Both the function identity and zero
    call depth are checked, since helper returns require a different continuation rule. -/
def checkReturn (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .ret && decide (n.kont = .direct none) &&
  decide (n.callDepth? = some 0) && decide (n.irLoc.helperLabel? = none) &&
  match n.srcCode with
  | .ret x =>
    match n.varMap.lookup? x, n.irLoc.func? ctx.target with
    | some rep, some f =>
      f.isEntry &&
      match exitValue rep, findBlock? f.blocks.toList n.irLoc.blockId with
      | some a, some b =>
        let ss := b.stmts.toList.drop n.irLoc.stmtIdx
        match a with
        | .error r => checkError f ss b.term r
        | _ => checkScalar ss b.term a
      | _, _ => false
    | _, _ => false
  | _ => false

/-- Every accepted entry return implements `entryCode`, including error-zero normalization. -/
theorem checkReturn_sound : RuleSound checkReturn := by
  intro ctx n h
  simp only [checkReturn, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨_, hmode⟩, hd⟩, _⟩, h⟩ := h
  split at h
  next x hc =>
    split at h
    next rep f hv hf =>
      obtain ⟨_, h⟩ := Bool.and_eq_true_iff.mp h
      split at h
      next a b ha hb =>
        intro ks input ms ic cs hrel
        obtain ⟨code, env, k, mc, hms, hcode, hk, hdepth, hfunc, hbid,
          ⟨blk, hblk, hstmts⟩, hmem, hhost, hsp, hro, hvars, hjp⟩ := hrel
        have hks : ks = [] := List.length_eq_zero_iff.mp (hdepth 0 hd)
        subst ks
        rw [hmode] at hk
        cases hk
        have heq : f = ic.func := Option.some.inj (hf.symm.trans hfunc)
        subst f
        rw [← hbid] at hb
        have heq : b = blk := Option.some.inj (hb.symm.trans hblk)
        subst b
        have hrun : ∃ c, IRSegs ctx.target ic c ∧
            c.Ret (a.eval ic.st) ic.st.mem ic.env := by
          rw [← hstmts] at h
          cases a with
          | error r => exact error_run hblk h
          | imm v => exact scalar_run hblk h
          | reg r => exact scalar_run hblk h
        have hmemvar : (x, rep) ∈ n.varMap := by
          unfold VarMap.lookup? at hv
          obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp hv
          have hx : p.1 = x := by simpa using List.find?_some hp
          have hp' : p = (x, rep) := Prod.ext hx he
          exact hp' ▸ List.mem_of_find?_eq_some hp
        obtain ⟨v, hvv, hm⟩ := hvars (x, rep) hmemvar
        have hentry := exitValue_sound ha hm
        subst ms
        rw [hcode, hc]
        refine ⟨?_, ?_⟩
        · intro y hy
          cases hy with
          | retTop hr =>
            have hr' : a.eval ic.st = _ := Option.some.inj (by simpa [hvv, hentry] using hr)
            obtain ⟨c, hseg, hret⟩ := hrun
            exact ⟨c, ⟨a.eval ic.st, ic.st.mem, ic.env⟩, hseg, hret,
              hr'.symm, hhost.symm, hmem⟩
        · intro code' env' k' mc' hs
          cases hs
      next => contradiction
    next => contradiction
  next => contradiction

/-- A concrete entry return after constructing its result in source variable 1. -/
def returnNode (rep : VarRep) : LowerNode :=
  { id := 0, srcCode := .ret 1, irLoc := ⟨none, 0, 0⟩, varMap := [(1, rep)]
    jpMap := [], callDepth? := some 0, rule := .ret, succs := [] }

def returnContext (rep : VarRep) (code : MonoCode) (blocks : Array Block) : LowerCtx :=
  { source := mkProg code, rodata := []
    target := { entry := { name := "entry_return", params := #[0], blocks := blocks }
                rodata := ByteArray.empty }
    cert := { nodes := #[returnNode rep], entry := 0, helpers := #[] } }

def errZeroNode : LowerNode := returnNode (.ctorTag 1 [.constScalar 0])
def okNode : LowerNode := returnNode (.ctorTag 0 [.erased])

def errZeroCode : MonoCode :=
  .letBind 2 (.atom (.lit (.uint64 0))) (.letBind 1 (.ctor 1 [.var 2]) (.ret 1))

def okCode : MonoCode := .letBind 1 (.ctor 0 [.erased]) (.ret 1)

def errZeroCtx : LowerCtx :=
  returnContext (.ctorTag 1 [.constScalar 0]) errZeroCode
    #[{ id := 0, stmts := #[.constImm 0 Err.customBase], term := .ret 0 }]

def okCtx : LowerCtx :=
  returnContext (.ctorTag 0 [.erased]) okCode
    #[{ id := 0, stmts := #[.constImm 0 0], term := .ret 0 }]

/-- Kernel reduction checks the ABI's reserved error-zero encoding. -/
theorem err_zero_checked : checkReturn errZeroCtx errZeroNode = true := by decide

theorem err_zero_simulation : NodeSimulation errZeroCtx errZeroNode :=
  checkReturn_sound _ _ err_zero_checked

theorem ok_checked : checkReturn okCtx okNode = true := by decide

theorem ok_simulation : NodeSimulation okCtx okNode := checkReturn_sound _ _ ok_checked

theorem err_zero_witness : checkReturn errZeroCtx errZeroNode = true ∧
    NodeSimulation errZeroCtx errZeroNode := ⟨err_zero_checked, err_zero_simulation⟩

theorem ok_witness : checkReturn okCtx okNode = true ∧ NodeSimulation okCtx okNode :=
  ⟨ok_checked, ok_simulation⟩

/-- The source witness actually reaches the accepted return. -/
theorem err_zero_halts (x : Input) :
    MonoHalts errZeroCtx.source [] x ⟨Err.customBase, x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  exact .step (.retTop rfl) (.refl _)

theorem ok_halts (x : Input) : MonoHalts okCtx.source [] x ⟨0, x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  exact .step (.retTop rfl) (.refl _)

/-- Omitting normalization would turn a failing transaction into success. -/
theorem err_zero_raw_rejected : checkReturn
    (returnContext (.ctorTag 1 [.constScalar 0]) errZeroCode
      #[{ id := 0, stmts := #[.constImm 0 0], term := .ret 0 }]) errZeroNode = false := by
  decide

def errRegNode : LowerNode := returnNode (.ctorTag 1 [.reg 1])

def errRegCtx : LowerCtx :=
  returnContext (.ctorTag 1 [.reg 1]) errZeroCode #[
    { id := 0, term := .brCmpImm .eq 1 0 1 #[] 2 #[] },
    { id := 1, stmts := #[.constImm 0 Err.customBase], term := .ret 0 },
    { id := 2, term := .ret 1 }]

/-- Both branches are checked, even when a particular source run only visits one. -/
theorem error_register_checked : checkReturn errRegCtx errRegNode = true := by decide

theorem error_register_simulation : NodeSimulation errRegCtx errRegNode :=
  checkReturn_sound _ _ error_register_checked

theorem error_register_raw_rejected : checkReturn
    (returnContext (.ctorTag 1 [.reg 1]) errZeroCode #[{ id := 0, term := .ret 1 }])
    errRegNode = false := by decide

theorem scalar_register_checked : checkReturn
    (returnContext (.reg 1) (.ret 1) #[{ id := 0, term := .ret 1 }])
    (returnNode (.reg 1)) = true := by decide

theorem scalar_constant_checked : checkReturn
    (returnContext (.constScalar 7) (.ret 1)
      #[{ id := 0, stmts := #[.constImm 4 7], term := .ret 4 }])
    (returnNode (.constScalar 7)) = true := by decide

/-- Canonical `SvmStep.err` carries the code followed by the erased state field. -/
def canonicalErrCode (code : UInt64) : MonoCode :=
  .letBind 2 (.atom (.lit (.uint64 code)))
    (.letBind 1 (.ctor 1 [.var 2, .erased]) (.ret 1))

def canonicalErrCtx (code : UInt64) : LowerCtx :=
  returnContext (.ctorTag 1 [.constScalar code, .erased]) (canonicalErrCode code)
    #[{ id := 0, stmts := #[.constImm 0 (if code == 0 then Err.customBase else code)], term := .ret 0 }]

theorem canonical_err_zero_checked : checkReturn (canonicalErrCtx 0)
    (returnNode (.ctorTag 1 [.constScalar 0, .erased])) = true := by decide

theorem canonical_err_seven_checked : checkReturn (canonicalErrCtx 7)
    (returnNode (.ctorTag 1 [.constScalar 7, .erased])) = true := by decide

theorem canonical_err_zero_simulation : NodeSimulation (canonicalErrCtx 0)
    (returnNode (.ctorTag 1 [.constScalar 0, .erased])) :=
  checkReturn_sound _ _ canonical_err_zero_checked

theorem canonical_err_seven_simulation : NodeSimulation (canonicalErrCtx 7)
    (returnNode (.ctorTag 1 [.constScalar 7, .erased])) :=
  checkReturn_sound _ _ canonical_err_seven_checked

theorem canonical_err_zero_halts (x : Input) :
    MonoHalts (canonicalErrCtx 0).source [] x ⟨Err.customBase, x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  exact .step (.retTop rfl) (.refl _)

theorem canonical_err_seven_halts (x : Input) :
    MonoHalts (canonicalErrCtx 7).source [] x ⟨7, x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  exact .step (.retTop rfl) (.refl _)

/-- The exact dynamic normalization shape emitted by `ensureNonZeroErrReg` in `Lower.lean`:
    nonzero jumps with the original code, zero materializes the fallback, and both pass one
    argument to the shared return block's parameter. -/
def sharedErrBlocks : Array Block := #[
  { id := 0, term := .brCmpImm .ne 1 0 1 #[] 2 #[] },
  { id := 1, term := .jmp 3 #[1] },
  { id := 2, stmts := #[.constImm 3 Err.customBase], term := .jmp 3 #[3] },
  { id := 3, params := #[2], term := .ret 2 }]

def sharedErrNode : LowerNode := returnNode (.ctorTag 1 [.reg 1, .erased])

def sharedErrCtx : LowerCtx :=
  returnContext (.ctorTag 1 [.reg 1, .erased]) (canonicalErrCode 0) sharedErrBlocks

theorem shared_error_checked : checkReturn sharedErrCtx sharedErrNode = true := by decide

theorem shared_error_simulation : NodeSimulation sharedErrCtx sharedErrNode :=
  checkReturn_sound _ _ shared_error_checked

/-- Symbolic execution of the emitted diamond, preserving arbitrary memory and host state. -/
theorem shared_error_runs (st : IRState) (env : CompileProofs.SvmMeta) :
    ∃ c, IRSegs sharedErrCtx.target
      ⟨sharedErrCtx.target.entry, 0, [], st, env⟩ c ∧
      c.Ret (if st.vregs 1 == 0 then Err.customBase else st.vregs 1) st.mem env := by
  apply error_run (blk := sharedErrBlocks[0]) rfl
  change checkError sharedErrCtx.target.entry [] sharedErrBlocks[0].term 1 = true
  decide

/-- Kernel-checked execution witnesses for both branches of the actual emitted diamond. -/
theorem shared_error_zero_runs (st : IRState) (env : CompileProofs.SvmMeta) :
    ∃ c, IRSegs sharedErrCtx.target
      ⟨sharedErrCtx.target.entry, 0, [], st.setVReg 1 0, env⟩ c ∧
      c.Ret Err.customBase st.mem env := by
  simpa using shared_error_runs (st.setVReg 1 0) env

theorem shared_error_seven_runs (st : IRState) (env : CompileProofs.SvmMeta) :
    ∃ c, IRSegs sharedErrCtx.target
      ⟨sharedErrCtx.target.entry, 0, [], st.setVReg 1 7, env⟩ c ∧
      c.Ret 7 st.mem env := by
  simpa using shared_error_runs (st.setVReg 1 7) env

/-- The equivalent equality branch must reverse the zero and nonzero destinations. -/
theorem shared_error_eq_checked : checkReturn
    (returnContext (.ctorTag 1 [.reg 1, .erased]) (canonicalErrCode 0)
      (sharedErrBlocks.set! 0 { id := 0, term := .brCmpImm .eq 1 0 2 #[] 1 #[] }))
    sharedErrNode = true := by decide

theorem direct_error_ne_checked : checkReturn
    (returnContext (.ctorTag 1 [.reg 1]) errZeroCode
      (errRegCtx.target.entry.blocks.set! 0
        { id := 0, term := .brCmpImm .ne 1 0 2 #[] 1 #[] }))
    errRegNode = true := by decide

/-- Reject malformed normalization paths even if one input would avoid the bad arm. -/
def sharedWithBlock (index : Nat) (b : Block) : LowerCtx :=
  returnContext (.ctorTag 1 [.reg 1, .erased]) (canonicalErrCode 0) (sharedErrBlocks.set! index b)

theorem shared_wrong_orientation_rejected : checkReturn
    (sharedWithBlock 0 { id := 0, term := .brCmpImm .eq 1 0 1 #[] 2 #[] }) sharedErrNode = false := by
  decide

theorem shared_wrong_fallback_rejected : checkReturn
    (sharedWithBlock 2 { id := 2, stmts := #[.constImm 3 0], term := .jmp 3 #[3] })
    sharedErrNode = false := by decide

theorem shared_wrong_argument_rejected : checkReturn
    (sharedWithBlock 1 { id := 1, term := .jmp 3 #[3] }) sharedErrNode = false := by decide

theorem shared_missing_argument_rejected : checkReturn
    (sharedWithBlock 1 { id := 1, term := .jmp 3 #[] }) sharedErrNode = false := by decide

theorem shared_wrong_parameter_rejected : checkReturn
    (sharedWithBlock 3 { id := 3, params := #[4], term := .ret 2 }) sharedErrNode = false := by decide

theorem shared_wrong_terminator_rejected : checkReturn
    (sharedWithBlock 3 { id := 3, params := #[2], term := .unreach }) sharedErrNode = false := by decide

/-- A helper-labelled location cannot be accepted as a standalone entry return, even at depth zero. -/
theorem helper_location_rejected : checkReturn
    { okCtx with target := { okCtx.target with helpers := #[
      { okCtx.target.entry with labelPrefix := "helper" }] } }
    { okNode with irLoc := ⟨some "helper", 0, 0⟩ } = false := by decide

theorem nonentry_function_rejected : checkReturn
    { okCtx with target := { okCtx.target with entry := { okCtx.target.entry with isEntry := false } } }
    okNode = false := by decide

/-- A constant pair exit uses its first field verbatim. In particular, zero stays success. -/
def pairConstCtx (code : UInt64) : LowerCtx :=
  returnContext (.ctorTag pairTag [.constScalar code, .erased])
    (.letBind 1 (.ctor pairTag [.lit (.uint64 code), .erased]) (.ret 1))
    #[{ id := 0, stmts := #[.constImm 0 code], term := .ret 0 }]

theorem pair_constant_success_checked : checkReturn (pairConstCtx 0)
    (returnNode (.ctorTag pairTag [.constScalar 0, .erased])) = true := by decide

theorem pair_constant_error_checked : checkReturn (pairConstCtx 7)
    (returnNode (.ctorTag pairTag [.constScalar 7, .erased])) = true := by decide

theorem pair_constant_normalized_zero_checked : checkReturn (pairConstCtx Err.customBase)
    (returnNode (.ctorTag pairTag [.constScalar Err.customBase, .erased])) = true := by decide

/-- The pair checker rejects another normalization of a successful zero. -/
theorem pair_success_renormalized_rejected : checkReturn
    (returnContext (.ctorTag pairTag [.constScalar 0, .erased]) (.ret 1)
      #[{ id := 0, stmts := #[.constImm 0 Err.customBase], term := .ret 0 }])
    (returnNode (.ctorTag pairTag [.constScalar 0, .erased])) = false := by decide

/-- Missing and nonscalar pair codes cannot masquerade as a successful entry result. -/
theorem pair_missing_code_rejected : checkReturn (pairConstCtx 0)
    (returnNode (.ctorTag pairTag [])) = false := by decide

theorem pair_erased_code_rejected : checkReturn (pairConstCtx 0)
    (returnNode (.ctorTag pairTag [.erased, .erased])) = false := by decide

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerReturn."

end LeanSVM.Compiler.LowerReturn
