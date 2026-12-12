/-
  LeanSVM.Compiler.LowerExtract
  Reify monomorphic LCNF (`monoExt`, then `baseExt`) as a checked `MonoProgram`.
-/
import Lean
import LeanSVM.Compiler.LowerSemantics
import LeanSVM.Verify.Hygiene
namespace LeanSVM.Compiler.LowerExtract
open Lean Lean.Compiler.LCNF LeanSVM.Compiler.LowerSource
/-- LCNF declaration for `n`, preferring `monoExt` and falling back to `baseExt`. -/
def lookupMonoDecl? (env : Environment) (n : Name) : Option (Decl .pure) :=
  match getDeclCore? env monoExt n with
  | some d => some d
  | none => getDeclCore? env baseExt n
/-- `monoExt` wins: a hit there is the lookup result for every `baseExt` outcome. -/
theorem witness_monoExt_precedence (env : Environment) (n : Name) (d1 : Decl .pure)
    (hMono : getDeclCore? env monoExt n = some d1) :
    ∀ baseResult, getDeclCore? env baseExt n = baseResult →
      lookupMonoDecl? env n = some d1 := by
  intro _baseResult _hBase
  unfold lookupMonoDecl?
  rw [hMono]
/-- Encoded source constructor tag and number of erased type parameters. -/
abbrev CtorLookup := Name → Option (Nat × Nat)
def ctorInfoFromEnv (env : Environment) : CtorLookup := fun n =>
  match env.find? n with
  | some (.ctorInfo ci) => some (if n == ``Prod.mk then pairTag else ordinaryCtorTag ci.cidx, ci.numParams)
  | _ => none
/-- Pair identity is independent of its ordinary constructor index (which is also zero). -/
theorem ctorInfo_pair (env : Environment) (ci : ConstructorVal)
    (h : env.find? ``Prod.mk = some (.ctorInfo ci)) :
    ctorInfoFromEnv env ``Prod.mk = some (pairTag, ci.numParams) := by
  simp [ctorInfoFromEnv, h]

/-- Every other constructor is disjoint from the pair tag, including constructors indexed 2. -/
theorem ctorInfo_nonpair (env : Environment) (fn : Name) (ci : ConstructorVal)
    (h : env.find? fn = some (.ctorInfo ci)) (hne : fn ≠ ``Prod.mk) :
    ctorInfoFromEnv env fn = some (ordinaryCtorTag ci.cidx, ci.numParams) ∧
      ordinaryCtorTag ci.cidx ≠ pairTag := by
  exact ⟨by simp [ctorInfoFromEnv, h, hne], ordinaryCtorTag_ne_pairTag _⟩

abbrev VMap := List (FVarId × Nat)
abbrev CSt := Nat × VMap
private def bindFv (st : CSt) (fv : FVarId) : Nat × CSt :=
  (st.1, (st.1 + 1, (fv, st.1) :: st.2))
private def bindAll (st : CSt) : List FVarId → List Nat × CSt
  | [] => ([], st)
  | fv :: fvs =>
    let (v, st') := bindFv st fv
    let (vs, st'') := bindAll st' fvs
    (v :: vs, st'')
private def varAt (m : VMap) (fv : FVarId) : Except String Nat :=
  match m.lookup fv with
  | some i => .ok i
  | none => .error "unbound variable"
private def lowerLit : LitValue → Except String MonoLit
  | .nat n => .ok (.nat n)
  | .uint8 v => .ok (.uint8 v)
  | .uint16 v => .ok (.uint16 v)
  | .uint32 v => .ok (.uint32 v)
  | .uint64 v => .ok (.uint64 v)
  | .usize _ => .error "usize literal is not a MonoLit"
  | .str _ => .error "string literal is not a MonoLit"
private def lowerAtom (m : VMap) : Arg .pure → Except String MonoAtom
  | .erased => .ok .erased
  | .type _ _ => .ok .erased
  | .fvar fv => return .var (← varAt m fv)
private def lowerRhs (ctorInfo? : CtorLookup) (m : VMap) : LetValue .pure → Except String MonoRhs
  | .lit v => return .atom (.lit (← lowerLit v))
  | .erased => .ok (.atom .erased)
  | .proj _ idx fv _ => return .proj idx (← varAt m fv)
  | .const fn _ args _ => do
    let monoArgs ← args.toList.mapM (lowerAtom m)
    match ctorInfo? fn with
    | some (cidx, numParams) => return .ctor cidx (monoArgs.drop numParams)
    | none => return .app fn monoArgs
  | .fvar fv args =>
    match args.toList with
    | [] => return .atom (.var (← varAt m fv))
    | _ => .error "dynamic free-variable application"
private def refsLet : LetValue .pure → List Name
  | .const n _ _ _ => [n]
  | .lit _ | .erased | .proj _ _ _ _ | .fvar _ _ => []
/-- Both syntax walks reject inputs deeper than this bound. -/
private def codeFuel : Nat := 4096
private def refsCode : Nat → Code .pure → Except String (List Name)
  | 0, _ => .error "reference traversal fuel exhausted"
  | fuel + 1, c =>
    match c with
    | .let decl k => return refsLet decl.value ++ (← refsCode fuel k)
    | .jp decl k | .fun decl k _ =>
      return (← refsCode fuel decl.value) ++ (← refsCode fuel k)
    | .cases cs => return (← cs.alts.toList.mapM fun a => refsCode fuel a.getCode).flatten
    | .jmp _ _ | .return _ | .unreach _ => .ok []
private def lowerAlts (ctorInfo? : CtorLookup)
    (lower : CSt → Code .pure → Except String MonoCode) (st : CSt) :
    List (Alt .pure) → Except String (List (Nat × List Nat × MonoCode) × Option MonoCode)
  | [] => .ok ([], none)
  | .default b :: rest => do
    let body ← lower st b
    let (alts, default?) ← lowerAlts ctorInfo? lower st rest
    if default?.isSome then throw "duplicate default alternative"
    else pure (alts, some body)
  | .alt ctorName params b _ :: rest => do
    let some (tag, _) := ctorInfo? ctorName
      | .error "unresolved constructor alternative"
    let (ps, stP) := bindAll st (params.toList.map (·.fvarId))
    let body ← lower stP b
    let (alts, default?) ← lowerAlts ctorInfo? lower st rest
    return ((tag, ps, body) :: alts, default?)
private def lowerCode (ctorInfo? : CtorLookup) : Nat → CSt → Code .pure → Except String MonoCode
  | 0, _, _ => .error "lowering fuel exhausted"
  | fuel + 1, st, c =>
    match c with
    | .return fv => return .ret (← varAt st.2 fv)
    | .unreach _ => .ok .unreach
    | .jmp fv args =>
      return .jmp (← varAt st.2 fv) (← args.toList.mapM (lowerAtom st.2))
    | .let decl k => do
      let (v, st') := bindFv st decl.fvarId
      return .letBind v (← lowerRhs ctorInfo? st.2 decl.value) (← lowerCode ctorInfo? fuel st' k)
    | .jp decl k => do
      let (j, stJ) := bindFv st decl.fvarId
      let pfs := decl.params.toList.map (·.fvarId)
      let (ps, stP) := bindAll (stJ.1, st.2) pfs
      return .jp j ps (← lowerCode ctorInfo? fuel stP decl.value)
        (← lowerCode ctorInfo? fuel (stP.1, stJ.2) k)
    | .fun _ _ _ => .error "local function is outside the mono source fragment"
    | .cases cs => do
      let (alts, default?) ← lowerAlts ctorInfo? (lowerCode ctorInfo? fuel) st cs.alts.toList
      return .cases (← varAt st.2 cs.discr) alts default?
private def lowerPayload (ctorInfo? : CtorLookup) (params : Array (Param .pure)) (c : Code .pure) :
    Except String (List MonoVar × MonoCode) :=
  let (ps, st) := bindAll (0, []) (params.toList.map (·.fvarId))
  match lowerCode ctorInfo? codeFuel st c with
  | .error msg => .error msg
  | .ok body => .ok (ps, body)
/-- Convert one `.code` declaration. An `.extern` body is rejected. -/
def toMonoDecl (ctorInfo? : CtorLookup) (src : Decl .pure) : Except String MonoDecl :=
  match src.value with
  | .extern _ => .error "extern body"
  | .code c =>
    match lowerPayload ctorInfo? src.params c with
    | .error msg => .error msg
    | .ok (ps, body) => .ok { name := src.name, params := ps, body := body }
private theorem toMonoDecl_name (ctorInfo? : CtorLookup) (src : Decl .pure) (d : MonoDecl)
    (h : toMonoDecl ctorInfo? src = .ok d) : d.name = src.name := by
  unfold toMonoDecl at h
  split at h
  · cases h
  · split at h
    · cases h
    · injection h with hEq
      rw [← hEq]
/-- `d` is the mono declaration produced from this LCNF declaration. -/
def declMatchesMono (env : Environment) (src : Decl .pure) (d : MonoDecl) : Prop :=
  src.name = d.name ∧ toMonoDecl (ctorInfoFromEnv env) src = .ok d
private theorem bound_of_ok (env : Environment) (n : Name) (src : Decl .pure)
    (d : MonoDecl) (hLook : lookupMonoDecl? env n = some src) (hEq : src.name = n)
    (hConv : toMonoDecl (ctorInfoFromEnv env) src = .ok d) :
    lookupMonoDecl? env d.name = some src ∧ declMatchesMono env src d := by
  have hName : d.name = src.name := toMonoDecl_name (ctorInfoFromEnv env) src d hConv
  refine ⟨?_, ⟨hName.symm, hConv⟩⟩
  rw [hName, hEq]
  exact hLook
private def closure (env : Environment) (stop : Name → Bool)
    (fuel : Nat) (stack seen acc : List Name) :
    Except String (List Name) :=
  match fuel with
  | 0 => if stack.isEmpty then .ok acc.reverse else .error "fuel exhausted"
  | fuel + 1 =>
    match stack with
    | [] => .ok acc.reverse
    | n :: rest =>
      if seen.contains n || stop n then closure env stop fuel rest seen acc
      else
        match lookupMonoDecl? env n with
        | none => closure env stop fuel rest (n :: seen) acc
        | some src =>
          match src.value with
          | .extern _ => closure env stop fuel rest (n :: seen) acc
          | .code body => do
            let refs ← refsCode codeFuel body
            closure env stop fuel (refs ++ rest) (n :: seen) (n :: acc)
private def materialize (env : Environment) : List Name → Except String (List MonoDecl)
  | [] => .ok []
  | n :: ns =>
    match lookupMonoDecl? env n with
    | none => .error "missing referenced declaration"
    | some src =>
      if src.name == n then
        match toMonoDecl (ctorInfoFromEnv env) src with
        | .error msg => .error msg
        | .ok mono =>
          match materialize env ns with
          | .error msg => .error msg
          | .ok ds => .ok (mono :: ds)
      else .error "declaration name mismatch"
private theorem materialize_spec (env : Environment) :
    ∀ (names : List Name) (out : List MonoDecl),
      materialize env names = .ok out →
      ∀ d ∈ out, ∃ src, lookupMonoDecl? env d.name = some src ∧
        declMatchesMono env src d := by
  intro names
  induction names with
  | nil =>
    intro out h d hd
    unfold materialize at h
    injection h with hEq
    subst hEq
    cases hd
  | cons n ns ih =>
    intro out h d hd
    unfold materialize at h
    split at h
    · cases h
    · rename_i src hLook
      split at h
      · rename_i hEq
        simp only [beq_iff_eq] at hEq
        split at h
        · cases h
        · rename_i mono hConv
          split at h
          · cases h
          · expose_names
            injection h with hOut
            subst hOut
            cases List.mem_cons.mp hd with
            | inl hdEq =>
              subst hdEq
              rcases bound_of_ok env n src d hLook hEq hConv with ⟨hL, hM⟩
              exact ⟨src, hL, hM⟩
            | inr hmem =>
              exact ih ds heq d hmem
      · cases h
/-- Default work budget for declaration closure extraction. -/
def defaultClosureBudget : Nat := 8192

/-- Entry plus transitively referenced local `.code` declarations.
    Missing entries, `.extern` entries, and programs `checkMonoProgram` rejects
    return `.error`. `fuel` bounds the walk (default `defaultClosureBudget`). -/
def extractMono (env : Environment) (entry : Name) (fuel : Nat := defaultClosureBudget) :
    Except String MonoProgram :=
  match lookupMonoDecl? env entry with
  | none => .error "missing declaration"
  | some src =>
    if src.name == entry then
      match src.value with
      | .extern _ => .error "extern entry"
      | .code _ =>
        match closure env (fun _ => false) fuel [entry] [] [] with
        | .error msg => .error msg
        | .ok names =>
          match materialize env names with
          | .error msg => .error msg
          | .ok decls =>
            if checkMonoProgram { entry := entry, decls := decls } = true then
              .ok { entry := entry, decls := decls }
            else .error "checkMonoProgram failed"
    else .error "entry name mismatch"
/-- Extracted `m` names `entry`, passes `checkMonoProgram`, and each declaration
    is `toMonoDecl` of the LCNF decl `lookupMonoDecl?` returns for that name. -/
def SourceBound (env : Environment) (entry : Name) (m : MonoProgram) : Prop :=
  m.entry = entry ∧ checkMonoProgram m = true ∧
    ∀ d ∈ m.decls, ∃ lcnfDecl, lookupMonoDecl? env d.name = some lcnfDecl ∧
      declMatchesMono env lcnfDecl d
theorem extractMono_bound (env : Environment) (entry : Name) (fuel : Nat)
    (m : MonoProgram) (h : extractMono env entry fuel = .ok m) :
    SourceBound env entry m := by
  unfold extractMono at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · expose_names
            split at h
            · rename_i hCheck
              injection h with hProg
              subst hProg
              refine ⟨rfl, hCheck, ?_⟩
              intro d hd
              exact materialize_spec env names ds heq_3 d hd
            · cases h
    · cases h
private def externBodyDecl : Decl .pure :=
  { name := `externBodyDecl, levelParams := [], type := .const ``Unit [],
    params := #[], value := .extern { entries := [ExternEntry.opaque] },
    inlineAttr? := none }
/-- Rejection witness: converting an `.extern` LCNF declaration fails. -/
theorem witness_extern_body_rejected (ctorInfo? : CtorLookup) :
    ∃ msg, toMonoDecl ctorInfo? externBodyDecl = .error msg := by
  refine ⟨"extern body", ?_⟩
  unfold toMonoDecl externBodyDecl
  rfl
/-- Rejection witness: a missing LCNF entry is rejected. -/
theorem witness_missing_decl_rejected (env : Environment) (entry : Name) (fuel : Nat)
    (hMiss : lookupMonoDecl? env entry = none) :
    ∃ msg, extractMono env entry fuel = .error msg := by
  unfold extractMono
  rw [hMiss]
  exact ⟨"missing declaration", rfl⟩
private def witnessCtorInfo : CtorLookup := fun n =>
  if n == ``Option.some then some (1, 1)
  else if n == `E.third then some (ordinaryCtorTag 2, 0)
  else none
/-- A return computes in the kernel, independently of constructor metadata. -/
theorem witness_lower_return_kernel (ctorInfo? : CtorLookup) :
    lowerCode ctorInfo? 1 (1, [(⟨`v⟩, 0)]) (.return ⟨`v⟩) = .ok (.ret 0) := rfl
private def ctorAndCasesCode : Code .pure :=
  .let {
    fvarId := ⟨`y⟩, binderName := `y, type := .const ``Nat [],
    value := .const ``Option.some [] #[.erased, .fvar ⟨`x⟩] }
    (.cases (.mk `E (.const ``Nat []) ⟨`x⟩
      #[.alt `E.third #[] (.return ⟨`y⟩), .default (.return ⟨`x⟩)]))
/-- Constructor parameters are stripped and sparse alternatives retain their constructor tags. -/
theorem witness_lower_ctor_and_cases_kernel :
    lowerCode witnessCtorInfo 3 (1, [(⟨`x⟩, 0)]) ctorAndCasesCode =
      .ok (.letBind 1 (.ctor 1 [.var 0])
        (.cases 0 [(ordinaryCtorTag 2, [], .ret 1)] (some (.ret 0)))) := rfl
/-- Unknown alternative names fail rather than acquiring a fabricated tag. -/
theorem witness_unknown_ctor_rejected_kernel :
    lowerCode (fun _ => none) 2 (1, [(⟨`x⟩, 0)])
      (.cases (.mk `E (.const ``Nat []) ⟨`x⟩
        #[.alt `E.unknown #[] (.return ⟨`x⟩)])) =
      .error "unresolved constructor alternative" := rfl
/-- Ordinary constants retain all arguments for application and primitive handling. -/
theorem witness_non_ctor_app_kernel :
    lowerRhs witnessCtorInfo [(⟨`x⟩, 0)]
      (.const ``Nat.add [] #[.erased, .fvar ⟨`x⟩]) =
      .ok (.app ``Nat.add [.erased, .var 0]) := rfl
/-- Exhaustion is explicit for both total syntax traversals. -/
theorem witness_code_fuel_rejected_kernel :
    refsCode 0 (.return ⟨`v⟩) = .error "reference traversal fuel exhausted" ∧
      lowerCode witnessCtorInfo 0 (1, [(⟨`v⟩, 0)]) (.return ⟨`v⟩) =
        .error "lowering fuel exhausted" := ⟨rfl, rfl⟩

private def entryCtorInfo : CtorLookup := fun fn =>
  if fn == ``Prod.mk then some (pairTag, 2)
  else if fn == ``LeanSVM.SvmStep.ok then some (0, 1)
  else if fn == ``LeanSVM.SvmStep.err then some (1, 1)
  else none

/-- The same zero-indexed LCNF constructors extract to distinct source identities.
    Type parameters are dropped, while the exit code and state operands stay in order. -/
theorem witness_pair_identity :
    lowerRhs entryCtorInfo [(⟨`code⟩, 0), (⟨`state⟩, 1)]
      (.const ``Prod.mk [] #[.erased, .erased, .fvar ⟨`code⟩, .fvar ⟨`state⟩]) =
        .ok (.ctor pairTag [.var 0, .var 1]) ∧
    lowerRhs entryCtorInfo [(⟨`code⟩, 0), (⟨`state⟩, 1)]
      (.const ``LeanSVM.SvmStep.ok [] #[.erased, .fvar ⟨`code⟩, .fvar ⟨`state⟩]) =
        .ok (.ctor 0 [.var 0, .var 1]) ∧
    lowerRhs entryCtorInfo [(⟨`code⟩, 0), (⟨`state⟩, 1)]
      (.const ``LeanSVM.SvmStep.err [] #[.erased, .fvar ⟨`code⟩, .fvar ⟨`state⟩]) =
        .ok (.ctor 1 [.var 0, .var 1]) := ⟨rfl, rfl, rfl⟩

/-- Pair case alternatives use exactly the same tag as pair construction. -/
theorem witness_pair_alternative :
    lowerCode entryCtorInfo 2 (1, [(⟨`pair⟩, 0)])
      (.cases (.mk ``Prod (.const ``Nat []) ⟨`pair⟩
        #[.alt ``Prod.mk #[] (.return ⟨`pair⟩)])) =
      .ok (.cases 0 [(pairTag, [], .ret 0)] none) := rfl

/-- Supported syscall boundary: symbol, runtime arity, and whether it returns a scalar. -/
def syscallModel? (fn : Name) : Option (String × Nat × Bool) :=
  if fn == `LeanSVM.sysLog64 then some ("sol_log_64_", 5, false)
  else if fn == `LeanSVM.sysLogComputeUnits then some ("sol_log_compute_units_", 0, false)
  else if fn == `LeanSVM.sysMemcpy then some ("sol_memcpy_", 3, false)
  else if fn == `LeanSVM.sysMemset then some ("sol_memset_", 3, false)
  else if fn == `LeanSVM.sysMemcmp then some ("sol_memcmp_", 4, false)
  else if fn == `LeanSVM.sysSha256 then some ("sol_sha256", 3, true)
  else if fn == `LeanSVM.sysKeccak256 then some ("sol_keccak256", 3, true)
  else if fn == `LeanSVM.sysBlake3 then some ("sol_blake3", 3, true)
  else if fn == `LeanSVM.sysGetClock then some ("sol_get_clock_sysvar", 1, true)
  else if fn == `LeanSVM.sysGetRent then some ("sol_get_rent_sysvar", 1, true)
  else if fn == `LeanSVM.sysSetReturnData then some ("sol_set_return_data", 2, false)
  else if fn == `LeanSVM.sysGetReturnData then some ("sol_get_return_data", 3, true)
  else if fn == `LeanSVM.sysInvokeSignedC then some ("sol_invoke_signed_c", 5, true)
  else if fn == `LeanSVM.sysTryFindProgramAddress then some ("sol_try_find_program_address", 5, true)
  else none

/-- Implementations of modeled primitives must not enter the source declaration closure. -/
def modeledPrimitive (fn : Name) : Bool :=
  fn == `LeanSVM.rawStackAlloc ||
  (LowerSemantics.loadOps.lookup fn).isSome ||
  (LowerSemantics.storeOps.lookup fn).isSome ||
  (LowerSemantics.scalarBinOps.lookup fn).isSome ||
  (LowerSemantics.scalarUnOps.lookup fn).isSome ||
  (syscallModel? fn).isSome

/-- Expand a syscall into its scalar host action and erased `SvmStep.ok` layout.
    The temporary shadows the destination only inside the immediately following constructor.
    All original variable IDs, including the destination in `body`, are preserved. -/
def syscallBinding (dst : MonoVar) (rhs : MonoRhs) (body : MonoCode) : Except String MonoCode := do
  match rhs with
  | .app fn args =>
    match syscallModel? fn with
    | none => return .letBind dst rhs body
    | some (sym, arity, scalar) =>
      if args.length != arity + 1 then throw "syscall requires runtime arguments and state"
      return .letBind dst (.externCall sym (args.take arity))
        (.letBind dst (.ctor 0 [if scalar then .var dst else .erased, .erased]) body)
  | _ => return .letBind dst rhs body

/-- Total syntax translation, rejecting exhaustion instead of truncating source code. -/
def translateForLower : Nat → MonoCode → Except String MonoCode
  | 0, _ => .error "production extraction fuel exhausted"
  | fuel + 1, code => do
    match code with
    | .letBind v rhs body => syscallBinding v rhs (← translateForLower fuel body)
    | .cases v alts dflt =>
      let alts ← alts.mapM fun (tag, ps, body) => do
        return (tag, ps, ← translateForLower fuel body)
      let dflt ← dflt.mapM (translateForLower fuel)
      return .cases v alts dflt
    | .jp j ps jb body => return .jp j ps (← translateForLower fuel jb) (← translateForLower fuel body)
    | .jmp j args => return .jmp j args
    | .ret v => return .ret v
    | .unreach => return .unreach

/-- Normalize only a verified trailing state token at the production entrypoint. -/
def normalizeForLower (entry : Name) (src : Decl .pure) (raw : MonoDecl) : Except String MonoDecl := do
  let body ← translateForLower codeFuel raw.body
  if raw.name == entry then
    match raw.params with
    | [0] => return { raw with body }
    | [0, 1] =>
      if src.params[1]?.any (fun p => p.type == .const `LeanSVM.SvmState []) then
        return { raw with params := [0], body := .letBind 1 (.atom .erased) body }
      else throw "entry trailing parameter is not SvmState"
    | _ => throw "unsupported production entry parameters"
  else return { raw with body }

/-- Binding includes the actual LCNF conversion, normalization, and primitive boundary. -/
def ForLowerDeclBound (env : Environment) (entry : Name) (d : MonoDecl) : Prop :=
  ∃ src raw, lookupMonoDecl? env d.name = some src ∧
    toMonoDecl (ctorInfoFromEnv env) src = .ok raw ∧
    normalizeForLower entry src raw = .ok d ∧ modeledPrimitive d.name = false

private def materializeForLower (env : Environment) (entry : Name) :
    List Name → Except String (List MonoDecl)
  | [] => .ok []
  | n :: ns =>
    if modeledPrimitive n then .error "primitive in declaration closure"
    else match lookupMonoDecl? env n with
    | none => .error "missing production declaration"
    | some src =>
      match toMonoDecl (ctorInfoFromEnv env) src with
      | .error msg => .error msg
      | .ok raw =>
        match normalizeForLower entry src raw with
        | .error msg => .error msg
        | .ok d =>
          if d.name == n then
            match materializeForLower env entry ns with
            | .error msg => .error msg
            | .ok rest => .ok (d :: rest)
          else .error "production declaration name mismatch"

private theorem materializeForLower_bound (env : Environment) (entry : Name) :
    ∀ names ds, materializeForLower env entry names = .ok ds →
      ∀ d ∈ ds, ForLowerDeclBound env entry d := by
  intro names
  induction names with
  | nil =>
    intro ds h d hd
    cases h
    cases hd
  | cons n ns ih =>
    intro ds h d hd
    unfold materializeForLower at h
    split at h
    · cases h
    · rename_i hprim
      split at h
      · cases h
      · rename_i src hl
        split at h
        · cases h
        · rename_i raw hc
          split at h
          · cases h
          · rename_i out hn
            split at h
            · rename_i he
              have heq : out.name = n := by simpa using he
              split at h
              · cases h
              · rename_i rest hr
                cases h
                rcases List.mem_cons.mp hd with hd | hd
                · subst d
                  exact ⟨src, raw, heq ▸ hl, hc, hn, heq ▸ Bool.eq_false_iff.mpr hprim⟩
                · exact ih rest hr d hd
            · cases h

/-- Discover the production closure without converting declarations. -/
def extractClosure (env : Environment) (entry : Name) (budget : Nat := defaultClosureBudget) :
    Except String (List Name) := closure env modeledPrimitive budget [entry] [] []

/-- Production extraction stops at modeled primitives, retains ordinary helpers, and erases
    the verified entry state parameter without renumbering its source variables.
    Rodata construction is currently unsupported, so this fragment has no source tables. -/
def extractForLower (env : Environment) (entry : Name) :
    Except String (MonoProgram × LowerSemantics.MonoRodata) :=
  if modeledPrimitive entry then .error "primitive entry"
  else match closure env modeledPrimitive defaultClosureBudget [entry] [] [] with
  | .error msg => .error msg
  | .ok names =>
    match materializeForLower env entry names with
    | .error msg => .error msg
    | .ok ds =>
      if checkMonoProgram ⟨entry, ds⟩ then .ok (⟨entry, ds⟩, [])
      else .error "production source check failed"

/-- The bound names the rewritten declarations and excludes modeled primitive implementations. -/
theorem extractForLower_bound (env : Environment) (entry : Name)
    (m : MonoProgram) (ro : LowerSemantics.MonoRodata)
    (h : extractForLower env entry = .ok (m, ro)) :
    m.entry = entry ∧ checkMonoProgram m = true ∧ ro = [] ∧
      ∀ d ∈ m.decls, ForLowerDeclBound env entry d := by
  unfold extractForLower at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i names hc
      split at h
      · cases h
      · rename_i ds hm
        split at h
        · rename_i hcheck
          cases h
          exact ⟨rfl, hcheck, rfl, materializeForLower_bound env entry names ds hm⟩
        · cases h

/-- Both extraction entrypoints share the larger closure budget. -/
theorem witness_default_closure_budget :
    defaultClosureBudget = 8192 ∧ 256 < defaultClosureBudget := by
  exact ⟨rfl, by decide⟩

/-- Allocation uses the existing stack primitive semantics and retains its original binding. -/
theorem witness_stack_alloc_binding (dst : MonoVar) (size state : MonoAtom) (body : MonoCode) :
    modeledPrimitive `LeanSVM.rawStackAlloc = true ∧
      syscallBinding dst (.app `LeanSVM.rawStackAlloc [size, state]) body =
        .ok (.letBind dst (.app `LeanSVM.rawStackAlloc [size, state]) body) := by
  exact ⟨rfl, rfl⟩

/-- CPI and PDA search stop closure expansion at their scalar syscall boundary. -/
theorem witness_descriptor_syscall_models :
    syscallModel? `LeanSVM.sysInvokeSignedC = some ("sol_invoke_signed_c", 5, true) ∧
      syscallModel? `LeanSVM.sysTryFindProgramAddress =
        some ("sol_try_find_program_address", 5, true) ∧
      modeledPrimitive `LeanSVM.sysInvokeSignedC = true ∧
      modeledPrimitive `LeanSVM.sysTryFindProgramAddress = true := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Modeled implementations are excluded even when their LCNF declarations are available. -/
theorem witness_primitive_closure_stops (env : Environment) (fn : Name)
    (h : modeledPrimitive fn = true) :
    closure env modeledPrimitive 1 [fn] [] [] = .ok [] := by
  simp [closure, h]

/-- CPI forwards all five runtime operands, erases state, and wraps the scalar result. -/
theorem witness_invoke_signed_binding (dst : MonoVar) (a b c d e state : MonoAtom)
    (body : MonoCode) :
    syscallBinding dst (.app `LeanSVM.sysInvokeSignedC [a, b, c, d, e, state]) body =
      .ok (.letBind dst (.externCall "sol_invoke_signed_c" [a, b, c, d, e])
        (.letBind dst (.ctor 0 [.var dst, .erased]) body)) := rfl

/-- PDA search preserves the seed, program, address and bump operands in ABI order. -/
theorem witness_try_find_address_binding (dst : MonoVar) (a b c d e state : MonoAtom)
    (body : MonoCode) :
    syscallBinding dst (.app `LeanSVM.sysTryFindProgramAddress [a, b, c, d, e, state]) body =
      .ok (.letBind dst (.externCall "sol_try_find_program_address" [a, b, c, d, e])
        (.letBind dst (.ctor 0 [.var dst, .erased]) body)) := rfl

/-- Missing runtime operands are rejected for both descriptor syscalls. -/
theorem witness_descriptor_syscall_arity_rejected (dst : MonoVar) (body : MonoCode) :
    syscallBinding dst (.app `LeanSVM.sysInvokeSignedC []) body =
      .error "syscall requires runtime arguments and state" ∧
    syscallBinding dst (.app `LeanSVM.sysTryFindProgramAddress []) body =
      .error "syscall requires runtime arguments and state" := by
  exact ⟨rfl, rfl⟩

end LeanSVM.Compiler.LowerExtract
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerExtract."
