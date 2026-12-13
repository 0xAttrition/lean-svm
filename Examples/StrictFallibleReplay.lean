import LeanSVM.Compiler.LowerTrace
import LeanSVM.Compiler.LowerABIEndToEnd

namespace Examples.StrictFallibleReplay

open LeanSVM LeanSVM.Compiler LowerSource LowerCertificate LowerABIEndToEnd

/-- EvilMatcher's wrapper/helper shape over account and instruction pointers supplied in the input.
    The fixture header holds account count, account data pointer and instruction-data pointer. -/
@[noinline] def handleEvil (input : Ptr) : SolanaM Unit := do
  let n ← rawLoadU64 input
  let d ← rawLoadU64 (input + 8)
  let ix ← rawLoadU64 (input + 16)
  SolanaM.require (n != 0) Err.invalidInstructionData
  let attackMode ← rawLoadU64 (d + 48)
  let reqSeq ← rawLoadU64 (ix + 24)
  let maxQty ← rawLoadU64 (ix + 48)
  let markP ← rawLoadU64 (ix + 64)
  if attackMode == 0 then
    rawStoreU32 d 0x5445524D
    rawStoreU32 (d + 4) 0
    rawStoreU64 (d + 8) reqSeq
    rawStoreU64 (d + 16) markP
    rawStoreU64 (d + 24) (maxQty + 1)
  else if attackMode == 2 then
    rawStoreU32 d 0x5445524D
    rawStoreU32 (d + 4) 7
    rawStoreU64 (d + 8) reqSeq
    rawStoreU64 (d + 16) markP
    rawStoreU64 (d + 24) maxQty
  else
    SolanaM.fail 123

def evilEntry (input : Ptr) : SolanaM Unit := handleEvil (input + 8)

@[noinline] def packedHelper (a b c d e f : UInt64) : UInt64 := a + b + c + d + e + f

def packedEntry (input : Ptr) : SolanaM Unit := fun s =>
  rawStoreU64 input (packedHelper (input + 8) input input input input input) s

/-- Six scalar inputs plus a hidden result slot exercise the combined packed, tagged ABI. -/
@[noinline] def packedFallibleHelper (a b c d e f : UInt64) : SolanaM UInt64 := fun s =>
  if a == 0 then .err 123 s else .ok (a + b + c + d + e + f) s

def packedFallibleEntry (input : Ptr) : SolanaM Unit := fun s =>
  match packedFallibleHelper (input + 8) input input input input input s with
  | .ok value t => rawStoreU64 input value t
  | .err e t => .err e t

/-- No arithmetic prefix separates the source entry nodes from the helper call location. -/
def directEvilEntry (input : Ptr) : SolanaM Unit := handleEvil input

/-- Every packed position refers to the same source register. -/
def duplicatePackedEntry (input : Ptr) : SolanaM Unit := fun s =>
  rawStoreU64 input (packedHelper input input input input input input) s

@[noinline] def zeroArgFallibleHelper : SolanaM UInt64 := do
  let value ← rawLoadU64 8
  if value == 0 then SolanaM.fail 123 else pure value

def zeroArgFallibleEntry (input : Ptr) : SolanaM Unit := fun s =>
  match zeroArgFallibleHelper s with
  | .ok value t => rawStoreU64 input value t
  | .err e t => .err e t

@[noinline] def packedBoolHelper (a b c d e f : UInt64) : Bool := a + b + c == d + e + f

/-- A scalar zero-test immediately after a packed call is ordinary source control flow. -/
def packedBoolEntry (input : Ptr) : SolanaM Unit := fun s =>
  if packedBoolHelper input input input input input input then
    rawStoreU64 input 7 s
  else
    rawStoreU64 input 9 s

open Lean Elab Term in
elab "strict_fallible_fixture" n:ident : term => do
  let env ← getEnv
  let name ← realizeGlobalConstNoOverloadWithInfo n
  let p ← match lowerEntrypoint env name with
    | .ok p => pure p
    | .error msg => throwError "production lowering: {msg}"
  let (m, ro) ← match LowerExtract.extractForLower env name with
    | .ok pair => pure pair
    | .error msg => throwError "production extraction: {msg}"
  match LowerTrace.emitRaw name p m ro with
  | .ok ev => return toExpr (p, ev)
  | .error msg => throwError "production replay: {msg}"

def evilResult : Program × LowerEvidence := strict_fallible_fixture evilEntry
def packedResult : Program × LowerEvidence := strict_fallible_fixture packedEntry

def packedFallibleResult : Program × LowerEvidence := strict_fallible_fixture packedFallibleEntry

def directEvilResult : Program × LowerEvidence := strict_fallible_fixture directEvilEntry
def duplicatePackedResult : Program × LowerEvidence := strict_fallible_fixture duplicatePackedEntry
def zeroArgFallibleResult : Program × LowerEvidence := strict_fallible_fixture zeroArgFallibleEntry
def packedBoolResult : Program × LowerEvidence := strict_fallible_fixture packedBoolEntry

theorem direct_evil_accepted :
    validateLowerProgramABI directEvilResult.2.monoProg directEvilResult.2.rodata
      directEvilResult.1 directEvilResult.2.lowerCert = true := by decide +kernel

theorem duplicate_packed_accepted :
    validateLowerProgramABI duplicatePackedResult.2.monoProg duplicatePackedResult.2.rodata
      duplicatePackedResult.1 duplicatePackedResult.2.lowerCert = true := by decide +kernel

theorem zero_arg_fallible_accepted :
    validateLowerProgramABI zeroArgFallibleResult.2.monoProg zeroArgFallibleResult.2.rodata
      zeroArgFallibleResult.1 zeroArgFallibleResult.2.lowerCert = true := by decide +kernel

theorem packed_bool_accepted :
    validateLowerProgramABI packedBoolResult.2.monoProg packedBoolResult.2.rodata
      packedBoolResult.1 packedBoolResult.2.lowerCert = true := by decide +kernel

/-- Guard against a fixture silently losing either the packed call or its immediate zero-test. -/
theorem packed_bool_shape :
    packedBoolResult.2.lowerCert.nodes.toList.any (fun n =>
      n.rule == .argPack && n.succs.length == 2 &&
        match LowerHelperABI.callSyntax?
            ⟨packedBoolResult.2.monoProg, packedBoolResult.2.rodata,
              packedBoolResult.1, packedBoolResult.2.lowerCert⟩ n with
        | some call => match call.dst, packedBoolResult.1.entry.blocks[0]?.map (·.term) with
          | some dst, some (LeanSVM.Compiler.Term.brCmpImm .eq tag 0 _ _ _ _) => dst == tag
          | _, _ => false
        | none => false) = true := by decide +kernel

theorem zero_arg_fallible_shape :
    zeroArgFallibleResult.2.lowerCert.nodes.toList.any (fun n =>
      n.rule == .helperCall && n.succs.length == 3) = true := by decide +kernel

theorem packed_fallible_accepted :
    validateLowerProgramABI packedFallibleResult.2.monoProg packedFallibleResult.2.rodata
      packedFallibleResult.1 packedFallibleResult.2.lowerCert = true := by decide +kernel

theorem packed_fallible_rules :
    packedFallibleResult.2.lowerCert.nodes.toList.any (fun n =>
      n.rule == .argPack && n.succs.length == 3) = true ∧
      packedFallibleResult.2.lowerCert.nodes.toList.any (fun n => n.rule == .fallibleRet) = true := by decide +kernel

theorem evil_accepted :
    validateLowerProgramABI evilResult.2.monoProg evilResult.2.rodata
      evilResult.1 evilResult.2.lowerCert = true := by decide +kernel

theorem packed_accepted :
    validateLowerProgramABI packedResult.2.monoProg packedResult.2.rodata
      packedResult.1 packedResult.2.lowerCert = true := by decide +kernel

/-- The helper call has independent success and error resumes and both return tags. -/
theorem evil_rules :
    evilResult.2.lowerCert.nodes.toList.any (fun n => n.rule == .helperCall && n.succs.length == 3) = true ∧
      evilResult.2.lowerCert.nodes.toList.any (fun n => n.rule == .fallibleRet &&
        match n.srcCode with
        | .ret v => match n.varMap.lookup? v with
          | some (.ctorTag 0 _) => true
          | _ => false
        | _ => false) = true ∧
      evilResult.2.lowerCert.nodes.toList.any (fun n => n.rule == .fallibleRet &&
        match n.srcCode with
        | .ret v => match n.varMap.lookup? v with
          | some (.ctorTag 1 _) => true
          | _ => false
        | _ => false) = true := by decide +kernel

theorem packed_rules :
    packedResult.2.lowerCert.nodes.toList.any (fun n => n.rule == .argPack) = true := by decide +kernel

/-- Change only a helper's returned error tag, preserving its stored payload. -/
def wrongErrorTag : Program :=
  { evilResult.1 with helpers := (evilResult.1.helpers.toList.map fun f =>
      { f with blocks := (f.blocks.toList.map fun b =>
          { b with stmts := (b.stmts.toList.map fun stmt => match stmt with
              | .constImm r 1 =>
                if b.term == .ret r then .constImm r 2 else stmt
              | other => other).toArray }).toArray }).toArray }

/-- Move the caller's error reload away from the two-word result slot. -/
def wrongResultSlot : Program :=
  { evilResult.1 with entry.blocks := (evilResult.1.entry.blocks.toList.map fun b =>
      { b with stmts := (b.stmts.toList.map fun stmt => match stmt with
          | .loadStack .b8 r off => .loadStack .b8 r (Int16.ofInt (off.toInt - 8))
          | other => other).toArray }).toArray }

/-- Move a packed scalar word while keeping its value and the helper unchanged. -/
def wrongPackedSlot : Program :=
  { packedResult.1 with entry.blocks := (packedResult.1.entry.blocks.toList.map fun b =>
      { b with stmts := (b.stmts.toList.map fun stmt => match stmt with
          | .storeStack .b8 off r => .storeStack .b8 (Int16.ofInt (off.toInt - 8)) r
          | other => other).toArray }).toArray }

theorem error_tag_rejected :
    validateLowerProgramABI evilResult.2.monoProg evilResult.2.rodata
      wrongErrorTag evilResult.2.lowerCert = false := by decide +kernel

theorem result_slot_rejected :
    validateLowerProgramABI evilResult.2.monoProg evilResult.2.rodata
      wrongResultSlot evilResult.2.lowerCert = false := by decide +kernel

theorem packed_slot_rejected :
    validateLowerProgramABI packedResult.2.monoProg packedResult.2.rodata
      wrongPackedSlot packedResult.2.lowerCert = false := by decide +kernel

end Examples.StrictFallibleReplay

#eval LeanSVM.Verify.Hygiene.auditNamespace "Examples.StrictFallibleReplay."
