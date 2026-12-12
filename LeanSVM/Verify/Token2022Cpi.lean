import LeanSVM.Verify.ChainExt
import LeanSVM.Verify.Token2022Specs
import LeanSVM.Verify.SplTransferAuto

/-!
An additive Token-2022 collateral execution model. Initialization uses two account infos.
Transfers use four infos, distinct non-native 165-byte source/destination accounts, and
owner or delegate authority with effective CPI signer privileges, including a PDA source
also supplied as the authority. Unsupported operations and noncanonical layouts fail.

Mint validation executes the SDK collateral guard in KYC mode on pinned input slots.
Snapshot patches keep the execution model executable and make its alias-safe data-only
frame independent of any well-formedness assumptions supplied by a theorem's caller.
-/

namespace LeanSVM.Verify

open LeanSVM

abbrev isToken2022Inv (mem : UInt64 → UInt8) (inv : CpiInvocation) : Prop :=
  isProgInv splToken2022ProgId mem inv

def isToken2022InvB (mem : UInt64 → UInt8) (inv : CpiInvocation) : Bool :=
  memReadU64 mem inv.progKeyPtr == splToken2022ProgId.w0 &&
  memReadU64 mem (inv.progKeyPtr + 8) == splToken2022ProgId.w1 &&
  memReadU64 mem (inv.progKeyPtr + 16) == splToken2022ProgId.w2 &&
  memReadU64 mem (inv.progKeyPtr + 24) == splToken2022ProgId.w3

theorem isToken2022InvB_iff (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    isToken2022InvB mem inv = true ↔ isToken2022Inv mem inv := by
  simp [isToken2022InvB, isToken2022Inv, isProgInv, and_assoc]

namespace Token2022Cpi

/-- A snapshot replacement of a bounded byte interval. -/
structure Patch where
  base : UInt64
  size : Nat
  bytes : UInt64 → UInt8

def applyPatches (mem : UInt64 → UInt8) : List Patch → UInt64 → UInt8
  | [], x => mem x
  | p :: ps, x =>
    if p.base.toNat ≤ x.toNat ∧ x.toNat < p.base.toNat + p.size then p.bytes x
    else applyPatches mem ps x

/-- Half-open interval separation in unbounded arithmetic. -/
def apart (a : UInt64) (n : Nat) (b : UInt64) (m : Nat) : Prop :=
  a.toNat + n ≤ b.toNat ∨ b.toNat + m ≤ a.toNat

instance (a b : UInt64) (n m : Nat) : Decidable (apart a n b m) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- All metadata stays immutable, including metadata aliased by another info.
    A read-only or foreign data alias also prevents the write. -/
def protects (mem : UInt64 → UInt8) (inv : CpiInvocation) (p : Patch)
    (i : CpiAccountInfo) : Bool :=
  decide (apart p.base p.size i.lamportsPtr 16) &&
  decide (apart p.base p.size (i.infoPtr + 16) 8) &&
  decide (apart p.base p.size i.ownerPtr 32) &&
  decide (apart p.base p.size i.keyPtr 32) &&
  decide (apart p.base p.size (i.lamportsPtr + 8) 8) &&
  ((cpiMetaAllowsWrite mem inv i && memEq32 mem i.ownerPtr inv.progKeyPtr) ||
    decide (apart p.base p.size i.dataPtr i.dataLen.toNat))

def safePatch (mem : UInt64 → UInt8) (inv : CpiInvocation) (p : Patch) : Bool :=
  decide (ACC_MEM_LO.toNat ≤ p.base.toNat ∧ p.base.toNat + p.size < 2 ^ 64) &&
  inv.infos.any (fun i =>
    cpiMetaAllowsWrite mem inv i && memEq32 mem i.ownerPtr inv.progKeyPtr &&
    decide (i.dataPtr.toNat ≤ p.base.toNat ∧
      p.base.toNat + p.size ≤ i.dataPtr.toNat + i.dataLen.toNat)) &&
  inv.infos.all (protects mem inv p)

def finish (mem : UInt64 → UInt8) (inv : CpiInvocation) (ps : List Patch) :
    UInt64 × (UInt64 → UInt8) :=
  if ps.all (safePatch mem inv) then (0, applyPatches mem ps) else (1, mem)

theorem applyPatches_frame (mem : UInt64 → UInt8) (ps : List Patch) (x : UInt64)
    (h : ∀ p ∈ ps, ¬ inSpanNat p.base p.size x) : applyPatches mem ps x = mem x := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [applyPatches, show ¬ (p.base.toNat ≤ x.toNat ∧
      x.toNat < p.base.toNat + p.size) from h p List.mem_cons_self, ↓reduceIte]
    exact ih (fun q hq => h q (List.mem_cons_of_mem p hq))

theorem apart_excludes {a b x : UInt64} {n m : Nat}
    (h : apart a n b m) (hx : inSpanNat b m x) : ¬ inSpanNat a n x := by
  unfold apart at h
  unfold inSpanNat at hx ⊢
  omega

theorem read_congr {m n : UInt64 → UInt8} {p : UInt64}
    (h : ∀ k : UInt64, k.toNat < 8 → m (p + k) = n (p + k)) :
    memReadU64 m p = memReadU64 n p := by
  unfold memReadU64 memReadU32
  have h0 : m p = n p := by simpa only [u64_add_0] using h 0 (by decide)
  rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide)]
  rw [u64_add_assoc p 4 1, u64_add_assoc p 4 2, u64_add_assoc p 4 3]
  change _ ||| ((n (p + 4)).toUInt32 ||| ((m (p + 5)).toUInt32 <<< 8) |||
    ((m (p + 6)).toUInt32 <<< 16) ||| ((m (p + 7)).toUInt32 <<< 24)).toUInt64 <<< 32 = _
  rw [h 5 (by decide), h 6 (by decide), h 7 (by decide)]
  rfl

/-- Stronger data-only frame, independent of the calling program. -/
theorem finish_frame {mem mem' : UInt64 → UInt8} {inv : CpiInvocation} {ps : List Patch}
    (hok : finish mem inv ps = (0, mem')) :
    (∀ x, (∀ i ∈ inv.infos, cpiMetaAllowsWrite mem inv i = true →
      memEq32 mem i.ownerPtr inv.progKeyPtr = true →
      ¬ inSpanNat i.dataPtr (i.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) x) →
      mem' x = mem x) ∧
    (∀ i ∈ inv.infos, ∀ k : UInt64, k.toNat < 8 →
      mem' (i.lamportsPtr + k) = mem (i.lamportsPtr + k)) ∧
    (∀ x, x.toNat < ACC_MEM_LO.toNat → mem' x = mem x) := by
  unfold finish at hok
  split at hok
  next hs =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj hok
    have safe : ∀ p ∈ ps, safePatch mem inv p = true := by
      simpa only [List.all_eq_true] using hs
    refine ⟨?_, ?_, ?_⟩
    · intro x hout
      apply applyPatches_frame
      intro p hp hin
      have sp := safe p hp
      simp only [safePatch, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at sp
      obtain ⟨i, hi, ⟨hw, ho⟩, hb⟩ := sp.1.2
      apply hout i hi hw ho
      unfold inSpanNat at hin ⊢
      omega
    · intro i hi k hk
      apply applyPatches_frame
      intro p hp
      have sp := safe p hp
      have prot : protects mem inv p i = true :=
        (List.all_eq_true.mp (Bool.and_eq_true_iff.mp sp).2) i hi
      have hd : apart p.base p.size i.lamportsPtr 16 := by
        simp only [protects, Bool.and_eq_true, decide_eq_true_eq] at prot
        exact prot.1.1.1.1.1
      have sp := safe p hp
      simp only [safePatch, Bool.and_eq_true, decide_eq_true_eq] at sp
      have bound := UInt64.toNat_lt i.lamportsPtr
      have low : ACC_MEM_LO.toNat = 0x400000000 := rfl
      unfold apart at hd
      unfold inSpanNat
      rw [UInt64.toNat_add]
      change ¬ (p.base.toNat ≤ (i.lamportsPtr.toNat + k.toNat) % 18446744073709551616 ∧ _)
      omega
    · intro x hx
      apply applyPatches_frame
      intro p hp hin
      have sp := safe p hp
      simp only [safePatch, Bool.and_eq_true, decide_eq_true_eq] at sp
      unfold inSpanNat at hin
      omega
  next => cases hok

/-- A successful patch plan preserves every account's owner, key and serialized data length. -/
def MetadataPreserved (mem mem' : UInt64 → UInt8) (inv : CpiInvocation) : Prop :=
  ∀ i ∈ inv.infos, memEqRange mem' mem i.ownerPtr 32 ∧
    memEqRange mem' mem i.keyPtr 32 ∧ memEqRange mem' mem (i.lamportsPtr + 8) 8

theorem patches_metadata {mem : UInt64 → UInt8} {inv : CpiInvocation} {ps : List Patch}
    (safe : ps.all (safePatch mem inv) = true) :
    MetadataPreserved mem (applyPatches mem ps) inv := by
  intro i hi
  have disj (p : Patch) (hp : p ∈ ps) :
      apart p.base p.size i.ownerPtr 32 ∧ apart p.base p.size i.keyPtr 32 ∧
        apart p.base p.size (i.lamportsPtr + 8) 8 := by
    have hs := (List.all_eq_true.mp safe) p hp
    have prot := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hs).2) i hi
    simp only [protects, Bool.and_eq_true, decide_eq_true_eq] at prot
    exact ⟨prot.1.1.1.2, prot.1.1.2, prot.1.2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    apply applyPatches_frame
    intro p hp
    exact apart_excludes (disj p hp).1 hx
  · intro x hx
    apply applyPatches_frame
    intro p hp
    exact apart_excludes (disj p hp).2.1 hx
  · intro x hx
    apply applyPatches_frame
    intro p hp
    exact apart_excludes (disj p hp).2.2 hx

/-- Pinned serialized geometry, bounded pointers, and a consistent length word. -/
def layout (mem : UInt64 → UInt8) (inv : CpiInvocation) : Bool :=
  cpiAccountInfosValid inv && cpiPrivilegesValid mem inv &&
  ((decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).zip inv.infos).all
    (fun (m, i) => memEq32 mem m.pubkeyPtr i.keyPtr) &&
  decide (8 ≤ inv.progKeyPtr.toNat ∧ inv.progKeyPtr.toNat + 32 < 2 ^ 64) &&
  decide (0 < inv.dataPtr.toNat ∧ inv.dataPtr.toNat + inv.dataLen.toNat < 2 ^ 64) &&
  decide (inv.metasLen.toNat ≤ 255 ∧ inv.metasPtr.toNat + 16 * inv.metasLen.toNat < 2 ^ 64) &&
  inv.infos.all (fun i =>
    decide (72 ≤ i.lamportsPtr.toNat ∧ i.dataPtr.toNat + i.dataLen.toNat < 2 ^ 64) &&
    memReadU64 mem (i.lamportsPtr + 8) == i.dataLen &&
    decide (apart i.dataPtr i.dataLen.toNat inv.progKeyPtr 32 ∧
      apart i.dataPtr i.dataLen.toNat inv.dataPtr inv.dataLen.toNat ∧
      apart i.dataPtr i.dataLen.toNat inv.metasPtr (16 * inv.metasLen.toNat)))

/-- Run the existing collateral guard on the pinned serialized mint slot. -/
def mintOK (mem : UInt64 → UInt8) (inv : CpiInvocation) (mint : CpiAccountInfo)
    (decimals : UInt8) : Bool :=
  (match SplTransferAuto.requireNotNativeMint mint.keyPtr { mem := mem } with
    | .ok _ _ => true
    | .err _ _ => false) &&
  (memReadU32 mem mint.dataPtr == 0 || memReadU32 mem mint.dataPtr == 1) &&
  (memReadU32 mem (mint.dataPtr + 46) == 0 || memReadU32 mem (mint.dataPtr + 46) == 1) &&
  match LeanSVM.Token2022.requireCollateralMint (mint.lamportsPtr - 72) (inv.progKeyPtr - 8)
      decimals true 1 1 1 1 { mem := mem } with
  | .ok _ _ => true
  | .err _ _ => false

/-- The existing full TLV walk validates the suffix before returning a default state.
    This model accepts initialized and frozen defaults and requires a one-byte payload. -/
def initialState (mem : UInt64 → UInt8) (mint : CpiAccountInfo) : Option UInt8 :=
  match LeanSVM.Token2022.findExtensionOffset mint.dataPtr mint.dataLen
      LeanSVM.Token2022.ExtensionType.DefaultAccountState { mem := mem } with
  | .err _ _ => none
  | .ok off _ =>
    if off == 0 then some 1
    else if mem (mint.dataPtr + off - 2) == 1 && mem (mint.dataPtr + off - 1) == 0 &&
        (mem (mint.dataPtr + off) == 1 || mem (mint.dataPtr + off) == 2) then
      some (mem (mint.dataPtr + off))
    else none

/-- Full base account image. Amount, delegate, native reserve and close authority are zero. -/
def initByte (mem : UInt64 → UInt8) (inv : CpiInvocation) (mint : CpiAccountInfo)
    (state : UInt8) (k : Nat) : UInt8 :=
  if k < 32 then mem (mint.keyPtr + UInt64.ofNat k)
  else if k < 64 then mem (inv.dataPtr + 1 + UInt64.ofNat (k - 32))
  else if k = 108 then state else 0

def initPatches (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (acc mint : CpiAccountInfo) (state : UInt8) : List Patch :=
  [{ base := acc.dataPtr, size := 165,
     bytes := fun x => initByte mem inv mint state (x.toNat - acc.dataPtr.toNat) }]

def initChecks (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (acc mint : CpiAccountInfo) : Bool :=
  layout mem inv && inv.dataLen == 33 && inv.metasLen == 2 &&
  cpiCalleeIsWritable mem inv 0 acc && memEq32 mem acc.ownerPtr inv.progKeyPtr &&
  acc.dataLen == 165 && mem (acc.dataPtr + 108) == 0 &&
  mintOK mem inv mint (mem (mint.dataPtr + 44))

/-- Mint-level permanent authority precedes ordinary delegation, without spending its allowance. -/
def permanentDelegate (mem : UInt64 → UInt8) (mint auth : CpiAccountInfo) : Bool :=
  match LeanSVM.Token2022.findExtensionOffset mint.dataPtr mint.dataLen
      LeanSVM.Token2022.ExtensionType.PermanentDelegate { mem := mem } with
  | .err _ _ => false
  | .ok off _ =>
    off != 0 && mem (mint.dataPtr + off - 2) == 32 && mem (mint.dataPtr + off - 1) == 0 &&
      !memIsZero32 mem (mint.dataPtr + off) && memEq32 mem (mint.dataPtr + off) auth.keyPtr

/-- Only an ordinary delegate selected after the permanent delegate consumes allowance. -/
def delegated (mem : UInt64 → UInt8) (src mint auth : CpiAccountInfo) : Bool :=
  !permanentDelegate mem mint auth &&
  memReadU32 mem (src.dataPtr + 72) == 1 && memEq32 mem (src.dataPtr + 76) auth.keyPtr

def transferGeometry (src dst : CpiAccountInfo) : Prop :=
  src.dataPtr.toNat + 165 < 2 ^ 64 ∧ dst.dataPtr.toNat + 165 < 2 ^ 64 ∧
    apart src.dataPtr 165 dst.dataPtr 165

instance (src dst : CpiAccountInfo) : Decidable (transferGeometry src dst) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def transferChecks (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (src mint dst auth : CpiAccountInfo) : Bool :=
  let amt := memReadU64 mem (inv.dataPtr + 1)
  (memReadU32 mem (src.dataPtr + 72) == 0 || memReadU32 mem (src.dataPtr + 72) == 1) &&
  (memReadU32 mem (dst.dataPtr + 72) == 0 || memReadU32 mem (dst.dataPtr + 72) == 1) &&
  (memReadU32 mem (src.dataPtr + 129) == 0 || memReadU32 mem (src.dataPtr + 129) == 1) &&
  (memReadU32 mem (dst.dataPtr + 129) == 0 || memReadU32 mem (dst.dataPtr + 129) == 1) &&
  layout mem inv && inv.dataLen == 10 && inv.metasLen == 4 &&
  cpiCalleeIsWritable mem inv 0 src && cpiCalleeIsWritable mem inv 2 dst &&
  cpiCalleeIsSigner mem inv 3 auth &&
  memEq32 mem src.ownerPtr inv.progKeyPtr && memEq32 mem dst.ownerPtr inv.progKeyPtr &&
  src.dataLen == 165 && dst.dataLen == 165 &&
  mem (src.dataPtr + 108) == 1 && mem (dst.dataPtr + 108) == 1 &&
  memReadU32 mem (src.dataPtr + 109) == 0 && memReadU32 mem (dst.dataPtr + 109) == 0 &&
  decide (apart src.dataPtr 165 dst.dataPtr 165) &&
  !(memEq32 mem src.keyPtr dst.keyPtr) &&
  memEq32 mem src.dataPtr mint.keyPtr && memEq32 mem dst.dataPtr mint.keyPtr &&
  mintOK mem inv mint (mem (inv.dataPtr + 9)) &&
  (permanentDelegate mem mint auth ||
    (if delegated mem src mint auth then memReadU64 mem (src.dataPtr + 121) ≥ amt
      else memEq32 mem (src.dataPtr + 32) auth.keyPtr)) &&
  decide (transferGeometry src dst) &&
  decide (amt.toNat ≤ (memReadU64 mem (src.dataPtr + 64)).toNat ∧
    (memReadU64 mem (dst.dataPtr + 64)).toNat + amt.toNat < 2 ^ 64)

def wordPatch (mem : UInt64 → UInt8) (ptr value : UInt64) : Patch :=
  ⟨ptr, 8, memWriteU64 mem ptr value⟩

def transferPatches (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (src mint dst auth : CpiAccountInfo) : List Patch :=
  let amt := memReadU64 mem (inv.dataPtr + 1)
  let balances := [wordPatch mem (src.dataPtr + 64) (memReadU64 mem (src.dataPtr + 64) - amt),
    wordPatch mem (dst.dataPtr + 64) (memReadU64 mem (dst.dataPtr + 64) + amt)]
  let extras := if delegated mem src mint auth then
    let allowance := memReadU64 mem (src.dataPtr + 121) - amt
    [wordPatch mem (src.dataPtr + 121) allowance] ++
      (if allowance == 0 then [⟨src.dataPtr + 72, 36, fun _ => 0⟩] else [])
    else []
  balances ++ extras

def execToken2022 (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    UInt64 × (UInt64 → UInt8) :=
  if mem inv.dataPtr == 18 then
    match inv.infos with
    | [acc, mint] =>
      if initChecks mem inv acc mint then
        match initialState mem mint with
        | some state => finish mem inv (initPatches mem inv acc mint state)
        | none => (1, mem)
      else (1, mem)
    | _ => (1, mem)
  else if mem inv.dataPtr == 12 then
    match inv.infos with
    | [src, mint, dst, auth] =>
      if transferChecks mem inv src mint dst auth then
        finish mem inv (transferPatches mem inv src mint dst auth)
      else (1, mem)
    | _ => (1, mem)
  else (1, mem)

end Token2022Cpi

def token2022CpiHandler : VerifyCpiHandler := fun mem inv =>
  if isToken2022InvB mem inv then Token2022Cpi.execToken2022 mem inv else defaultCpiHandler mem inv

theorem token2022CpiHandler_agree_default (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hne : ¬ isToken2022Inv mem inv) :
    token2022CpiHandler mem inv = defaultCpiHandler mem inv := by
  have hb : isToken2022InvB mem inv ≠ true := fun h => hne ((isToken2022InvB_iff ..).mp h)
  simp only [token2022CpiHandler, hb, Bool.false_eq_true, ↓reduceIte]

namespace Token2022Cpi

theorem distinctPrograms {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (h : isToken2022Inv mem inv) : ¬ isSplTokenV1Inv mem inv ∧ ¬ isSystemProgInv mem inv := by
  constructor
  · intro hv
    have he := h.1.symm.trans hv.1
    exact (by decide : splToken2022ProgId.w0 ≠ CPI.TOKEN_PROG_W0) he
  · intro hv
    unfold isSystemProgInv memIsZero32 at hv
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2] at hv
    contradiction

theorem exec_finish {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    (hok : execToken2022 mem inv = (0, mem')) :
    ∃ ps, finish mem inv ps = (0, mem') := by
  unfold execToken2022 at hok
  repeat' first
    | split at hok
    | exact ⟨_, hok⟩
    | cases hok

end Token2022Cpi

theorem token2022CpiHandler_satisfies_cpiPolicy (progId : Pubkey) :
    CpiPolicy progId token2022CpiHandler := by
  constructor
  · intro mem inv h
    apply token2022CpiHandler_agree_default
    intro h22
    have hd := Token2022Cpi.distinctPrograms h22
    exact h.elim hd.1 hd.2
  · intro mem mem' inv hns hny hnself hok
    by_cases h22 : isToken2022Inv mem inv
    · have hb := (isToken2022InvB_iff ..).mpr h22
      simp only [token2022CpiHandler, hb, ↓reduceIte] at hok
      obtain ⟨ps, hps⟩ := Token2022Cpi.exec_finish hok
      obtain ⟨frame, lamps, stack⟩ := Token2022Cpi.finish_frame hps
      refine ⟨fun x hd _ _ => frame x hd, ?_, fun _ x hx _ => stack x hx⟩
      intro info hi _ _ _
      have he := Token2022Cpi.read_congr (lamps info hi)
      rw [he]
      exact Nat.le_refl _
    · rw [token2022CpiHandler_agree_default mem inv h22] at hok
      exact (defaultCpiHandler_satisfies_cpiPolicy progId).2
        mem mem' inv hns hny hnself hok

def CpiPolicyAgaveToken2022 (progId : Pubkey) (h : VerifyCpiHandler) : Prop :=
  CpiPolicyAgave progId h ∧
    ∀ mem inv, isToken2022Inv mem inv → h mem inv = token2022CpiHandler mem inv

theorem token2022CpiHandler_satisfies_cpiPolicyAgave (progId : Pubkey) :
    CpiPolicyAgave progId token2022CpiHandler :=
  cpiPolicy_implies_cpiPolicyAgave (token2022CpiHandler_satisfies_cpiPolicy progId)

theorem token2022CpiHandler_satisfies_cpiPolicyAgaveToken2022 (progId : Pubkey) :
    CpiPolicyAgaveToken2022 progId token2022CpiHandler :=
  ⟨token2022CpiHandler_satisfies_cpiPolicyAgave progId, fun _ _ _ => rfl⟩

theorem CpiPolicyAgaveToken2022.toAgave {progId : Pubkey} {h : VerifyCpiHandler}
    (hp : CpiPolicyAgaveToken2022 progId h) : CpiPolicyAgave progId h := hp.1

theorem cpiPolicyAgaveToken2022_agree {progId : Pubkey} {h : VerifyCpiHandler}
    (hp : CpiPolicyAgaveToken2022 progId h) (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (h22 : isToken2022Inv mem inv) (hok : h mem inv = (0, mem')) :
    token2022CpiHandler mem inv = (0, mem') := by
  rw [← hp.2 mem inv h22]
  exact hok

def ChainAcct.isInitToken2022Base165 (a : ChainAcct) : Prop :=
  a.owner = splToken2022ProgId ∧ a.data.size = 165 ∧ (a.splState = 1 ∨ a.splState = 2)

def ChainAcct.isInitCollateralToken (a : ChainAcct) : Prop :=
  a.isInitSplTokenV1 ∨ a.isInitToken2022Base165

def ChainAcct.isTransferableCollateralToken (a : ChainAcct) : Prop :=
  a.isInitCollateralToken ∧ a.splState = 1

def ChainAcct.isCollateralTokenFor (a : ChainAcct) (tokenProg : Pubkey) : Prop :=
  a.isInitCollateralToken ∧ a.owner = tokenProg

theorem isCollateralTokenFor_v1_iff (a : ChainAcct) :
    a.isCollateralTokenFor splTokenProgId ↔ a.isInitSplTokenV1 := by
  constructor
  · rintro ⟨hv | h22, ho⟩
    · exact hv
    · exact False.elim ((by decide : splTokenProgId ≠ splToken2022ProgId) (ho.symm.trans h22.1))
  · intro hv
    exact ⟨Or.inl hv, hv.1⟩

theorem isCollateralTokenFor_2022_iff (a : ChainAcct) :
    a.isCollateralTokenFor splToken2022ProgId ↔ a.isInitToken2022Base165 := by
  constructor
  · rintro ⟨hv | h22, ho⟩
    · exact False.elim ((by decide : splTokenProgId ≠ splToken2022ProgId) (hv.1.symm.trans ho))
    · exact h22
  · intro h22
    exact ⟨Or.inr h22, h22.1⟩

namespace Token2022Cpi

theorem word_reads (mem : UInt64 → UInt8) (src dst : CpiAccountInfo) (a b : UInt64)
    (tail : List Patch) (g : transferGeometry src dst) :
    memReadU64 (applyPatches mem (wordPatch mem (src.dataPtr + 64) a ::
      wordPatch mem (dst.dataPtr + 64) b :: tail)) (src.dataPtr + 64) = a ∧
    memReadU64 (applyPatches mem (wordPatch mem (src.dataPtr + 64) a ::
      wordPatch mem (dst.dataPtr + 64) b :: tail)) (dst.dataPtr + 64) = b := by
  have sn : (src.dataPtr + 64).toNat = src.dataPtr.toNat + 64 :=
    u64_add_toNat_noWrap (by
      have := g.1
      change src.dataPtr.toNat + 64 < 2 ^ 64
      omega)
  have dn : (dst.dataPtr + 64).toNat = dst.dataPtr.toNat + 64 :=
    u64_add_toNat_noWrap (by
      have := g.2.1
      change dst.dataPtr.toNat + 64 < 2 ^ 64
      omega)
  constructor
  · refine Eq.trans (b := memReadU64 (memWriteU64 mem (src.dataPtr + 64) a) (src.dataPtr + 64))
      ?_ (memReadU64_writeU64_same _ _ _)
    apply read_congr
    intro k hk
    have kn : (src.dataPtr + 64 + k).toNat = src.dataPtr.toNat + 64 + k.toNat := by
      have nw : (src.dataPtr + 64).toNat + k.toNat < 2 ^ 64 := by
        rw [sn]
        have := g.1
        omega
      rw [u64_add_toNat_noWrap nw, sn]
    simp only [applyPatches, wordPatch, kn, sn]
    rw [ite_eq_left (by omega)]
  · refine Eq.trans (b := memReadU64 (memWriteU64 mem (dst.dataPtr + 64) b) (dst.dataPtr + 64))
      ?_ (memReadU64_writeU64_same _ _ _)
    apply read_congr
    intro k hk
    have kn : (dst.dataPtr + 64 + k).toNat = dst.dataPtr.toNat + 64 + k.toNat := by
      have nw : (dst.dataPtr + 64).toNat + k.toNat < 2 ^ 64 := by
        rw [dn]
        have := g.2.1
        omega
      rw [u64_add_toNat_noWrap nw, dn]
    have sep := g.2.2
    unfold apart at sep
    simp only [applyPatches, wordPatch, kn, sn, dn]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]

theorem initialState_valid {mem : UInt64 → UInt8} {mint : CpiAccountInfo} {state : UInt8}
    (h : initialState mem mint = some state) : state = 1 ∨ state = 2 := by
  unfold initialState at h
  split at h
  · cases h
  · split at h
    · exact Or.inl (Option.some.inj h).symm
    · split at h
      next hc =>
        have hc := (Bool.and_eq_true_iff.mp hc).2
        have hc := Bool.or_eq_true_iff.mp hc
        have he := Option.some.inj h
        rw [← he]
        simpa only [beq_iff_eq] using hc
      next => cases h

theorem init_layout {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {acc mint : CpiAccountInfo} {state : UInt8}
    (safe : (initPatches mem inv acc mint state).all (safePatch mem inv) = true)
    (k : Nat) (hk : k < 165) :
    applyPatches mem (initPatches mem inv acc mint state) (acc.dataPtr + UInt64.ofNat k) =
      initByte mem inv mint state k := by
  have hs : safePatch mem inv ⟨acc.dataPtr, 165,
      fun x => initByte mem inv mint state (x.toNat - acc.dataPtr.toNat)⟩ = true := by
    simpa only [initPatches, List.all_cons, List.all_nil, Bool.and_true] using safe
  simp only [safePatch, Bool.and_eq_true, decide_eq_true_eq] at hs
  have kn : (acc.dataPtr + UInt64.ofNat k).toNat = acc.dataPtr.toNat + k := by
    apply u64_add_ofNat_toNat_noWrap
    have := hs.1.1.2
    omega
  simp only [initPatches, applyPatches, kn]
  rw [ite_eq_left (by omega)]
  congr 1
  omega

/-- The mint and token-owner fields (the first 64 bytes) never change in a transfer. -/
theorem transfer_prefix {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {src mint dst auth : CpiAccountInfo} (g : transferGeometry src dst) :
    ∀ x, (inSpan src.dataPtr 64 x ∨ inSpan dst.dataPtr 64 x) →
      applyPatches mem (transferPatches mem inv src mint dst auth) x = mem x := by
  intro x hx
  have offset (i : CpiAccountInfo) (hi : i.dataPtr.toNat + 165 < 2 ^ 64)
      (k : UInt64) (hk : k.toNat < 165) : (i.dataPtr + k).toNat = i.dataPtr.toNat + k.toNat :=
    u64_add_toNat_noWrap (by omega)
  have s64 : (src.dataPtr + 64).toNat = src.dataPtr.toNat + 64 := offset src g.1 64 (by decide)
  have d64 : (dst.dataPtr + 64).toNat = dst.dataPtr.toNat + 64 := offset dst g.2.1 64 (by decide)
  have s72 : (src.dataPtr + 72).toNat = src.dataPtr.toNat + 72 := offset src g.1 72 (by decide)
  have s121 : (src.dataPtr + 121).toNat = src.dataPtr.toNat + 121 := offset src g.1 121 (by decide)
  have sep := g.2.2
  unfold apart at sep
  change (src.dataPtr.toNat ≤ x.toNat ∧ x.toNat < src.dataPtr.toNat + 64) ∨
    (dst.dataPtr.toNat ≤ x.toNat ∧ x.toNat < dst.dataPtr.toNat + 64) at hx
  apply applyPatches_frame
  intro p hp
  unfold transferPatches at hp
  dsimp only at hp
  split at hp
  next hd =>
    split at hp
    next hz =>
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with (rfl | rfl) | (rfl | rfl)
      all_goals
        simp only [wordPatch, inSpanNat]
        change ¬ (_ ≤ x.toNat ∧ x.toNat < _)
        omega
    next hz =>
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with (rfl | rfl) | rfl
      all_goals
        simp only [wordPatch, inSpanNat]
        change ¬ (_ ≤ x.toNat ∧ x.toNat < _)
        omega
  next hd =>
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals
      simp only [wordPatch, inSpanNat]
      change ¬ (_ ≤ x.toNat ∧ x.toNat < _)
      omega

end Token2022Cpi

/-- Input validation facts only. The checks inspect the pre-state, never the result. -/
structure Init22Pre (mem : UInt64 → UInt8) (inv : CpiInvocation) where
  token2022 : isToken2022Inv mem inv
  opcode : mem inv.dataPtr = 18
  acc : CpiAccountInfo
  mint : CpiAccountInfo
  state : UInt8
  infos : inv.infos = [acc, mint]
  checks : Token2022Cpi.initChecks mem inv acc mint = true
  defaultState : Token2022Cpi.initialState mem mint = some state
  safe : (Token2022Cpi.initPatches mem inv acc mint state).all (Token2022Cpi.safePatch mem inv) = true

/-- Complete canonical 165-byte image and exact write footprint, including frozen defaults. -/
def Init22Post (mem : UInt64 → UInt8) (inv : CpiInvocation) (mem' : UInt64 → UInt8) : Prop :=
  ∃ acc mint state, inv.infos = [acc, mint] ∧
    Token2022Cpi.initChecks mem inv acc mint = true ∧ (state = 1 ∨ state = 2) ∧
    Token2022Cpi.initialState mem mint = some state ∧
    mem' = Token2022Cpi.applyPatches mem (Token2022Cpi.initPatches mem inv acc mint state) ∧
    (∀ k : Nat, k < 165 → mem' (acc.dataPtr + UInt64.ofNat k) =
      Token2022Cpi.initByte mem inv mint state k) ∧
    (∀ x, ¬ inSpanNat acc.dataPtr 165 x → mem' x = mem x) ∧
    Token2022Cpi.MetadataPreserved mem mem' inv

structure Transfer22Pre (mem : UInt64 → UInt8) (inv : CpiInvocation) where
  token2022 : isToken2022Inv mem inv
  opcode : mem inv.dataPtr = 12
  src : CpiAccountInfo
  mint : CpiAccountInfo
  dst : CpiAccountInfo
  auth : CpiAccountInfo
  infos : inv.infos = [src, mint, dst, auth]
  checks : Token2022Cpi.transferChecks mem inv src mint dst auth = true
  safe : (Token2022Cpi.transferPatches mem inv src mint dst auth).all (Token2022Cpi.safePatch mem inv) = true

/-- Exact natural-number debit/credit and the complete snapshot update.
    The only writable fields are balances and, for delegate authority, its allowance/full 36-byte option.
    Every other byte is framed, including account owner, length, mint and token owner. -/
def Transfer22Post (mem : UInt64 → UInt8) (inv : CpiInvocation) (mem' : UInt64 → UInt8) : Prop :=
  ∃ src mint dst auth, inv.infos = [src, mint, dst, auth] ∧
    Token2022Cpi.transferChecks mem inv src mint dst auth = true ∧
    mem' = Token2022Cpi.applyPatches mem (Token2022Cpi.transferPatches mem inv src mint dst auth) ∧
    (memReadU64 mem (inv.dataPtr + 1)).toNat ≤ (memReadU64 mem (src.dataPtr + 64)).toNat ∧
    (memReadU64 mem (dst.dataPtr + 64)).toNat + (memReadU64 mem (inv.dataPtr + 1)).toNat < 2 ^ 64 ∧
    (memReadU64 mem' (src.dataPtr + 64)).toNat =
      (memReadU64 mem (src.dataPtr + 64)).toNat - (memReadU64 mem (inv.dataPtr + 1)).toNat ∧
    (memReadU64 mem' (dst.dataPtr + 64)).toNat =
      (memReadU64 mem (dst.dataPtr + 64)).toNat + (memReadU64 mem (inv.dataPtr + 1)).toNat ∧
    (∀ x, (∀ p ∈ Token2022Cpi.transferPatches mem inv src mint dst auth,
      ¬ inSpanNat p.base p.size x) → mem' x = mem x) ∧
    Token2022Cpi.MetadataPreserved mem mem' inv ∧
    (∀ x, (inSpan src.dataPtr 64 x ∨ inSpan dst.dataPtr 64 x) → mem' x = mem x)

theorem token2022_initializeAccount3_succeeds {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (pre : Init22Pre mem inv) :
    ∃ mem', token2022CpiHandler mem inv = (0, mem') ∧ Init22Post mem inv mem' := by
  let ps := Token2022Cpi.initPatches mem inv pre.acc pre.mint pre.state
  refine ⟨Token2022Cpi.applyPatches mem ps, ?_, pre.acc, pre.mint, pre.state, pre.infos, pre.checks,
    Token2022Cpi.initialState_valid pre.defaultState, pre.defaultState, rfl, ?_, ?_,
    Token2022Cpi.patches_metadata pre.safe⟩
  · have hb := (isToken2022InvB_iff ..).mpr pre.token2022
    simp only [token2022CpiHandler, hb, ↓reduceIte, Token2022Cpi.execToken2022,
      pre.opcode, beq_self_eq_true, pre.infos, pre.checks, pre.defaultState,
      Token2022Cpi.finish, pre.safe, ps]
  · exact Token2022Cpi.init_layout pre.safe
  · intro x hx
    apply Token2022Cpi.applyPatches_frame
    intro p hp
    simp only [ps, Token2022Cpi.initPatches, List.mem_singleton] at hp
    subst p
    exact hx

namespace Token2022Cpi

theorem transfer_post {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {src mint dst auth : CpiAccountInfo}
    (infos : inv.infos = [src, mint, dst, auth])
    (checks : transferChecks mem inv src mint dst auth = true)
    (safe : (transferPatches mem inv src mint dst auth).all (safePatch mem inv) = true) :
    Transfer22Post mem inv (applyPatches mem (transferPatches mem inv src mint dst auth)) := by
  have hc := checks
  simp only [transferChecks, Bool.and_eq_true, decide_eq_true_eq] at hc
  have g : transferGeometry src dst := hc.1.2
  have bounds := hc.2
  have reads := word_reads mem src dst
    (memReadU64 mem (src.dataPtr + 64) - memReadU64 mem (inv.dataPtr + 1))
    (memReadU64 mem (dst.dataPtr + 64) + memReadU64 mem (inv.dataPtr + 1))
    ((transferPatches mem inv src mint dst auth).drop 2) g
  change memReadU64 (applyPatches mem (transferPatches mem inv src mint dst auth)) _ = _ ∧
    memReadU64 (applyPatches mem (transferPatches mem inv src mint dst auth)) _ = _ at reads
  refine ⟨src, mint, dst, auth, infos, checks, rfl, bounds.1, bounds.2, ?_, ?_,
    fun x hx => applyPatches_frame _ _ x hx, patches_metadata safe, transfer_prefix g⟩
  · rw [reads.1, UInt64.toNat_sub_of_le]
    exact UInt64.le_iff_toNat_le.mpr bounds.1
  · rw [reads.2, u64_add_toNat_noWrap bounds.2]

end Token2022Cpi

theorem token2022_transferChecked_succeeds {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (pre : Transfer22Pre mem inv) :
    ∃ mem', token2022CpiHandler mem inv = (0, mem') ∧ Transfer22Post mem inv mem' := by
  refine ⟨Token2022Cpi.applyPatches mem (Token2022Cpi.transferPatches mem inv pre.src pre.mint pre.dst pre.auth),
    ?_, Token2022Cpi.transfer_post pre.infos pre.checks pre.safe⟩
  have hb := (isToken2022InvB_iff ..).mpr pre.token2022
  simp only [token2022CpiHandler, hb, ↓reduceIte, Token2022Cpi.execToken2022,
    pre.opcode, show ((12 : UInt8) == 18) = false from rfl, Bool.false_eq_true,
    beq_self_eq_true, pre.infos, pre.checks, Token2022Cpi.finish, pre.safe]

theorem token2022_transferChecked_effect {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    (h22 : isToken2022Inv mem inv) (hop : mem inv.dataPtr = 12)
    (hok : token2022CpiHandler mem inv = (0, mem')) : Transfer22Post mem inv mem' := by
  have hb := (isToken2022InvB_iff ..).mpr h22
  simp only [token2022CpiHandler, hb, ↓reduceIte, Token2022Cpi.execToken2022,
    hop, show ((12 : UInt8) == 18) = false from rfl, Bool.false_eq_true, beq_self_eq_true] at hok
  split at hok
  next src mint dst auth hi =>
    split at hok
    next hc =>
      unfold Token2022Cpi.finish at hok
      split at hok
      next hs =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj hok
        exact Token2022Cpi.transfer_post hi hc hs
      · cases hok
    next => cases hok
  next => cases hok

namespace Token2022Cpi

/-- Small serialized fixtures. Slot 1 is the 275-byte test-92 KYC mint. -/
def fixtureInfo (n : Nat) (mintLen : UInt64 := 275) : CpiAccountInfo :=
  let base := ACC_MEM_LO + UInt64.ofNat (4096 * n)
  { infoPtr := 1024 + UInt64.ofNat (56 * n)
    keyPtr := base + 8
    lamportsPtr := base + 72
    dataPtr := base + 88
    ownerPtr := base + 40
    dataLen := if n = 1 then mintLen else 165
    isSigner := n == 3
    isWritable := n == 0 || n == 2 }

def fixtureInv (init : Bool) (mintLen : UInt64 := 275) : CpiInvocation :=
  { progKeyPtr := 256
    metasPtr := 512
    metasLen := if init then 2 else 4
    dataPtr := 768
    dataLen := if init then 33 else 10
    infos := if init then [fixtureInfo 0 mintLen, fixtureInfo 1 mintLen]
      else [fixtureInfo 0 mintLen, fixtureInfo 1 mintLen, fixtureInfo 2 mintLen, fixtureInfo 3 mintLen]
    seedsPtr := 0
    seedsLen := 0 }

def wordByte (v : UInt64) (k : Nat) : UInt8 := (v >>> UInt64.ofNat (8 * k)).toUInt8

def programByte (k : Nat) : UInt8 :=
  wordByte (if k < 8 then splToken2022ProgId.w0 else if k < 16 then splToken2022ProgId.w1
    else if k < 24 then splToken2022ProgId.w2 else splToken2022ProgId.w3) (k % 8)

/-- The TLV suffix is DefaultAccountState(1), PermanentDelegate(32), MetadataPointer(64).
    The fee variant replaces it with a TransferFeeConfig entry, rejected by the existing policy. -/
def fixtureMintByte (fee : Bool) (k : Nat) : UInt8 :=
  if k = 44 then 6 else if k = 45 || k = 46 || k = 165 then 1
  else if k = 50 then 44
  else if fee then
    if k = 166 then 1 else if k = 168 then 108 else 0
  else if k = 166 then 6 else if k = 168 then 1 else if k = 170 then 2
  else if k = 171 then 12 else if k = 173 then 32 else if k = 175 then 66
  else if k = 207 then 18 else if k = 209 then 64
  else if k = 211 then 44 else if k = 243 then 55 else 0

def fixtureTokenByte (init : Bool) (state : UInt8) (n k : Nat) : UInt8 :=
  if init && n == 0 then 0
  else if k = 0 then 22 else if k = 32 then 44
  else if k = 64 then (if n = 0 then 100 else 20)
  else if k = 108 then state else 0

def fixtureMem (init : Bool) (state : UInt8 := 1) (fee : Bool := false) : UInt64 → UInt8 := fun p =>
  let x := p.toNat
  if 256 ≤ x && x < 288 then programByte (x - 256)
  else if 512 ≤ x && x < 576 then
    let n := (x - 512) / 16
    let k := (x - 512) % 16
    if k < 8 then wordByte (fixtureInfo n).keyPtr k
    else if k = 8 then (if n = 0 || n = 2 then 1 else 0)
    else if k = 9 then (if n = 3 then 1 else 0) else 0
  else if 768 ≤ x && x < 801 then
    let k := x - 768
    if k = 0 then (if init then 18 else 12)
    else if init then (if k = 1 then 44 else 0)
    else if k = 1 then 10 else if k = 9 then 6 else 0
  else if ACC_MEM_LO.toNat ≤ x then
    let n := (x - ACC_MEM_LO.toNat) / 4096
    let k := (x - ACC_MEM_LO.toNat) % 4096
    if k = 1 then (if n = 3 then 1 else 0)
    else if k = 2 then (if n = 0 || n = 2 then 1 else 0)
    else if 8 ≤ k && k < 40 then (if k = 8 then UInt8.ofNat (11 * (n + 1)) else 0)
    else if 40 ≤ k && k < 72 then programByte (k - 40)
    else if 80 ≤ k && k < 88 then wordByte (if n = 1 then (if fee then 278 else 275) else 165) (k - 80)
    else if 88 ≤ k then
      if n = 1 then fixtureMintByte fee (k - 88) else fixtureTokenByte init state n (k - 88)
    else 0
  else 0

/-- The KYC mint initializes the complete base account with the frozen default. -/
theorem frozen_default_initializes :
    (token2022CpiHandler (fixtureMem true) (fixtureInv true)).1 = 0 ∧
    (token2022CpiHandler (fixtureMem true) (fixtureInv true)).2
      ((fixtureInfo 0).dataPtr + 108) = 2 := by
  decide +kernel

/-- Thawed canonical accounts transfer ten units with no accounting adjustment. -/
theorem thawed_transfer_exact :
    (token2022CpiHandler (fixtureMem false) (fixtureInv false)).1 = 0 ∧
    memReadU64 (token2022CpiHandler (fixtureMem false) (fixtureInv false)).2
      ((fixtureInfo 0).dataPtr + 64) = 90 ∧
    memReadU64 (token2022CpiHandler (fixtureMem false) (fixtureInv false)).2
      ((fixtureInfo 2).dataPtr + 64) = 30 := by
  decide +kernel

theorem frozen_transfer_rejected :
    (token2022CpiHandler (fixtureMem false 2) (fixtureInv false)).1 = 1 := by
  decide +kernel

theorem transfer_fee_rejected :
    (token2022CpiHandler (fixtureMem false 1 true) (fixtureInv false 278)).1 = 1 := by
  decide +kernel

/-- Initialized defaults remain supported alongside the frozen-default fixture. -/
theorem initialized_default_initializes :
    let m := memWriteU8 (fixtureMem true) ((fixtureInfo 1).dataPtr + 170) 1
    (token2022CpiHandler m (fixtureInv true)).1 = 0 ∧
      (token2022CpiHandler m (fixtureInv true)).2 ((fixtureInfo 0).dataPtr + 108) = 1 := by
  decide +kernel

theorem base82_initializes :
    let m := memWriteU64 (fixtureMem true) ((fixtureInfo 1).lamportsPtr + 8) 82
    (token2022CpiHandler m (fixtureInv true 82)).1 = 0 ∧
      (token2022CpiHandler m (fixtureInv true 82)).2 ((fixtureInfo 0).dataPtr + 108) = 1 := by
  decide +kernel

theorem frozen_source_rejected :
    let m := memWriteU8 (fixtureMem false) ((fixtureInfo 0).dataPtr + 108) 2
    (token2022CpiHandler m (fixtureInv false)).1 = 1 := by
  decide +kernel

theorem frozen_destination_rejected :
    let m := memWriteU8 (fixtureMem false) ((fixtureInfo 2).dataPtr + 108) 2
    (token2022CpiHandler m (fixtureInv false)).1 = 1 := by
  decide +kernel

/-- A delegate consumes its allowance and clears its option when the allowance reaches zero. -/
def delegatedFixture : UInt64 → UInt8 :=
  let src := (fixtureInfo 0).dataPtr
  let m := memWriteU64 (fixtureMem false) (fixtureInfo 3).keyPtr 55
  memWriteU64 (memWriteU64 (memWriteU32 m (src + 72) 1) (src + 76) 55) (src + 121) 10

theorem delegated_transfer_exact :
    (token2022CpiHandler delegatedFixture (fixtureInv false)).1 = 0 ∧
    memReadU64 (token2022CpiHandler delegatedFixture (fixtureInv false)).2
      ((fixtureInfo 0).dataPtr + 64) = 90 ∧
    memReadU64 (token2022CpiHandler delegatedFixture (fixtureInv false)).2
      ((fixtureInfo 2).dataPtr + 64) = 30 ∧
    memReadU32 (token2022CpiHandler delegatedFixture (fixtureInv false)).2
      ((fixtureInfo 0).dataPtr + 72) = 0 ∧
    memReadU64 (token2022CpiHandler delegatedFixture (fixtureInv false)).2
      ((fixtureInfo 0).dataPtr + 121) = 0 ∧
    (List.range 4).all (fun k =>
      (token2022CpiHandler delegatedFixture (fixtureInv false)).2
        ((fixtureInfo 0).dataPtr + 72 + UInt64.ofNat k) == 0) = true ∧
    (List.range 32).all (fun k =>
      (token2022CpiHandler delegatedFixture (fixtureInv false)).2
        ((fixtureInfo 0).dataPtr + 76 + UInt64.ofNat k) == 0) = true := by
  decide +kernel


/-- Owner 44, ordinary delegate 55, permanent delegate 66, and source 11 are distinct keys. -/
theorem authority_fixture_keys_distinct :
    ([readPubkey { mem := delegatedFixture } ((fixtureInfo 0).dataPtr + 32),
      readPubkey { mem := delegatedFixture } ((fixtureInfo 0).dataPtr + 76),
      readPubkey { mem := delegatedFixture } ((fixtureInfo 1).dataPtr + 175),
      readPubkey { mem := delegatedFixture } (fixtureInfo 0).keyPtr]).Pairwise (· ≠ ·) := by
  decide +kernel

def permanentFixture : UInt64 → UInt8 :=
  memWriteU64 delegatedFixture (fixtureInfo 3).keyPtr 66

/-- A permanent delegate distinct from both owner and ordinary delegate leaves delegation intact. -/
theorem permanent_delegate_transfer_exact :
    let result := token2022CpiHandler permanentFixture (fixtureInv false)
    result.1 = 0 ∧
    memReadU64 result.2 ((fixtureInfo 0).dataPtr + 64) = 90 ∧
    memReadU64 result.2 ((fixtureInfo 2).dataPtr + 64) = 30 ∧
    memReadU64 result.2 ((fixtureInfo 0).dataPtr + 121) = 10 ∧
    (List.range 36).all (fun k =>
      result.2 ((fixtureInfo 0).dataPtr + 72 + UInt64.ofNat k) ==
        permanentFixture ((fixtureInfo 0).dataPtr + 72 + UInt64.ofNat k)) = true := by
  decide +kernel

/-- Even when the two delegate keys coincide, permanent authority spends no ordinary allowance. -/
theorem permanent_delegate_precedes_ordinary :
    let m := memWriteU64 (memWriteU64 permanentFixture ((fixtureInfo 0).dataPtr + 76) 66)
      ((fixtureInfo 0).dataPtr + 121) 0
    let result := token2022CpiHandler m (fixtureInv false)
    result.1 = 0 ∧
    memReadU64 result.2 ((fixtureInfo 0).dataPtr + 121) = 0 ∧
    (List.range 36).all (fun k =>
      result.2 ((fixtureInfo 0).dataPtr + 72 + UInt64.ofNat k) ==
        m ((fixtureInfo 0).dataPtr + 72 + UInt64.ofNat k)) = true := by
  decide +kernel

/-- Keep the otherwise accepted mint image, replacing only its key with a native mint address. -/
def nativeMintFixture (token2022 : Bool) : UInt64 → UInt8 :=
  let w0 := if token2022 then SplTransferAuto.NATIVE_MINT_2022_W0 else SplTransferAuto.NATIVE_MINT_W0
  let w1 := if token2022 then SplTransferAuto.NATIVE_MINT_2022_W1 else SplTransferAuto.NATIVE_MINT_W1
  let w2 := if token2022 then SplTransferAuto.NATIVE_MINT_2022_W2 else SplTransferAuto.NATIVE_MINT_W2
  let w3 := if token2022 then SplTransferAuto.NATIVE_MINT_2022_W3 else SplTransferAuto.NATIVE_MINT_W3
  let key := (fixtureInfo 1).keyPtr
  memWriteU64 (memWriteU64 (memWriteU64 (memWriteU64 (fixtureMem true) key w0)
    (key + 8) w1) (key + 16) w2) (key + 24) w3

theorem native_mints_initializeAccount3_rejected :
    (token2022CpiHandler (nativeMintFixture true) (fixtureInv true)).1 = 1 ∧
    (token2022CpiHandler (nativeMintFixture false) (fixtureInv true)).1 = 1 := by
  decide +kernel

/-- SHA-256 of seed byte 1, the zero caller program ID, and the canonical PDA marker. -/
def fixturePda : Pubkey :=
  ⟨0x67f20b513ca15283, 0x81704ac1687e14bf, 0x97e89bf366deeebc, 0x75e90bbad7dd2fcc⟩

def writeKey (mem : UInt64 → UInt8) (ptr : UInt64) (key : Pubkey) : UInt64 → UInt8 :=
  memWriteU64 (memWriteU64 (memWriteU64 (memWriteU64 mem ptr key.w0)
    (ptr + 8) key.w1) (ptr + 16) key.w2) (ptr + 24) key.w3

/-- Source and authority alias the same pinned caller account, whose transaction signer bit is false. -/
def pdaFixtureInv : CpiInvocation :=
  { fixtureInv false with
    infos := [fixtureInfo 0, fixtureInfo 1, fixtureInfo 2,
      { fixtureInfo 0 with infoPtr := (fixtureInfo 3).infoPtr }]
    seedsPtr := 1536
    seedsLen := 1 }

def pdaFixture : UInt64 → UInt8 :=
  let m := writeKey (writeKey (fixtureMem false) (fixtureInfo 0).keyPtr fixturePda)
    ((fixtureInfo 0).dataPtr + 32) fixturePda
  let m := memWriteU64 m (512 + 48) (fixtureInfo 0).keyPtr
  let m := memWriteU64 (memWriteU64 m 1536 1568) 1544 1
  memWriteU8 (memWriteU64 (memWriteU64 m 1568 1600) 1576 1) 1600 1

/-- Persistent accounts for the PDA-signed transfer, with no transaction signers. -/
def pdaChain : Chain :=
  { accts := fun key => some
      { key := key
        owner := splToken2022ProgId
        lamports := 0
        data := readByteArray { mem := pdaFixture }
          (fixtureInfo (if key == fixturePda then 0 else if key.w0 == 22 then 1 else 2)).dataPtr
          (if key.w0 == 22 then 275 else 165) }
    keysConsistent := by
      intro k a h
      exact (congrArg ChainAcct.key (Option.some.inj h)).symm }

def pdaMetas : List TxAccMeta :=
  [⟨fixturePda, true⟩, ⟨⟨22, 0, 0, 0⟩, false⟩, ⟨⟨33, 0, 0, 0⟩, true⟩]

def pdaSerialized : SvmState := serializeTx pdaChain pdaMetas [] ByteArray.empty Pubkey.zero

def pdaChainInfo (n : Nat) : CpiAccountInfo :=
  let base := accPtr ACC_MEM_LO (txAccSpecs pdaChain pdaMetas []) n
  { fixtureInfo n with
    keyPtr := base + 8
    ownerPtr := base + 40
    lamportsPtr := base + 72
    dataPtr := base + 88 }

def pdaChainInv : CpiInvocation :=
  { pdaFixtureInv with
    infos := [pdaChainInfo 0, pdaChainInfo 1, pdaChainInfo 2,
      { pdaChainInfo 0 with infoPtr := (fixtureInfo 3).infoPtr }]
    callerSlotPrivileges := pdaSerialized.callerSlotPrivileges }

/-- Caller scratch holds CPI descriptors and seeds alongside the canonical serialized accounts. -/
def pdaChainMem : UInt64 → UInt8 := fun p =>
  if p.toNat ≥ ACC_MEM_LO.toNat then pdaSerialized.mem p
  else if 512 ≤ p.toNat && p.toNat < 576 && (p.toNat - 512) % 16 < 8 then
    let n := (p.toNat - 512) / 16
    wordByte (pdaChainInfo (if n = 3 then 0 else n)).keyPtr ((p.toNat - 512) % 16)
  else pdaFixture p

def pdaChainResult : UInt64 × (UInt64 → UInt8) := token2022CpiHandler pdaChainMem pdaChainInv

def pdaCommitted : Chain :=
  if pdaChainResult.1 == 0 then
    commitTx pdaChain pdaMetas [] { pdaSerialized with mem := pdaChainResult.2 }
  else pdaChain

/-- Seed decoding, hashing and off-curve validation authorize the CPI, whose balances commit to Chain. -/
theorem pda_signed_source_as_authority_committed :
    (cpiCallerPrivileges pdaChainInv.callerSlotPrivileges pdaChainMem (pdaChainInfo 0)).1 = false ∧
    cpiCalleeIsSigner pdaChainMem pdaChainInv 3 (pdaChainInfo 0) = true ∧
    pdaChainResult.1 = 0 ∧
    (pdaCommitted.acctOrEmpty fixturePda).splAmount = 90 ∧
    (pdaCommitted.acctOrEmpty ⟨33, 0, 0, 0⟩).splAmount = 30 := by
  decide +kernel

end Token2022Cpi

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (Hygiene.auditNamespace "LeanSVM.Verify.Token2022Cpi.")

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (Hygiene.auditNamespace "LeanSVM.Verify.token2022")

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (Hygiene.auditNamespace "LeanSVM.Verify.isToken2022")

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (Hygiene.auditNamespace "LeanSVM.Verify.CpiPolicyAgaveToken2022.")

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (Hygiene.auditNamespace "LeanSVM.Verify.cpiPolicyAgaveToken2022")

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (Hygiene.auditNamespace "LeanSVM.Verify.isCollateralTokenFor_")

end LeanSVM.Verify
