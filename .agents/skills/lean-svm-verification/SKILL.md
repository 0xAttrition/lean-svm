---
name: lean-svm-verification
description: >-
  Formal verification methodology and `LeanSVM.Verify` proof toolkit guide for
  Solana programs written in Lean 4 with `lean-svm`. Activate whenever writing,
  architecting, reviewing, or refactoring formal proofs for a `lean-svm` Solana
  program (e.g., DeFi protocols, vaults, AMMs, lending markets, escrows) to
  structure succinct, non-circular, kernel-pure proofs using `Std.Do`/`mvcgen`,
  `WritesWithin`/`ReadsWithin` footprints, `ValidSerializedInput`, `FieldSpan`
  disjointness, enforced CPI isolation, Account-Database `ChainTrace`, and
  `VaultLedgerTrace`.
---

# `lean-svm` Formal Verification Methodology & Proof Toolkit

Write **succinct, non-circular, fast-checking, pure-kernel Lean 4 proofs** directly over real `SolanaM` handlers (`Program.dispatch`), using `LeanSVM.Verify` instead of ad-hoc memory/monad boilerplate.

---

## 1. Non-Negotiable Anti-Circularity & Proof-Hygiene Rules

Apply these rules at **every** verification step:

1. **Minimal, auditable TCB (`Assumptions.lean`):** Hypotheses may ONLY be:
   - runtime-enforced SVM rules (account ownership, signers, writable flags, CPI privileges, SHA-256 PDA derivation, serialized input layout, atomic tx revert), and
   - named deployment facts (checked against mainnet state by a script: e.g., admin keys burned/zero, mint is classic SPL Token v1, immutable fee vaults).
   Keep all assumptions in a single `Assumptions.lean` file with a one-line justification each.
2. **Before naming an assumption, try to prove its negation:** A hypothesis that is false makes every theorem using it vacuous! For example, global SHA-256 PDA injectivity over infinite `List UInt8` is **provably false** by pigeonhole (`LeanSVM.Verify.not_global_pda_injective`). Always prefer finite computable distinctness (`PdaListDistinct`), Ed25519 curve separation (`IsOffCurvePda`), or fixed-target second-preimage resistance (`PdaTargetSeedUnique`).
3. **NEVER put conclusions in a step relation or `Valid` structure:** If a `Valid` struct or step inductive contains a field named `*Pres`, `*Bound`, or `*Delta`, the proof is circular. Every handler preservation property MUST be **proved** from the real `SolanaM` code.
4. **Compute ledger & spec values deterministically from state:** Never pass caller-chosen free variables for PnL, fees, balances, or vault deltas. Read actual SPL balances via `splBalance s vaultTok` or `ChainAcct.splAmount`.
5. **Never silently restrict the adversary:** Do not freeze prices, assume idle users, or fix position sets unless the restriction is explicitly named in the theorem identifier and docstring.
6. **Non-vacuity witness at every layer:** Always include a concrete witness running the *real* `dispatch` / handlers from a reachable genesis state (e.g., `init → deposit → trade → withdraw`, plus an unauthorized tx reverting atomically) — never use `fun _ => pure ()`.
7. **Strict pure-kernel axiom census:** Run `Lean.collectAxioms` on every headline theorem. Target **strictly `[propext, Classical.choice, Quot.sound]` ONLY** — 0 `sorry`, 0 `bv_decide`, 0 `native_decide`, 0 `Lean.ofReduceBool`, 0 `Lean.trustCompiler`, 0 custom axioms.
8. **Keep proofs fast and small:**
   - **Never raise `maxHeartbeats` or `maxRecDepth` above defaults.** If a proof needs more, split it or use `mvcgen` + `WritesWithin`.
   - Target **<5 s per lemma**, **<30 s per file**, one file per headline theorem + `Assumptions.lean` + `Composition.lean`.
   - Prefer `mvcgen` (`LeanSVM.Verify.Specs`) + write footprints (`WritesWithin`) + `FieldSpan` `decide` over manual `bind_ok_elim` chains and per-field frame lemmas.

9. **Hardened hygiene gate (`LeanSVM.Verify.Hygiene`):**
   - Run `Hygiene.auditNamespace "MyProtocol."` in CI: it fails on any **unconstrained / unused existential** (`∃ x, …` where `x` is never bound by an equation/relation) and on any axiom outside `[propext, Classical.choice, Quot.sound]`.
   - **NEVER use `decide +kernel` (or `native_decide`) on `SolanaM` / `dispatch` execution.** Concrete-execution `decide` is not a proof about the handler; prove universal symbolic statements (`mvcgen`, `svm_peel_all`, `handler_lift_*`) over arbitrary states/inputs. (`decide` stays fine for tiny closed facts: `FieldSpan` disjointness, constants.)
   - Zero warnings with `lake build --wfail` or `lake env lean -DwarningAsError=true <file>` for a single file.

### Proof-Driven Development (PDD) for ALL Smart Contract Bug Fixes

Apply this workflow to **ALL** smart contract bug fixes (and formal model fixes) — **both internally discovered AND especially externally reported** (NEVER trust external reporter patches without independent audit!):

1. **Independently audit from first principles:** Analyze the root cause and check for griefing, DoS, account aliasing, rounding, and cross-instruction edge cases. Never blindly apply an external patch.
2. **Prove the bug first:** Construct a concrete Lean counterexample / refutation theorem (e.g., an exploit witness violating the invariant, or `not_global_pda_injective` refuting a false assumption) AND a failing LiteSVM/sBPF exploit test reproducing the exact violation on the unfixed code.
3. **Implement the minimal clean-room fix:** Fix the root cause cleanly while preserving on-chain ABI compatibility where possible.
4. **Prove the invariant on the fixed code & re-run the exploit test:** Prove the safety/conservation invariant (`0 sorry`, strictly `[propext, Classical.choice, Quot.sound]`) on the fixed code and confirm the exact same LiteSVM/sBPF exploit test now rejects cleanly!

---

## 2. ROI-Ordered Solana Verification Checklist (13 Steps)

Work top-to-bottom. **Steps 1–6** catch the vast majority of real-world Solana exploits and should be done for every program. **Steps 7–9** complete the safety story. **Steps 10–13** add user-level bounds, liveness, and binary-level assurance.

| Priority | Step | What to Prove (Over Real `dispatch` / Handlers) | Key `LeanSVM.Verify` Tool |
|---|---|---|---|
| **Core (Do Always)** | **1. Dispatch completeness & admin surface** | Every opcode enumerated; unknown/short input errors cleanly; every privileged op is key-gated or always fails when admin key is zero. | `dispatchTag_preserves_of_handlers`, `parseAndDispatch_preserves` |
| **Core** | **2. Authorization** | Every write to a user-owned record requires that owner's signature (or an explicitly permissionless spec condition like unhealthy liquidation / stale wind-down). | `requireSigner_spec`, `requireKeyEq_spec`, `mvcgen` |
| **Core** | **3. Account validation & binding** | Owner program, discriminator/magic, exact size (`==`), canonical PDA bump & seeds, `has_one` cross-links, token mint/owner/program pinning, writable non-aliasing — **prove what the compared keys actually are**, not merely that a check ran. | `ValidSerializedInput`, `serializeTx_valid_input`, `slots_disjoint`, `data_disjoint`, `PdaListDistinct`, `PdaTargetSeedUnique`, `IsOffCurvePda` |
| **Core** | **4. CPI safety** | Every CPI target program ID pinned; PDA signer seeds match intended authority (unsigned CPIs pass no seeds); source/dest/amount bound to validated accounts; untrusted callees cannot touch our accounts. | `sysInvokeSignedC_preserves_caller_frame`, `sysInvokeSignedC_preserves_foreign_account_data`, `defaultCpiHandler_*_ok` (incl. `TransferChecked`, `InitializeAccount3`) |
| **Core** | **5. Arithmetic & rounding** | Zero unchecked overflow/underflow/div-by-zero/truncating casts; **every rounding favors the protocol** (one lemma per `mulDiv64` / `mulDiv64Ceil` site). | `checked{Add,Sub,Mul}64_spec`, `mulDiv64_spec`, `mulDiv64Ceil_spec`, `mulDiv64_exists_ok_iff` |
| **Core** | **6. Per-handler conservation (prices free)** | For every opcode: `Δ(splBalance vaultTok) = Δ(internal accounting)` and stock equation (e.g., `C+I+R+S+F ≤ V`) holds with oracle prices unconstrained. | `WritesWithin`, `VaultLedgerTrace`, `vaultLedger_of_splTransferChecked_{credit,debit}`, `vault_delta_eq_signed_transfers` |
| **Safety** | **7. Account lifecycle** | Init-once (from dirty memory); close writes permanent nonzero tombstone + zeroes body + drains lamports (no same-tx revival); realloc preserves layout. | `CPI.zeroWords_exact`, `WritesWithin.zeroWords`, `defaultCpiHandler_splInitializeAccount3_ok`, `FieldSpan` |
| **Safety** | **8. Oracle authenticity (DeFi)** | Feed owner & feed ID pinned; staleness, confidence, and clamp (`maxMoveBps`) enforced; stale oracle blocks risky ops while permitting exits. | `requireKeyEq_spec`, `getClockSlot_spec`, `ReadsWithin` |
| **Safety** | **9. Trace-level invariants & authorization** | Solvency against real `ChainAcct.splAmount` AND non-signer authorization hold across arbitrary interleaved target txs (with unforgeable on-curve `signers`), slot ticks, oracle updates, and unsolicited SPL donations (`V ≤ splAmount`). | `Chain`, `serializeTx_valid_input`, `serializeTx_isSigner_iff`, `ChainStep`, `ChainTrace`, `chainTrace_preserves`, `externalTx_pda_vault_non_debit` |
| **User / Liveness** | **10. Non-signer loss bounds** | Without owner's signature, user claim drops ONLY via spec mechanisms (PnL, funding, unhealthy liquidation, pro-rata ADL); idle-user immunity & cross-market non-interference. | `serializeTx_isSigner_iff`, `ReadsWithin.cross_market_noninterference`, `forRange_invariant` |
| **User / Liveness** | **11. Signed-tx bounds & economic spec** | Signed trade loses at most declared limits over the whole handler; LP share mint/redeem favors vault; insurance fronting bounded. | `mvcgen`, `mulDiv64_ok_spec`, `mulDiv64Ceil_ok_spec` |
| **User / Liveness** | **12. Liveness & DoS** | Single-signer exit succeeds with bounded CUs/accounts in any honest-leader slot; no state reachable during censorship blocks later exit; exits never fault. | `*_succeeds` specs, `defaultCpiHandler_*_succeeds`, `validateCfgRefinement_fault_free_halted` |
| **Binary** | **13. Binary-level assurance** | Certify production pipeline via `lean-svm certify` (or prove over `Svm.step`); pin `.so` SHA-256 and reproducible build command. | `lean-svm certify`, `validateProgramRefinement`, `EquivAsymmetricSvm` |

### Adversarial Minority Leader Model (DeFi Protocols: `K = 4` Slots)

A minority block producer controls 4 consecutive slots per rotation and can reorder, bundle, sandwich oracle updates, **censor** cranks/exits/oracle pushes, and skip slots (but cannot forge signatures, break atomicity, or arbitrarily jump consensus slots):

- **Safety theorems (Steps 1–9)** require **no change** as long as `ChainStep.tick` allows arbitrary slot jumps (`c.slot ≤ c'.slot`) and `externalTx` allows skipped oracle updates and arbitrary external account mutations (both built into `LeanSVM.Verify.World`).
- **K-slot oracle blackout bound (`T7`):** Prove via `Nat` arithmetic over clamp/margin parameters (`maxMoveBps` compounded over `K + 1 = 5` slots, `mmBps + maxMoveBps ≤ imBps`, `liqFeeBps ≤ mmBps`) + Step 8 frame that no healthy portfolio goes bankrupt within a `K`-slot blackout (`shortfall = 0`).
- **Toxic / informed flow edge bound (`T8`):** For AMMs/matchers, bound taker edge per fill and per window by `maxInv · max(0, Δ_max(maxFeedAge + K) − confPad − baseSpread)` using worst-of-two reference prices (`max(markP, feedP) + confPad` / `min(markP, feedP) − confPad`).
- **Censorship-resilient liveness:** State liveness as *"succeeds in any slot with an honest leader; no state reachable during censorship causes the exit to expire or reset cooldowns."*

---

## 3. Using `LeanSVM.Verify` (Succinct Proof Patterns)

Import the entire verification toolkit with a single line:

```lean
import LeanSVM.Verify
open LeanSVM LeanSVM.Verify Std.Do
```

### 3.1 Replace `bind_ok_elim` Chains with `Std.Do` / `mvcgen`

Every `SolanaM` primitive (`loadU*`, `storeU*`, `checkedAdd64`, `checkedSub64`, `checkedMul64`, `Math.mulDiv64`, `Math.mulDiv64Ceil`, `pubkeyEq`, `pubkeyCopy`, `requireSigner`, `requireWritable`, `requireNonDup`, `requireKeyEq`, `requireKeyNe`, `addU64At`, `subU64At`, `stackAlloc`, `getClockSlot`, `AccountView.*`) has a registered `@[spec]` Hoare triple in `LeanSVM.Verify.Specs`:

```lean
set_option linter.deprecated.syntax false in
theorem withdraw_guard_spec (ownerAcc vaultAcc : AccountView) (expectedOwner delta : UInt64)
    (s0 : SvmState) :
    ⦃fun s => ⌜s = s0⌝⦄
      (do
        requireSigner ownerAcc
        requireWritable vaultAcc
        requireKeyEq (AccountView.keyPtr ownerAcc) expectedOwner
        subU64At vaultAcc 88 delta)
    ⦃post⟨fun r s => ⌜s0.readU8 (ownerAcc + ABI.accIsSignerOffset) ≠ 0 ∧
                      s0.readU8 (vaultAcc + ABI.accIsWritableOffset) ≠ 0 ∧
                      readPubkey s0 (AccountView.keyPtr ownerAcc) = readPubkey s0 expectedOwner ∧
                      r.toNat = (s0.readU64 (vaultAcc + 88)).toNat - delta.toNat ∧
                      s = s0.writeU64 (vaultAcc + 88) r⌝,
          fun _ s => ⌜s = s0⌝⟩⦄ := by
  mvcgen
  all_goals simp_all [ExceptConds.entails, SPred.entails]
```

*(Note: in Lean 4.36, `mvcgen` emits a syntax deprecation warning while `vcgen` is still experimental; place `set_option linter.deprecated.syntax false in` directly above theorems using `mvcgen` for 0 warnings.)*

### 3.2 Replace Per-Field Frame Lemmas with `WritesWithin` + `FieldSpan`

1. Prove `WritesWithin (inSpan (AccountView.dataPtr acc) size) myHandler` once using combinators (`WritesWithin.bind`, `WritesWithin.of_pureM_any`, `WritesWithin.storeU64`, `WritesWithin.addU64At`, etc.).
2. Preserve ANY untouched account/field in 1 line via `WritesWithin.readU64_disjoint_span` / `WritesWithin.readPubkey_disjoint_span`.
3. For intra-struct fields at constant offsets, declare a `List FieldSpan`, prove `StructLayout.pairwiseDisjoint myLayout = true := by decide`, and discharge read-over-write goals in 1 line via `readU64_writeU64_field_disj` (passing `by decide` for `FieldSpan.disjoint`).

### 3.3 Typed DSL Guide (declare layouts once; get offsets, readers, frames & proofs for free)

`import LeanSVM.Verify` pulls in every `Typed*` module and `SvmPeel` + `TxCommitFrame`. **It does NOT import `MathAuto` or `Hygiene`** — add `import LeanSVM.Verify.MathAuto` / `import LeanSVM.Verify.Hygiene` explicitly. All modules live at `LeanSVM/Verify/<Name>.lean`.

| Module (`LeanSVM.Verify.*`) | Use it for |
|---|---|
| `TypedStruct` | `svm_struct` — typed account layout + generated accessors & refinement theorems |
| `TypedAccounts` | `svm_accounts` — declarative account checks/unpack + `TxSlotBundle` lifters (`check*`, `unpack1..8`) |
| `TypedArray` / `TypedArrayExt` | Fixed-stride slot arrays: `TypedArraySlot`, `readElem`/`writeElem`, `forEachSlot`/`foldSlots`/`findFirstSlot`, `updateSlotField*`, `findFirstSlotEarly`, `zeroWordsRun` |
| `TypedCpi` / `TypedCpiExt` | CPI framing: `cpi_preserves_other_slots`, SPL `TransferChecked`/System frames, program-ID pinning, `getClockSlotWithErr`, `callExternalSigned1/2/3` |
| `TypedIx` | Instruction-data decoders `ixReadU8/U16/U32/U64/OptU64/Pubkey` + readback |
| `TypedTrail` | Trailing-account unpackers `parseStrict{1..7}Trail`, `walkAccountsLoop`, `findAccountInTrail` |
| `TypedMath` | `checkedAdd64Err`, `satSub64`, `require{Le,Lt,Ne,Pos}64`, `mulDivFloor64`/`mulDivCeil64`, `bpsFloor64`/`bpsCeil64`, `clampMove64`, `kUpdate64` |
| `TypedProgram` | `svm_codec`, `TypedStructArray`, `readIx*`, `svm_dispatch`, SPL-CPI + struct lifters |

**Define an account (`svm_struct`)** — field types `u8 u16 u32 u64 pubkey` (or `UInt8…`/`Pubkey`); omit `@ off` for sequential auto-layout, or give explicit offsets. Disjointness/fit are checked by `decide` at declaration time:

```lean
svm_struct Vault where
  | magic  : u32    @ 0
  | amount : u64    @ 8
  | owner  : pubkey @ 16
```

Generates (for each field `f`): `Vault.size`, `Vault.fOff` (e.g. `Vault.amountOff`), `Vault.fieldSpans`, `Vault.fieldSpans_disjoint`, `Vault.fieldSpans_fit`, pure record `Vault`, `Vault.read s base`, `Vault.readBytes ba`, `Vault.toTypedArraySlot`, `Vault.write`/`write_writesWithin`; `SolanaM` accessors `get_f`/`set_f` (+ `add_f`/`sub_f` for `u64`; `ptr_f`/`copy_f`/`eq_f`/`require_f`/`require_ne_f` for `pubkey`); theorems `get_f_ok_iff`, `read_after_set_f`, `read_after_add_f`, `read_after_sub_f`, `read_after_copy_f`, `set_f_writesWithin`, `require_f_ok_iff`, `read_eq_of_mem_agree`, `read_eq_of_memStackOr`, `read_eq_of_structMemWrites`, `readBytes_eq_read_pre`, `readBytes_commitTx`. Frame lemmas take `hv : SpanValid base Vault.size` (get it from a `TxSlotBundle`/`ValidSerializedInput`). *(There is no `*_offsets_rfl` theorem: offsets are `abbrev`s, so `rfl`/`decide` unfold them.)*

Each generated getter, including `pubkey` getters, has a `LeanSVM.Verify.SvmPeel.PureOp (Vault.get_f base)` instance derived from its `get_f_ok_iff` theorem. Both `svm_peel` and `svm_peel_all` can peel these getters as written.

```lean
theorem deposit_spec (p d r : UInt64) (s s' : SvmState) (hv : SpanValid p Vault.size)
    (h : Vault.add_amount p d Err.arithmeticOverflow s = .ok r s') :
    Vault.read s' p = { Vault.read s p with amount := (Vault.read s p).amount + d } :=
  (Vault.read_after_add_amount p d r s s' hv h).1
```

**Declare instruction accounts (`svm_accounts`)** — there is no `TxAccounts` type; the DSL is `svm_accounts` + `TxSlotBundle`. Slot attributes (comma-separated): `signer`, `writable`, `executable`, `owned <size>`, `magic <u32>`, `uninit`, `dup_of <slot>`, each optionally followed by `err <code>`; 1..8 slots; `dupErr` default is `Err.invalidAccountData`:

```lean
svm_accounts DepositAccs (dupErr := ERR_ALIASED) where
  | payer : signer
  | vault : writable, owned Vault.size, magic VAULT_MAGIC err ERR_BAD_MAGIC
```

Generates `DepositAccs.unpack : Ptr → SolanaM (a0 × … × ixS × pid)` (use in the handler) and `DepositAccs.Bundle` + `DepositAccs.unpack_sound hB h` (from `AgaveTxBounds` and a successful `unpack` on `serializeTx …`, get `∃ u : Bundle …` with `u.vault_owner`/`u.vault_magic`/`u.payer_signer`/`u.matcherPrg_executable`-style facts and `a0 = u.tx.slotPtr 0`). Manual alternatives: `unpack1..8`, `mkStrictBundle`, `TxSlotBundle.lift_checkSigner/lift_checkWritable/lift_checkOwned/lift_checkMagic/lift_checkOwnedMagic/lift_disj_data`.

**Arrays / CPI / ix / trail / math / program** — copy-paste entry points (full list in the cheatsheet):

```lean
-- Arrays: one slot write leaves every other slot & outside bytes untouched
#check @readElem_writeElem_ne ; #check @arrayView_writeElem ; #check @updateSlotFieldU64
-- CPI: only callee-writable slots may change; all others preserved byte-for-byte
#check @cpi_preserves_other_slots ; #check @splTransferCheckedSigned_bundle_preserves_struct
#check @checkTokenProgWithErr ; #check @callExternalSigned1
-- Ix decode / trailing accounts / math
#check @ixReadU64 ; #check @parseStrict3Trail ; #check @walkAccountsLoop_spec ; #check @mulDivCeil64
-- Program glue: uniform codec + opcode dispatch
example : TypedStructCodec Vault := svm_codec Vault
-- def handler … := svm_dispatch op with | 0 => init … | 1 => deposit …
```

**Certify the real binary:** `lake exe lean-svm certify MyProtocol MyProtocol.entrypoint`, then `lake exe lean-svm build MyProtocol MyProtocol.entrypoint -o target/p.so --certify` (emits the certified pre-peephole ELF with structural + `.text` verification).

### 3.4 Proof Automation Toolkit

**A. Handler → account-database lift (`LeanSVM.Verify.TxCommitFrame`, `import LeanSVM.Verify`).** Turn a memory-level handler spec into exact post-`commitTx` readbacks:

- `TxSlotBundle c metas signers ix progId n` (in `LeanSVM.Verify`): the serialized slots as a verified bundle. Build with `AgaveConstructiveStep.ofBounds hBounds hKeysNodup` / `ofChainDataBounded`, `mkStrictBundle`, or `DepositAccs.unpack_sound`.
- `TxCommitFrame.SlotReadback b sPost i` / `readback_of_header`: committed slot `i` has `data = readByteArray sPost (b.dataPtr i) size`, original owner/executable; `.readStruct` / `.readStructAt` / `.readArray` give typed reads of the committed account.
- `handler_lift_cpiFree (hPre : sPre.mem = b.sPre.mem) (spec : ∀ s, handler sPre = .ok () s → MemStackOr sPre s (dirtyData b dirty)) hRun hw hAbsent : DataFrame b dirty sPost` — CPI-free handlers (prove `spec` with `WritesWithin`/`mvcgen`; `hw : ∀ j ∈ dirty, WritableSlot b j`, `hAbsent : CoversAbsentWritable b dirty`).
- `handler_lift_splTransfer (slots : TransferSlots b) (hPol : CpiPolicyAgave progId hCpi) … : TransferFrame … ∧ b.key slots.authority ∈ signers` — handlers containing one `CPI.tokenTransferChecked` (`spec` supplies `mid`/`after` states + prefix/tail `MemStackOr`); yields exact `source_amount = amount_before - amount`, `destination_amount`, `debit_le`, `credit_fits`. `splTransfer_of_memStackOr` is the same lift between two explicit phases; `splTransferSigned_of_memStackOr` is the PDA-signed variant; `handler_lift_cpiFree_withCpi` for a non-default CPI handler.
- `AgaveConstructiveStep.target_of_ok` / `target_of_ok_with_frame`: successful entrypoint run `prog ACC_MEM_LO b.sPre = .ok () sPost` ⟹ `ProgramAgaveStep` (feeds `ProgramAgaveTrace`/`ChainTrace`) + dirty-slot frame.

**B. Forward symbolic execution (`LeanSVM.Verify.SvmPeel`).** Replaces hand-written `bind_ok_elim` towers:

```lean
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel

example (acc : AccountView) (s s' : SvmState) (h : myHandler acc s = .ok () s') : … := by
  unfold myHandler at h
  svm_peel_all h     -- peels every linear step; guards appear as `hg`/`hc` facts, stores as `writeU*`
  svm_peel h         -- then split a general one-armed `if` (two goals: hc : c / hc : ¬ c)
```

- `PureOp m` (typeclass): purity of any `do`-prefix (`pure`, `bind`, `require`, `ite`, `dite`, all `load*`/`rawLoad*`, `AccountView.*`, `checked*64`, `requireSigner/Writable/NonDup`, `pubkeyEq`) is **synthesized by instance search** — no manual `PureM.bind …` terms.
- The generic pure step leaves a successful getter equation in the context. Use `Vault.get_owner_ok_iff` to rewrite its result to `(Vault.read s base).owner`.
- Peel lemmas: `bind_pureM_ok`, `bind_require_ok`, `bind_{load,rawLoad,store,rawStore}U{8,16,32,64}_ok`, `bind_checked{Add,Sub}64_ok`, `bind_ite_{require,pureM,unit}_ok`; **join-point** (`do`-notation `if c then a; rest else rest`) forms `ite_jp_require_ok`, `ite_jp_pureM_ok`, `ite_jp_unit_ok`.
- `svm_peel_step h` (one linear step, never branches), `svm_peel h` (one step, splits general `if`), `svm_peel_all h` (all linear steps; stops at a branch or an operation without a peel rule or `PureOp` instance).
- **Long handlers:** `svm_peel_all` tries ~30 alternatives per step. On very long handlers (50+ steps) do **head-dispatched peeling** instead — peel in chunks (`svm_peel_all` on a sub-`do` helper you factor out and `unfold` separately), or rewrite explicitly with the specific `bind_*_ok` lemma for the head step — so each `theorem` stays under the **default** 200k heartbeats. Never raise `maxHeartbeats`.

**C. UInt64 / DeFi arithmetic (`LeanSVM.Verify.MathAuto`; explicit `import LeanSVM.Verify.MathAuto`).**

- `u64_arith` tactic: rewrites every `UInt64` `< ≤ = + - * /`/literal in goal+hyps to `Nat` (exact `% 2^64` semantics), adds `x.toNat < 2^64` per atom, closes with `omega`. For wrapping products with big literals, discharge with `toNat_mul_eq` first.
- Bridges: `toNat_add_eq`/`toNat_sub_eq`/`toNat_mul_eq` (side-condition = no wrap), `toNat_div_eq`, `le_iff_toNat`, `lt_iff_toNat`, `eq_iff_toNat`.
- Checked-op `.ok` lifts (hypothesis `h : op … s = .ok r s'`): `checkedAdd64_lift`, `checkedSub64_lift`, `checkedMul64_lift` (exact `r.toNat` + no-wrap + `s' = s`); `mulDiv64_lift` (floor sandwich `q*d ≤ a*b < (q+1)*d`, needs `8 ≤ s.stackSp.toNat`), `mulDiv64_lift_fast`, `mulDiv64Ceil_lift` (ceil sandwich `a*b ≤ q*d < a*b + d`).
- Saturating ceil: `mulDiv64CeilSat`, `mulDiv64CeilSat_toNat`, `mulDiv64CeilSat_exact_iff` (`a*b ≤ (2^64-1)*d ↔ result = ⌈a*b/d⌉`).
- `Nat` algebra (`MathSpecs.ceilDiv` is the ceiling primitive): `ceilDiv_eq`, `le_ceilDiv_mul`, `ceilDiv_mul_lt`, `floorDiv_le_ceilDiv`, `ceilDiv_le_floorDiv_add_one`, `ceilDiv_mono`, `ceilDiv_le_iff`, `ceilDiv_mul_self`; pro-rata `prorata_floor_trunc`/`prorata_floor_ge`/`prorata_floor_value`; ratio preservation `ratio_preserved_add` (floor-minted shares) / `ratio_preserved_sub` (ceil-burned); ADL/rounding bleed `bleed_le_one`, `bleed_zero_of_dvd`, `bleed_eq_one_of_mod_pos`, `bleed_eq_zero_iff`, `bleed_units_le`, `bleed_mulDiv_le_one`.

**C2. Commit-coverage lifts & span/frame tactics (`LeanSVM.Verify.FrameAuto`; explicit `import LeanSVM.Verify.FrameAuto`).** Standalone import: it is **not** pulled in by `import LeanSVM.Verify` (it imports `TxCommitFrame` + `Hygiene` itself). Namespace `LeanSVM.Verify.FrameAuto`; `MemStackOr.{trans_union,weaken_or,readU8_disjoint,readU64_disjoint,readPubkey_disjoint,readStruct_disjoint}` are re-exported into `LeanSVM.Verify.MemStackOr`.

- `CommitCoverage b dirty : Prop` (`b : TxSlotBundle …`, `dirty : List (Fin n)`): dirty keys cover every absent-writable slot `commitTx` will materialize (works with prefix bundles). `CommitCoverage.covers : CommitCoverage b dirty → CoversAbsentWritable b dirty`; helpers `CommitCoverage.{fullBundle,materialized,materialized_facts,full_nonDup}`.
- `CleanAccounts b dirty sPost`: `∀ key ∉ dirtyKeys b dirty, (commitTx c metas signers sPost).accts key = c.accts key`.
- `lift_data_commit (hPre : sPre.mem = b.sPre.mem) (hFrame : MemStackOr sPre sPost (dirtyData b dirty)) (hw : ∀ i ∈ dirty, WritableSlot b i) (hCover : CommitCoverage b dirty) : CleanAccounts b dirty sPost ∧ ∀ i ∈ dirty, SlotReadback b sPost i` — data-only handler frame, independent of return value.
- `lift_spl_commit (slots : TransferSlots b) hPol hPre spec hRun hw hCover hCleanSrc hCleanDst : TransferFrame b dirty sPost slots amount ∧ b.key slots.authority ∈ signers` — one classic `CPI.tokenTransferChecked`; `hCover : CommitCoverage b (slots.source :: slots.destination :: dirty)`, and source/destination must be `∉ dirty`.

**C3. Forward symbolic execution & totality (`LeanSVM.Verify.ExecAuto`; explicit `import LeanSVM.Verify.ExecAuto`).** Standalone import (forward dual of `SvmPeel`, namespace `LeanSVM.Verify.ExecAuto`). Proves **totality + postcondition** (`ExecOk m s P := ∃ r s', m s = .ok r s' ∧ P r s'`) and **framed totality** (`ExecFramed m s W P`, threading `MemStackOr s s' W` and `s'.stackSp = s.stackSp`) without hand-rolled `bind_totP` / `Ctx` boilerplate:
- Combinators: `ExecOk.{pure,bind,of_eq,bind_of_eq,congr,mono,ite_true,ite_false,ite,dite,require,of_pureOp,forRange}` and `ExecFramed.{toExecOk,of_eq,of_writesWithin,pure,mono,bind,weaken,bind_union,of_pureOp,require,ite,stackRoom}`.
- Primitives: `exec_{rawLoad,load,rawStore,store}U{8,16,32,64}`, `exec_{load,store}Pubkey`, `exec_pubkeyCopy`, `exec_zeroWords`, `exec_checked{Add,Sub,Mul}64`, `exec_{add,sub}U64At`, `exec_mulDiv64`, `exec_mulDiv64Ceil`, `exec_{forRange,forU64}{,_budgeted}`, `exec_{readStruct,writeField}`.
- Tactics: `svm_step` (advance one `do` action on an `ExecOk` / `∃ r s', m s = .ok r s' ∧ …` goal, discharging trivial side conditions) and `svm_exec` (iterate `svm_step` through an entire straight-line `do`-block). Works automatically with every `PureOp` instance, including all `svm_struct` getters.

**C4. Multi-struct context framing & extended peeling (`LeanSVM.Verify.PeelFrameAuto`; explicit `import LeanSVM.Verify.PeelFrameAuto`).** Standalone import (namespace `LeanSVM.Verify.PeelFrameAuto`, imports `FrameAuto`, `SvmPeel`, `Hygiene`):
- Universal `SvmPeel.PureOp` instances for `parse0..9`, `parseIxOnly`, `parseStrict1..8`, `unpack1..8`, `checkSigner`/`Writable`/`Executable`/`Owned`/`Magic`/`OwnedMagic`/`Uninit`/`UninitErr`, `checkSystemProg`/`TokenProg`/`TokenOr2022Prog`, `pubkeyIsZero`, `requireKeyEq`/`Ne`, `loadPubkeyAt`, `readDataU*`, `readIxTag`/`U8`/`U64` + O(1) head-dispatched tactics `svm_peel_step_ext` / `svm_peel_ext_all`.
- Multi-struct disjoint frames (`StructFrame2`/`3`/`4`, `StructFrame*.of_bundle`) & stateful contexts (`FrameCtx2`/`3`/`4` with `.refl`, `.trans`, `.stackOnly`, `.upd1..4`, `.upd*_field`, `.preserves_outside`).
- Composable `StackStep` / `StackRoom` (re-exported to `LeanSVM.Verify.MathSpecs`) + `pubkeyCopy_{memStackOr,stackSp,stackStep,preserves_outside}` and `zeroWords_{memStackOr,memStackOr_span,stackSp,stackStep,preserves_outside}`.

**C5. Constructive Solana transaction & trace builder (`LeanSVM.Verify.TxBuilderAuto`; explicit `import LeanSVM.Verify.TxBuilderAuto`).** Standalone import (namespace `LeanSVM.Verify.TxBuilderAuto`, imports `ExecAuto`, `FrameAuto`, `Hygiene`):
- Metadata & bounds builders: `mkMetas`, `mkMetas_nodup`, `agaveTxBounds_of_slot_sizes`, `mkBundle`.
- One-call `serializeTx` readbacks on `TxSlotBundle`: `parseIxOnly_ok`, `parse1_ok`..`parse8_ok`, `nextCursor_chain_ok`, `slotHeader`, `readStruct`, `readIxByte`, `readIxWord`, `serializeTx_stackRoom`, `stackRoom`.
- `ExecOk` / `ExecFramed` → `ProgramAgaveStep` & `ProgramAgaveTrace` lifts: `agaveStep_of_execOk`, `agaveStep_of_execFramed`, `agaveTrace_snoc`, `agaveTrace_snoc_execFramed`, `agaveTrace_cons_execFramed`.
- Constructive ix & account builders: `mkIx1`, `mkIxU8`, `mkIxU8U64`, `mkIxU8U64U64` (`@[simp]` readbacks), `mkChainAcct`, `putChainAcct`, `setStructBytes`, `mkStructChainAcct`.

**C6. Account-DB multi-slot commit & CPI stack-buffer framing (`LeanSVM.Verify.WireAuto`; explicit `import LeanSVM.Verify.WireAuto`).** Standalone import (namespace `LeanSVM.Verify.WireAuto`, imports `FrameAuto`, `TypedCpi`, `SplTokenSpecs`, `Hygiene`):
- Multi-slot commit & coverage: `commit_dirty_and_clean`, `MultiSlotPost`, `DirtySlotSet.commit`, `lift_data_open` (`CleanView` without coverage proof), `commitCoverage_of_{readonly_or_mem,writable_present,present,slots}`, `CommitCoverage.mono`.
- Dirty-frame chaining: `MemStackOr.{to_dirty,chain_dirty,chain_dirty_mem,stack_then,then_stack}`, `dirtyData_subset_of_mem`.
- `CpiBufAuto` & read framing: `inAccMem`, `inAccMem_{sub,hdr_*,data,data_field,slot}`, `stackOnly_preserves_*`, `Avoids.{none,span,or,spans₂,spans₃,spans₄,clean_slot}`, `readU{8,16,32,64}_outside_writes`, `readPubkey_outside_writes`.
- Tactics: `svm_dirty_sub` (dirty-list widening/inclusion), `svm_acc_read` (read equality / `AccMemUnchanged` / `HdrEq` across up to 8 frame hops), `svm_wire_commit` (`MultiSlotPost`/`DataFrame`/`CleanAccounts`/`CleanView` lift with automatic side-condition discharge).
- Geometry: `slotSize`, `WithinSlot b i p w`, `slots_disjoint`, `slot_{base_span,subspan,data_subspan,data_span,spanValid}`, `account_stack_disjoint`, `fields_disjoint`, `base_field_disjoint`, `not_dirtyData_of_clean_slot`, `*_noWrap` pointer lemmas; field frames `{storeU64,storeU8,storePubkey}_preserves_other_field`, `addU64At_frame`, `subU64At_frame`.
- **`svm_disj`** closes `spansDisjoint …`, `¬ inSpan …` and `¬ dirtyData b dirty x` goals from local hyps (`b.nonDup i = true`, `i ≠ j`, `SpanValid`, bounds on `off.toNat`, `i ∉ dirty`). **Use `Fin n` slot indices (`i j : Fin n`) with their local `nonDup`/`≠` proofs** — it then works cleanly; a bare `Nat` slot literal may need an explicit `Fin` index (`⟨k, hk⟩`) so `b.nonDup`/`i ≠ j` hyps match.
- **`svm_frame`** closes `AccMemUnchanged`, `MemStackOr` (union/trans/weaken), and read-equality goals (`readU8`/`readU64`/`readPubkey`/`TypedStructCodec.read`/`svm_struct` `X.read`) from local `MemStackOr` frames and successful single-field writes (`storeU64`/`storeU8`/`storePubkeyAt`/`addU64At`/`subU64At`); calls `svm_disj` internally.

```lean
import LeanSVM.Verify.FrameAuto
open LeanSVM LeanSVM.Verify LeanSVM.Verify.FrameAuto
example {c metas signers ix progId n} {b : TxSlotBundle c metas signers ix progId n} (i j : Fin n)
    (hi : b.nonDup i = true) (hj : b.nonDup j = true) (hne : i ≠ j) :
    spansDisjoint (b.slotPtr i.val) 8 (b.slotPtr j.val) 8 := by svm_disj
```

**C7. Whole-handler stack-boundary framing, step bundling & fast peel (`LeanSVM.Verify.HandlerAuto`; `import LeanSVM.Verify` or `import LeanSVM.Verify.HandlerAuto`).** Namespace `LeanSVM.Verify.HandlerAuto` (imports `PeelFrameAuto`, `TypedStruct`, `MonadPres`, `Cpi`, `Hygiene`):
- `MemBelowSpOr s s' W` (`MemBelowBoundOr s.stackSp.toNat`): bytes at/above the live `stackSp` outside `W` are unchanged. Step lemmas `{rawStore,store}U{8,16,32,64}_belowSp`, `addU64AtErr_belowSp`, `subU64AtErr_belowSp` (over `subU64At … err`), `pubkeyCopy_belowSp`, `zeroWords_belowSp`, `stackAlloc_belowSp`, `mulDiv64_belowSp`, `cpi_belowSp`, `sysInvokeSignedC_belowSp`, each returning `MemBelowSpOr ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot` (the allocators return `s'.stackSp.toNat ≤ s.stackSp.toNat` under a room hypothesis). Every one has a general `_belowBound` form. **Writes into a buffer carved by `stackAlloc` lie below the ORIGINAL `s0.stackSp`, not the intermediate one — prove them with `_belowBound (bound := s0.stackSp.toNat)` and chain with `StepFrame.trans_anchor`.**
- `StepFrame W s s'` (`mem`, `spLe`, `slotEq`) with `.refl/.trans/.weaken/.trans_anchor/.of_step/.of_pureM/.of_store*/.of_pubkeyCopy/.of_zeroWords/.of_stackAlloc/.of_if/.read_disjoint/.room_mono`; `StackOnlyStep s s'` (`W = ∅`) with `.to_stepFrame/.trans/.preserves_acc`.
- `svm_peel_fast h` / `svm_peel_fast_step h`: head-constant-dispatched peel (one hash lookup per step, no `first | …` search and no typeclass fallback, so 35+ step handlers stay within default heartbeats). Keeps every guard (`require` condition, `checkExecutable` payload, …) as `hg` and every parser result equation as `hp`; unsupported head ⇒ `svm_peel_fast_step` fails, `svm_peel_fast` stops. Prefer it over `svm_peel_ext_all` for long chains; both now keep `checkExecutable`'s guard.
- `if_op_dispatch` / `opDispatch_ok`: multi-opcode `if op == k then h_k else …` splitting.
- Hygiene v3: `auditNamespace` also rejects `omega`-closable tautologies (`∃ x, x % 2 < 2`) and unused proof binders over closed tautologies (`∃ _h : 0 = 0, True`); genuine `∃ _h : P, Q` preconditions stay allowed.

**C8. Multi-struct layout synthesis, `Lean.Meta` field readback & pure math (`LeanSVM.Verify.StructFrameAuto`; explicit `import LeanSVM.Verify.StructFrameAuto`).** Standalone import (namespace `LeanSVM.Verify.StructFrameAuto`, imports `TypedStruct`, `HandlerAuto`, `WireAuto`, `MathAuto`, `Hygiene`):
- `svm_layout_ctx Ctx (a : StructA) (b : StructB) (c : Ptr, size := 16)` (2–6 spans): auto-generates `structure Ctx`, `valid_<name>`, `above_<name>`, `inAccMem_<name>`, pairwise `disj_<a>_<b>` + symmetric `disj_<b>_<a>`, `disj_inSpan_<a>_<b>`, and `preserves_<target>_of_write_<writer>` / `_belowSp` (`AccMemUnchanged` from `MemStackOr` / `MemBelowSpOr`).
- `svm_raw_read` & `svm_field_eq` (`Lean.Meta` tactics): walk backward through raw `writeU*`/`storeU*`/`storePubkeyAt`, `svm_struct` `set_<f>`, `MemStackOr`, `MemBelowSpOr`, `MemBelowBoundOr`, `StepFrame`, `memEqOutside`, and `AccMemUnchanged` to close read-after-write, disjoint-offset, cross-struct, and full `S.read s' p = { S.read s p with f := v }` goals in one line.
- `PureMathAuto`: kernel-proved floor/ceil/conservation/bps lemmas (`mul_div_add_mul_div_le`, `sub_floor_mul_ge`, `ceil_mul_div_ge`, `sum_conserved_of_transfer`, `bps_scale_le`, `bps_complement_sum`, `sat_sub_add_cancel_of_le`, `u64_add_sub_cancel`, `div_le_of_mul_le`, `le_div_of_mul_le`) + `svm_nat_div` / `u64_div_bounds` tactics.

**C9. Forward symbolic transaction evaluator & `AgaveStep` compiler (`LeanSVM.Verify.TxForward`; explicit `import LeanSVM.Verify.TxForward`).** Standalone import (namespace `LeanSVM.Verify.TxForward`, imports `TxBuilderAuto`, `WireAuto`, `PeelFrameAuto`, `ExecAuto`, `Hygiene`):
- `TxExecState W m s r t` / `TxExecution W m s P`: rich forward execution certificates threading `MemStackOr`, `spGe`/`StackRoom`, `slotEq`, `clockUnixTs`, and `clockEpoch` across all `fwd_*` primitive combinators (`fwd_parse*`, `fwd_unpack*`, `fwd_load/store*`, `fwd_check*`, `fwd_checked*64`, `fwd_mulDiv64`, `fwd_pubkeyCopy`, `fwd_zeroWords`, `fwd_stackAlloc`, `fwd_getClock*`, `fwd_dispatch_eq`).
- `svm_fwd_step` / `svm_fwd` (`using [h1, h2]`): O(1) hash-table `Lean.Meta` forward symbolic evaluator stepping `SolanaM` goals (`m s = .ok r s'`, `∃ t, …`, `ExecOk`, `ExecFramed`, `TxExecState`, `TxExecution`).
- `svm_tx_step b [dirty […]] [using […]]`: end-to-end `ProgramAgaveStep` compiler tactic going through the real `ProgramAgaveStep.targetTx` (`AgaveTxBounds` + `CommitCoverage` + `MultiSlotPost` + `CleanAccounts`).
- `fwd_to_agaveStep` / `fwd_to_agaveTrace_{snoc,cons}` + `commitSlot_read{U8,U16,U32,U64,Pubkey,Struct,StructAt}` / `commitSlot_{dataSize,meta}`: direct committed-slot ByteArray readbacks without manual `sliceBytes`/`Array.ofFn` unfolding.

**C10. `Lean.Meta` symbolic execution & BFS auto-framing engine (`LeanSVM.Verify.SymExec`; explicit `import LeanSVM.Verify.SymExec`).** Standalone import (namespace `LeanSVM.Verify.SymExec`, imports `PeelFrameAuto`, `WireAuto`, `MathAuto`, `TypedStruct`, `Hygiene`):
- `WSpan a n x` (exact mod-`2^64` write footprint requiring no no-wrap side condition on stores; `WSpan.iff_inSpan` converts back), `MemBelowBoundOr`, `MemBelowSpOr`, `SymFrame W s s'` (`mem`, `spLe`, `slotEq`) with `.refl`/`.trans`/`.weaken`/`.to_memStackOr` + `of_*` primitive frames + `*_preserved` read lemmas + 90 guard-preserving `step_*` eliminators.
- `svm_symexec h [n] [using [rule | def]] [with hF hS]` / `svm_symexec_step h` (`+split` for undecided branches): O(1) hash-table `TacticM` engine stepping `SolanaM` hypotheses forward, preserving every guard, naming intermediate states `s₁, s₂, …`, and accumulating `hframe : SymFrame …` + `hstack : StackStep …` at ~1/4 default heartbeats on 25-step handlers.
- `svm_frame_close`: BFS transitive frame-chainer over local `SymFrame`, `MemStackOr`, `MemBelowSpOr`/`BoundOr`, `memEqOutside`, `AccMemUnchanged`, `HdrEq`, and exact state equations — closes N-step read preservation, read-after-write, `svm_struct`/codec reads, `accKey`/`accOwner`, and frame inclusion in one line.

**C11. Constructive Solana execution and Agave traces.** Use `svm_fwd_run` to construct a successful
handler run from input facts and `svm_constructive_tx` for the committed transaction or trace.
Register program-specific success theorems with `@[svm_fwd_rule]`. The classic SPL Token
`TransferChecked` rules supply exact balances and an account-memory frame for either signer mode.
See [§28. ConstructiveAuto](references/constructive-auto.md) for checked examples.

**C12. Bounded `UInt64` loops.** `LeanSVM.Verify.LoopAuto` gives downward-measure induction, frame, read-only
check/fold, stride-mutation and forward-execution principles for `go (i n : UInt64)` loops, with the
`svm_loop_eqs`, `svm_loop_frame`, `svm_loop_check`, `svm_loop_inv` and `svm_loop_fwd` tactics.
See [§30. LoopAuto](references/loop-auto.md) for checked examples.

**C13. Transaction environments and handler wiring.** Bundle exact serialized preconditions
with `TxEnv` and add commit geometry with `AgaveTxEnv`. Use `svm_peel_prefix run with valid`
for fast kernel proof construction over account parsers, cursors, and guards. A
`ValidSerializedInput` proof or a prefix `TxSlotBundle` supports duplicate suffix metas.
Use `svm_peel_accounts` for named cursor equalities, `svm_peel_cpi` for decoded calls and
writeback frames, and `svm_wire_handler` for a successful entrypoint and its Agave commit.
See [§29. TxEnv and DispatchAuto](references/dispatch-auto.md) for checked examples.

**C14. Whole-struct `svm_struct` lemmas.** Every `svm_struct S` also generates `S.read_congr`,
`S.read_of_disjoint_write`, `S.set_f_read`, `S.set_f_writesWithin_field`, `S.zero`, and, when
`S.size % 8 = 0`, `S.zeroWords_read`. `svm_struct_update`, `svm_pres_close`, `svm_field_eq`, and
`svm_frame_close` chain `S.read_after_set_f`, `S.read_eq_of_mem_agree`, and `S.zeroWords_read` instead
of unfolding every field of `S.read`, so a 35-field record closes in under 1,500 heartbeats.
`StructFrameAuto` now imports `StructUpdateAuto`.
See [§27. StructUpdateAuto](references/struct-update-auto.md) for checked examples.

**C15. SPL transfers and Token-2022 guards.** `LeanSVM.Verify.SplTransferAuto` gives one post-state
spec for every classic SPL `TransferChecked` path (distinct, self, delegated, native wSOL; signed and
unsigned; `open` it to activate the scoped `svm_symexec` rules) and exact TLV extension-rejection
guards for Token-2022 accounts and mints. See [§32. SplTransferAuto](references/spl-transfer-auto.md)
for checked examples.

**C16. Multi-account step frames.** `LeanSVM.Verify.AccountFrameAuto` replaces per-program frame
records, walls and step bundles. It provides `StepFrame W k s s'` (memory outside `W` above `stackSp`,
stack spend `k`, slot), `AccRegion`, `WallOf` and `DisjointSpans`, and bridges to `commitTx`. Use
`svm_step_compose` to chain steps, including `svm_symexec` accumulators, and `svm_wall_sub`,
`svm_disjoint_spans` and `svm_within` for footprint and disjointness goals.
See [§31. AccountFrameAuto](references/account-frame-auto.md) for checked examples.

**C17. Chain transaction commits.** Use `LeanSVM.Verify.TxCommitAuto` to unpack a successful
`executeChainTxn`, then lift a data-only frame to typed record, byte, SPL and account database
observations with `svm_commit_wire`. See [§33. TxCommitAuto](references/tx-commit-auto.md) for checked examples.

**D. Hygiene gate.** `import LeanSVM.Verify.Hygiene`, then in a CI file:

```lean
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "MyProtocol.")
```

Fails on unconstrained existentials and non-`[propext, Classical.choice, Quot.sound]` axioms. For witness records, also `Hygiene.auditRecordLinkage` / `auditRecordLinkageMulti` / `auditWitnessStructures` (every non-exempt field of a witness structure must be projected/constrained). See `LeanSVM/Verify/HygieneCheck.lean` for the SDK's own run. Rules: no `decide +kernel` on `SolanaM`/dispatch execution, no heartbeat bumps, `-DwarningAsError=true`.

### 3.5 Module Map & Full API Reference

See [`references/api-cheatsheet.md`](references/api-cheatsheet.md) for the complete symbol-by-symbol API reference (§1–7 core modules; §8–25 Typed DSL, `TxCommitFrame`, `SvmPeel`, `MathAuto`, `Hygiene`, `FrameAuto`, Token-2022, `ExecAuto`, `PeelFrameAuto`, `TxBuilderAuto`, `WireAuto`, `HandlerAuto`, `StructFrameAuto`, `TxForward`, `SymExec`). Core modules:
- `LeanSVM.Verify.Memory` — `Pubkey`, SPL Token v1 constants/accessors, `inSpan`/`spansDisjoint`/`memEqRange`/`memEqOutside`, stack discipline.
- `LeanSVM.Verify.Pure` — `PureM` combinators & instances for all read-only primitives & `Input.parse*`.
- `LeanSVM.Verify.Specs` — `LawfulMonad SolanaM`, `WP`/`WPMonad`, `_ok_iff`/`_succeeds`, `@[spec]` triples.
- `LeanSVM.Verify.Footprint` — `WritesWithin`, `ReadsWithin`, `cross_market_noninterference`, `forRange`/`forRange_triple`/`forU64`/`natCountdown_invariant`.
- `LeanSVM.Verify.Layout` — `ValidSerializedInput`, `slots_disjoint`, `data_disjoint`, `parse1..8_valid`, `requireNonDup_at`, `FieldSpan`/`StructLayout`.
- `LeanSVM.Verify.Cpi` — `sysInvokeSignedC_preserves_caller_frame`, `sysInvokeSignedC_preserves_foreign_account_data`, `defaultCpiHandler_*_{ok,succeeds}` (incl. `splTransferChecked`, `splInitializeAccount3`, `systemTransfer`, `systemAllocate`, `systemAssign`), `not_global_pda_injective`, `PdaListDistinct`/`pdaListDistinct_sound`, `PdaTargetSeedUnique`/`pda3_target_seed_unique`, `IsOffCurvePda`/`offCurve_ne_onCurve`/`offCurve_not_in_signers`.
- `LeanSVM.Verify.World` — `executeTxn`, `dispatchTag_preserves_of_handlers`, Account-Database `Chain`/`ChainAcct`/`TxAccMeta`/`serializeTx`/`serializeTx_valid_input`/`serializeTx_isSigner_iff`/`commitTx`/`executeChainTxn`/`ChainStep`/`ChainTrace`/`chainTrace_preserves`/`externalTx_pda_vault_non_debit`, `VaultLedgerTrace`/`vaultLedger_of_splTransferChecked_{credit,debit}`/`vault_delta_eq_signed_transfers`.

### 3.6 Token-2022 and Transfer Hooks

- `LeanSVM.Token2022.findExtensionOffset` walks the initialized TLV region and rejects a truncated entry even after a match. `requireSafeMintTlv` checks the canonical Token-2022 owner, extended mint type, and custody policy. Base-only mints need a separate path.
- Import `LeanSVM.Verify.Token2022Specs` to `svm_peel` the three read-only guards. Use `requireSafeMintTlv_rejects` with an `ExtensionAt` witness and `requireTransferringFlag_spec` for the one-byte extension 15 flag. The module runs its own hygiene audit.
- In a hook `Execute`, check `requireTransferringFlag` on the source before applying policy. Bind the mint and the program-owned configuration to the transfer. `Examples.TypedTransferHook` stores its configuration in the mint's validation PDA after the empty Execute meta list.
- `splTransferCheckedWithExtra` forwards caller-resolved metas and CPI privileges in order. Use `writeTransferExtraAccount` for each slot. Apply `TypedCpi`’s `cpi_preserves_other_slots` to the invocation with a dirty set covering all writable forwarded metas. Use the real Token-2022 program in LiteSVM for nested hook execution.

---

## 4. Verification & Audit Runbook

Run all four checks before merging any proof PR (plus `Hygiene.auditNamespace "MyProtocol."`, §3.4-D):

```bash
# 1. Clean build (must have 0 errors, 0 warnings, 0 sorry)
lake build --wfail

# 2. Axiom census (must report 0 violations outside [propext, Classical.choice, Quot.sound])
lake env lean --stdin <<'EOF'
import MyProtocol.Composition
import Lean
open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  let allowed : Std.HashSet Name := Std.HashSet.ofList [`propext, `Classical.choice, `Quot.sound]
  for (n, info) in env.constants.fold (init := #[]) (fun acc n info => acc.push (n, info)) do
    if n.toString.startsWith "MyProtocol." then
      if let .thmInfo _ := info then
        let extra := (← collectAxioms n).toList.filter (!allowed.contains ·)
        if !extra.isEmpty then throwError s!"Disallowed axioms in {n}: {extra}"
  IO.println "Axiom census PASSED (strictly [propext, Classical.choice, Quot.sound])"
EOF

# 3. Per-file / per-lemma timing check (target <5s/lemma, <30s/file)
lake env lean -Dprofiler=true MyProtocol/T1Conservation.lean

# 4. Certified sBPF v3 ELF build + LiteSVM adversarial tests
lake exe lean-svm certify MyProtocol MyProtocol.entrypoint
lake exe lean-svm build MyProtocol MyProtocol.entrypoint -o target/my_protocol.so --certify
```

- **§38 Share-Pool & Delayed-Exit Math (`LeanSVM.Verify.SharePoolMath`):** [references/share-pool-math.md](references/share-pool-math.md) — virtual-offset ERC-4626 pricing, directed rounding, donation locks, interleaved `SharePoolTrace` cash floors, and `ExitReceipt` cooldown invariants.
- **§36 Straight-Line Handler Body Stepper (`LeanSVM.Verify.HandlerStepAuto`):** [references/handler-step-auto.md](references/handler-step-auto.md) — `svm_peel_body`, `svm_step_one`, and `@[svm_step_spec]` symbolic stepping for guards, loads, checked math, and struct writes (226 hb on 15-step handlers).
- **§37 Fixed-Stride Struct-Array & Scan Lens (`LeanSVM.Verify.TypedArrayAuto`):** [references/typed-array-auto.md](references/typed-array-auto.md) — `ArrayLayout`, `StructArrayLens`, O(1) element/header write framing, and backward+constructive `forAll`/`findFirst`/`count`/`fold` scans (1,136 hb combined 8×64B benchmark).
- **§34 Constructive Multi-Tx Chain Traces (`LeanSVM.Verify.ConstructiveChainAuto`):** [references/constructive-chain-auto.md](references/constructive-chain-auto.md) — `ChainTxSetup` (360 hb 8-acc), `constructive_agave_step`, `ConstructiveChainTrace`, `svm_chain_fwd`, `svm_agave_chain`, `svm_dirty_frame`, and `svm_raw_close`.
- **§35 Generic `invokeSigned` & `CreateAccount` PDA CPIs (`LeanSVM.Verify.CpiInvokeAuto`):** [references/cpi-invoke-auto.md](references/cpi-invoke-auto.md) — key-resolved account metas, `ixData` extraction, PDA signer seeds, `invokeSigned_spec` (831 hb), and `createAccount_pda_spec` (244 hb).
- **§40 Multi-Program CPI→Chain Composition (`LeanSVM.Verify.CpiChainStepAuto`):** [references/cpi-chain-step-auto.md](references/cpi-chain-step-auto.md) — `CalleeContract`, `CalleeFaithfulWitness`, `compose_caller_callee_step`, and interleaved `MultiProgTrace` (1,000 hb benchmark).
- **§39 Checked `UInt64`/`Int64` Refinement Normalizer (`LeanSVM.Verify.UInt64ArithAuto`):** [references/u64-arith-auto.md](references/u64-arith-auto.md) — `svm_u64_norm`, `svm_u64_arith`, `BiasedU64`, and exact `Nat`/`Int` checked-op + floor/ceil division bridges (437–1,353 hb).
- **§41 Generic Agave multi-account handler wiring** covers checked slot descriptors, typed pre/post reads,
  signed SPL writeback and finite ledger sums. [HandlerWireAuto](references/handler-wire-auto.md)

---

## 5. How to Prove Fast at Scale (Modular Architecture, Build Reuse & Small-Model Throughput)

Full copy-pasteable guide: [references/scale-proving.md](references/scale-proving.md) · Bundled SDK tools: `scripts/verify_gate.py` (`<1s` CI/pre-review gate) & `scripts/lean_prover.py` (parallel small-model Lean prover).

Size every proof unit for a **small, fast prover** (e.g., local Qwen4 / 3B-active MoE). Small-model sizing forces clean module boundaries, minimal import cones, fast incremental builds, and high review velocity.

### 5.1 Strict Unit Sizing & DAG Layering (No Monoliths)
- **Leaf file budget:** **200–500 lines**, **`<15s`** `lean` check. Hard split trigger: any file crossing **1,000 lines** or **60s** compile time MUST be split before further iteration — never eat repeated 4–5 min monolithic rebuilds.
- **Declaration budget:** keep every `private theorem` / helper **<60–80 lines** so nothing approaches Lean's default 200k heartbeat cap.
- **Wide, shallow import DAG (never deep chains):**
  - Separate tiny frozen **interface/spec files** (`Defs` / `Types` / `Layout`, `<150` lines) from **proof leaf files** (`OpGroupA`, `OpGroupB`, `OpGroupC`, each importing ONLY the interface + primitives it actually needs) and a **thin glue file** (`Composition`, `<200` lines).
  - Never add new proofs to a heavily-imported upstream module (`TypedToken2022Vault`, `LowerABIEndToEnd`, etc.) when a leaf sibling module can prove the extension with **0 downstream recompiles**.
  - Minimize transitive imports per leaf: avoid pulling in umbrella modules (`Percolator.lean`, `TypedHygieneCheck.lean`) from leaf proofs.

### 5.2 Build & `.olean` Reuse Across Worktrees and Pushes
- **Copy warm `.lake/build` into worktrees with `cp -a` (NEVER `cp -al`):** hardlinked `.olean`s corrupt concurrent `lake build`s; `cp -a` gives each isolated worktree a warm cache in seconds with zero cross-talk.
- **Preserve `.olean`s on landing:** when merging a worktree rooted at `HEAD` back into the main checkout, copy the newly built `.olean`/`.ilean`/`.c`/`.o` artifacts alongside the `.lean` files so final `--wfail` push verification reuses warm builds instead of recompiling 30–50 downstream modules.
- **Cache `LEAN_PATH` once for prover harnesses:** run `lake env printenv LEAN_PATH` / `LEAN_SRC_PATH` / `which lean` **once** at harness startup and invoke `lean -DwarningAsError=true` directly (~1–2s per check vs spawning `lake env` repeatedly).
- **Slice-iterate before full build:** while editing a medium file, check individual lemmas in ~2–3s via `lake env lean --stdin` on a minimal prefix + target slice; run full `lake build --wfail` ONCE at the end of a round.
- **Defer whole-repo gates to release:** run `<1s` style + namespace-registration + doc-anchor checks and targeted module `lake build --wfail` per commit; run full-repo aggregate audits (using single-pass `Hygiene.auditNamespaces`, seconds instead of looping `auditNamespace` N times) and full ELF/LiteSVM suites once at milestone/release time.

### 5.3 Architect / Prover / Reviewer Split (Max Throughput)
- **Frontier architect:** design definitions, invariants, shared `LeanSVM.Verify` abstractions, and slice work into **non-overlapping** leaf modules or frozen theorem statements (`sorry`-prechecked in parallel before spending GPU tokens).
- **Small-model prover fleet (parallel fan-out, e.g. 8–16 concurrent Qwen4 workers):**
  - Enforce the full gate inside `check` (`0 sorry`, `0 admit`, `0 warnings`, `0 ;`/`<;>`, lines `<=120`, trailing whitespace, strictly `[propext, Classical.choice, Quot.sound]`, `Hygiene.auditNamespace`).
  - Use bounded thinking (`--think-tokens 3000 --max-tokens 12000` or `--act-first` with 1 think burst on stagnation), early-stop after ~8 stagnant checks, and `--min-proof-chars 0` (never penalize short micro-proofs).
  - Give workers read-only `#check`/`#print`/`#eval` (`eval_lean`) so they inspect exact signatures instead of guessing.
- **Dual read-only commit review:** review every final diff for soundness, non-circularity, edge cases, and isolated negative regressions before pushing.


