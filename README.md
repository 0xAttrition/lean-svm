# `lean-svm` — Native Lean 4 → Solana sBPF v3 Optimizing Compiler Toolchain

> **⚠️ Educational & Research Purposes Only — Not Audited for Production Use**
>
> This software, compiler toolchain, formal proofs, and example programs are provided **strictly for educational and research purposes**. They have **not** undergone an independent third-party security audit and are **not** intended for production deployment or custody of real user funds. Formal proofs cover only the explicitly stated models and properties and do not guarantee the absence of bugs in unmodeled runtime boundaries, compiler passes, or downstream integrations. Use at your own risk — provided **"AS IS"** without warranty of any kind under the [Apache License 2.0](LICENSE).

`lean-svm` is a **native, zero-dependency Lean 4 to Solana SVM (sBPF) compiler toolchain** that compiles formally verified Lean 4 programs **directly from Lean's monomorphic LCNF IR into minimal Solana sBPF ELF64 (`.so`) bytecode** — with **zero heap allocations**, **no C runtime**, **no LLVM**, and **no external Lean dependencies**.

Write Solana on-chain programs in Lean 4, prove mathematical and state-model invariants (lamport conservation, constant-product $k' \ge k$, LTV solvency, monotonic Dutch price decay, overflow rejection) with **zero `sorry`, zero `bv_decide`, and strictly `[propext, Classical.choice, Quot.sound]` across all 1,899 theorems in the repository** (see [Axiom Footprint & Trust Boundaries](#formal-proofs-axiom-footprint--trust-boundaries) below), and compile Lean 4 entrypoints directly to sBPF v3 binaries that **beat hand-rolled `#![no_std]` Rust (`rustc` + LLVM 22 `-O3`)** on `.so` object size and compete closely on Compute Units (CUs).

---

## Benchmarks (Verified on Real LiteSVM `0.18.2` / sBPF v3)

### Head-to-Head: `lean-svm` (Lean 4, sBPF v3) vs Hand-Rolled `#![no_std]` Rust (Solana `rustc 1.95` / LLVM 22 `-O3 -C lto=fat -C strip=symbols`)

All Rust baselines are zero-dependency `#![no_std]` raw-pointer programs (leaner than Anchor and Pinocchio), compiled with Solana platform-tools `v1.58`, and executed on identical transactions in `litesvm`.

| Program | LeanSVM `.so` | Rust `-O3` `.so` | Size Advantage | LeanSVM CUs | Rust `-O3` CUs | Heap |
|---|---:|---:|---:|---:|---:|---:|
| **Noop** | **352 B** | 1,136 B | **3.23× smaller** | **2 CU** | 2 CU | 0 B |
| **Counter** (init / inc / add, owner+size hardened) | **1,256 B** | 1,696 B | **1.35× smaller** | **45 / 50 / 52 CU** | 27 / 32 / 37 CU | 0 B |
| **Vault** (3 accs + owner+alias+32B eq + `sol_log_`) | **1,952 B** | 2,304 B | **1.18× smaller** | **195 CU** | 177 CU | 0 B |
| **DutchAuction** (Token-2022 NFT + Clock + CPI + pinned IDs) | **7,832 B** | 12,984 B | **1.66× smaller** | **3,367 / 4,743 CU** | 3,167 / 4,806 CU | 0 B |

### Full Formally Verified DeFi & NFT Protocol Suite (SPL Token + SPL Token-2022 on LiteSVM)

| Program | Instructions | `.text` | Stack | Heap | `.so` Size | LiteSVM CUs | Formal Lean 4 Proofs |
|---|---:|---:|---:|---:|---:|---|---|
| [`Examples.Noop`](Examples/Noop.lean) | 2 | 16 B | 0 B | 0 B | **352 B** | 2 | `noop_always_succeeds` |
| [`Examples.Counter`](Examples/Counter.lean) | 115 | 920 B | 0 B | 0 B | **1,256 B** | 45 / 50 / 52 | `counter_increment_adds_one`, `counter_increment_overflow_rejected`, `counter_rejects_wrong_owner` |
| [`Examples.Vault`](Examples/Vault.lean) | 181 | 1,448 B | 0 B | 0 B | **1,952 B** | 195 | `vault_transfer_conserves_lamports`, `vault_rejects_insufficient_funds` |
| [`Examples.HashCheck`](Examples/HashCheck.lean) | 100 | 800 B | 56 B | 0 B | **1,304 B** | 413 | — *(syscall demo; NIST SHA-256 vectors proved in [`LeanSVM/Sha256.lean`](LeanSVM/Sha256.lean))* |
| [`Examples.Amm`](Examples/Amm.lean) (SPL + Token-2022) | 1,350 | 10,800 B | 384 B | 0 B | **11,136 B** | init 292, addLiq 4,761, swap 4,761, remLiq 4,779 | `amm_swap_preserves_k`, `amm_swap_never_drains_reserve` |
| [`Examples.Lending`](Examples/Lending.lean) (SPL + Token-2022) | 1,414 | 11,312 B | 384 B | 0 B | **11,648 B** | init 463, dep 1,812, bor 3,569, liq 5,084, rep 3,443 | `lending_repay_monotone`, `lending_healthy_cannot_be_liquidated`, `lending_initObligation_zero_inits_dirty_mem` |
| [`Examples.DutchAuction`](Examples/DutchAuction.lean) (Token-2022 NFT) | 937 | 7,496 B | 384 B | 0 B | **7,832 B** | create 3,367, buyNow 4,743 | `dutchPrice_bounded`, `dutchPrice_monotone` |
| [`Examples.BondingCurve`](Examples/BondingCurve.lean) (Token-2022 Mint/Burn) | 991 | 7,928 B | 304 B | 0 B | **8,264 B** | init 227, buy 5,032, sell 3,837 | `curve_buy_preserves_k`, `curve_sell_bounded_by_reserve` |

*(Notes: (1) For CPI programs, ~1,200–4,200 CUs of the transaction total come from the SPL Token / Token-2022 / System Program CPI executions themselves; LeanSVM program compute overhead is typically ~100–400 CUs. (2) Most `Examples/*` theorems prove properties of standalone `Nat` math helpers or `SvmState` helper functions rather than end-to-end equivalence of the compiled `entrypoint` binary — see Trust Boundaries below.)*

---

## Compiler Architecture

```
Lean 4 Source (.lean) + Kernel-Checked Proofs (Prop)
   │
   ▼  Lean 4 Elaborator & Kernel (erases all proofs, types, universes)
Lean 4 Monomorphic LCNF (`Lean.Compiler.LCNF.monoExt`)
   │
   ▼  LeanSVM.Compiler.Lower
      • Zero-cost erasure of `SvmState` ghost tokens, `Unit`, `Prop`
      • Scalar Replacement of Aggregates (SROA) for structs & slices
      • Unboxed `SvmStep` / `Option` / `Bool` / enums (0 heap objects)
      • Join-point continuation inlining (O(N) code size)
      • Tail-recursive functions → zero-call CFG loops
      • Call-site-count smart auto-outlining into 1-CU sBPF `call` functions
      • Automatic stack argument-packing for `> 5`-arg outlined helpers (up to 12 scalar params)
      • Reusable per-function out-pointer & arg-pack stack slots + high-water-mark frame reuse
   │
   ▼  LeanSVM.Compiler.Optimize (fixed-point SSA pipeline)
      • Copy & constant block-parameter propagation
      • SSA unsigned interval range analysis (`VRange`: safe `ALU32 → ALU64` promotion, redundant low-bit mask elimination, range-proven comparison/branch folding)
      • Constant folding & power-of-2 strength reduction (`mul/div/mod` → `lsh/rsh/and`)
      • Immediate operand folding (`binImm`, `storeImm` → `stdw`/`stw`/`sth`/`stb`) and constant-length `sol_memset_` inline expansion (`≤ 5` stores / `≤ 40 B`)
      • Address-offset & direct `r10` stack load/store folding (`[r10 - off]`)
      • Compare-and-branch fusion & operand flipping (`1 <= r` → `r >= 1`)
      • Local pure-ALU CSE, load-CSE, store-to-load forwarding, DCE, and interprocedural dead-helper elimination (`removeDeadHelpers`)
      • Constant-return AND variable-return exit-block tail-merging (eliminates hot-path error spills!)
      • Balanced O(log2 N) binary-search switch dispatch (`switchDispatchPass`)
      • Formally verified constant-edge & dispatch jump threading (`jumpThreadPass`) with strict SSA unique-def & live-param safety guards
   │
   ▼  LeanSVM.Compiler.RegAlloc
      • Loop-aware RPO block ordering + natural loop 10× use weighting
      • SSA constant rematerialization (`Loc.imm`, zero register pressure / zero spills)
      • Exact iterative backward `liveIn`/`liveOut` CFG liveness
      • Coalescing linear-scan allocator over sBPF `r0..r9` (`r6..r9` callee-saved across calls)
      • Lifetime-verified spill-slot recycling (0 stack bytes when no spills or stack buffers)
   │
   ▼  LeanSVM.Compiler.Validate (formally verified Translation Validator)
      • Mandatory post-optimize strict-SSA unique-def + CFG/call-target/shift-immediate check (`checkProgramCFG`, `checkFuncSSA`)
      • Mandatory post-RegAlloc allocation & live-range interference certificate (`checkAllocCert`)
      • Mandatory post-Peephole sBPF v3 legality verifier (`checkSbpfProgram` — forbids `SUB64_IMM`/`SUB32_IMM`, verifies all jump/call/stack bounds)
      • Certifies frame bounds (`≤ 4096 B`), spill-slot disjointness from user `stackAlloc` buffers,
        `r5` scratch safety, callee-saved call preservation, and pairwise live-range non-interference
   │
   ▼  LeanSVM.Compiler.CodeGen + LeanSVM.SBPF.Peephole
      • Commutative 2-address operand swapping (1 insn instead of 3)
      • Cycle-safe parallel register/stack edge moves + zero-cost no-op edge elision
      • Basic-block register value tracking (`bbValueTrackPass` across constants & stack slots)
      • Branch-over-jump inversion, jump-to-exit forwarding, `mov+ldx` folding, `lddw` shrinking
   │
   ▼  LeanSVM.SBPF.ELF
      • Direct sBPF v3 ELF64 `.so` linker & serializer (`e_flags = 3`, static syscalls, 0 relocations)
      • Zero-copy contiguous RO sections (`Section::Borrowed`); dynamic tables omitted when unused
      • Pure, timestamp-free, bit-for-bit reproducible ELF emission (`compileEntrypoint_deterministic` + CI `cmp -s`/`sha256sum` verification)
```

---

## Project Layout

- [`LeanSVM/Types.lean`](LeanSVM/Types.lean) — Zero-copy `Ptr`, `AccountView`, `ByteSlice`, `Err`, and Solana ABI v1 offsets
- [`LeanSVM/Sha256.lean`](LeanSVM/Sha256.lean) — Pure, zero-dependency FIPS 180-4 SHA-256 with kernel-checked NIST test vectors (`""`, `"abc"`, 56B multi-block)
- [`LeanSVM/Runtime.lean`](LeanSVM/Runtime.lean) — Pure functional `SvmState` verification model + `@[noinline]` hardware/syscall intrinsics (exact `sol_memcmp_`, full 40B `sol_get_clock_sysvar`, byte-exact `sol_sha256`, and Agave write-protected `sol_invoke_signed_c` with built-in SPL Token / Token-2022 / System Program CPI handler + universal frame & mutation proofs)
- [`LeanSVM/Input.lean`](LeanSVM/Input.lean) — Demand-driven zero-copy account cursor, inline/auto-outlined 32-byte `pubkeyEq`/`pubkeyCopy`, checked arithmetic
- [`LeanSVM/Math.lean`](LeanSVM/Math.lean) — Overflow-safe 128-bit `mulDiv64` / `mulDiv64Ceil` (fast 64-bit path + loop-free Knuth Algorithm D `div128` shared 128-bit fallback) & Newton `isqrt64`, with kernel-checked exact 128-bit arithmetic + memory-frame specs (`mul128_split_exact`, `div128_exact`, `mulDiv64_ok_spec`, `mulDiv64Ceil_ok_spec`)
- [`LeanSVM/CPI.lean`](LeanSVM/CPI.lean) — Zero-heap stack-allocated `sol_invoke_signed_c` CPIs for **SPL Token**, **SPL Token-2022** (`TransferChecked`, `MintTo`, `Burn`, `InitializeAccount3`), PDA signing, and `SystemProgram` (`Transfer`, PDA-signed `Allocate`, PDA-signed `Assign`), plus formally verified canonical program-ID pinning (`checkSystemProg`, `checkTokenProg`, `checkTokenOr2022Prog`) and dirty-memory zero-initialization (`zeroWords`, `zeroWords_exact`)
- [`LeanSVM/Verify/`](LeanSVM/Verify.lean) — Reusable pure-kernel formal verification library (`Memory`, `Pure`, `Specs` with `Std.Do`/`mvcgen` `@[spec]` Hoare triples, `Footprint` with `WritesWithin`/`ReadsWithin` non-interference & bounded loops, `Layout` with `ValidSerializedInput`/`parse1..8_valid` & `FieldSpan` `decide` disjointness, `Cpi` with enforced Agave ownership/caller-frame isolation + `defaultCpiHandler` safety/liveness specs incl. `TransferChecked` & `InitializeAccount3` + satisfiable `PdaListDistinct`/`PdaTargetSeedUnique`/`IsOffCurvePda` + pigeonhole refutation `not_global_pda_injective`, and `World` with unforgeable Account-Database `Chain`/`serializeTx`/`commitTx`/`ChainTrace` + `VaultLedgerTrace` CPI bridge)
- [`LeanSVM/SBPF/`](LeanSVM/SBPF/) — Native sBPF v3 ISA encoder, Murmur3-32 hasher, disassembler, peephole & value-tracking optimizer, and ELF64 `.so` linker
- [`LeanSVM/Compiler/`](LeanSVM/Compiler/) — `IR`, `Lower`, `Optimize`, `RegAlloc`, **`Validate`**, `CodeGen`, `Driver`, **`Certify`**, **`Proofs`**, **`LowerProofs`**, **`OptimizeProofs`**, **`OptimizeForwardProofs`**, **`OptimizeEndToEnd`**, **`ProgramRefinement`**, and **`CompileProofs`** (0 `sorry`, 0 `bv_decide`, strictly `[propext, Classical.choice, Quot.sound]`)
- [`.agents/skills/lean-svm-verification/SKILL.md`](.agents/skills/lean-svm-verification/SKILL.md) — Reusable agent & developer formal verification skill covering the 13-step ROI-ordered Solana verification methodology, anti-circularity & proof-hygiene rules, K=4 adversarial minority-leader bounds, the `svm_struct`/`svm_accounts`/Typed DSL howto (`references/`), and Section 5's modular proof architecture & build-reuse guide for proving fast at scale
- [`.agents/skills/svm-security-testing/SKILL.md`](.agents/skills/svm-security-testing/SKILL.md) — Reusable agent & developer security skill covering common SVM vulnerabilities (same-tx account revival, dirty-buffer init, owner/size/discriminator checks, spoofed `noop.so` CPIs, SPL/lamport self-transfer aliasing, share-pool inflation, and LiteSVM + `SvmState.mem` proof patterns)

---

## Formal Proofs, Axiom Footprint & Trust Boundaries

### Axiom Footprint (`Lean.collectAxioms` Exhaustive Audit)

Every single theorem across **both** core `lean-svm` and `equiv-asymmetric-svm` has **0 `sorry`**, **0 `bv_decide`**, **0 `Lean.ofReduceBool`**, **0 `Lean.trustCompiler`**, and **0 custom axioms** — 100% pure Lean 4 kernel proofs depending strictly on `[propext, Classical.choice, Quot.sound]`:

| Package / Layer | Theorems Audited | Axioms (`Lean.collectAxioms`) | `bv_decide` / `sorry` |
|---|---:|---|---:|
| Core `lean-svm` (`LeanSVM.*`, `Examples.*`) | **1,516** | **Pure kernel only**: `[propext, Classical.choice, Quot.sound]` | **0 / 0** |
| `equiv-asymmetric-svm` (`EquivAsymmetricSvm.*`, 16 modules) | **383** | **Pure kernel only**: `[propext, Classical.choice, Quot.sound]` | **0 / 0** |
| **Total Repository** | **1,899** | **Strictly `[propext, Classical.choice, Quot.sound]` (0 violations)** | **0 / 0** |

### What Is Proved vs. What Remains in the TCB

| Pipeline Stage | Verification Status | Evidence / Entry Points |
|---|---|---|
| **Post-Lowering Structural & ABI Gate** | **PROVED & ENFORCED (`--certify`)** | `certifyLoweredProg` + `certifyLoweredProg_sound` ([`OptimizeProofs.lean`](LeanSVM/Compiler/OptimizeProofs.lean)), enforced by `compileEntrypointCertified` |
| **Whole-Program SSA Optimizer (`Optimize.lean`)** | **PROVED & ENFORCED (`--certify`)** — removed from TCB! | `validateOptProgram` + `validateOptProgram_sound` ([`OptimizeEndToEnd.lean`](LeanSVM/Compiler/OptimizeEndToEnd.lean)) covering all 5 optimizer passes + `removeDeadHelpers` + exact `.rodata` and `stackAllocBytes` equality, verified 10/10 across `Examples.*` |
| **RegAlloc + CodeGen (`RegAlloc.lean`, `CodeGen.lean`)** | **PROVED & ENFORCED (`--certify`)** — removed from TCB! | `validateProgramRefinement` + `lowered_program_refines_asymmetric_svm_run` ([`ProgramRefinement.lean`](LeanSVM/Compiler/ProgramRefinement.lean), [`StaticProgramEquiv.lean`](equiv-asymmetric-svm/EquivAsymmetricSvm/StaticProgramEquiv.lean)) |
| **sBPF v3 ISA, Encoder, Syscalls, ELF64 Header** | **PROVED** against `asymmetric-research/lean-svm` | `SbpfV3EncodingEquiv`, `CompilerSemEquiv`, `RuntimeAndElfEquiv` |
| **Real Production-Path `SolanaM` End-to-End ELF Proof** | **PROVED** on real shipped 1,160-byte `.so` | `Examples.CertifiedCounter.entrypoint` compiled via real `Lower → Optimize → RegAlloc → CodeGen → Emit`, bit-for-bit matched to `prodElfBytes`, verified against `SolanaM.runEntry` across ALL inputs ([`ProductionCerts.lean`](equiv-asymmetric-svm/EquivAsymmetricSvm/ProductionCerts.lean), [`ProductionEndToEnd.lean`](equiv-asymmetric-svm/EquivAsymmetricSvm/ProductionEndToEnd.lean)) |
| **Non-Partial Fault-Freedom (Upgrading `.stuck => True`)** | **PROVED** (100% of reachable paths on shipped ELF) | `validateCfgRefinement_fault_free_halted` ([`LowerProofs.lean`](LeanSVM/Compiler/LowerProofs.lean)), `certified_full_pipeline_fault_free_svm_run` ([`FaultFreedom.lean`](equiv-asymmetric-svm/EquivAsymmetricSvm/FaultFreedom.lean)), and complete 100%-path CU-bounded non-partial fault-freedom (`≠ .fault`, `≠ .gap`, `= .exit` across ALL 15 reachable paths — `increment` 49 CU, `add` 51 CU, and all 13 rejection paths + universal `prod_elf_fault_free_all_1acc_paths`) directly on the shipped 1,160-byte ELF ([`ProductionFaultFreedom.lean`](equiv-asymmetric-svm/EquivAsymmetricSvm/ProductionFaultFreedom.lean)) |
| **Multi-Transaction `Svm.SlotBank` Preservation (`hOkPres` Discharged)** | **PROVED** with ZERO `hOkPres` assumption | `concrete_single_tx_preserves_counter_bank_inv` & `concrete_multi_tx_slotbank_counter_monotonicity` ([`ConcreteMultiTx.lean`](equiv-asymmetric-svm/EquivAsymmetricSvm/ConcreteMultiTx.lean)) wiring `Svm.executeTxn` + `Svm.serializeParameters` + `Svm.BpfRun.committed_slots` + `Svm.BankReadback` + `Svm.run` directly on the shipped 1,160-byte ELF |
| **SPL Token v1 CPI Runtime Model** | **PROVED** (hardened v1 model) | `Runtime.lean` & `CPI.lean` strictly enforce callee `SolAccountMeta.isWritable`/`isSigner` (rejecting null `metasPtr` and callee read-only mutations even when caller holds writable), `owner == TOKEN_PROGRAM_ID` (rejecting Token-2022 in the v1 handler), `data.size == 165`, `src.mint == dst.mint`, `state == 1` (initialized & not frozen `state == 2`), native wSOL `Burn` rejection & dual lamport+amount `Transfer`, delegate self-transfer allowance preservation & exhaustion clearing, and `InitializeAccount3` tail zeroing |
| **Meta-Level `Lean.Expr` Extraction (`Lower.lean`)** | **Remaining TCB** (for arbitrary unverified programs) | `Lower.lean` runs in Lean's `MetaM` monad; scalar/SROA primitives (`LowerProofs.lean`) and post-lowering well-formedness (`certifyLoweredProg`) are kernel-proved, and individual programs can close the gap directly as shown in `ProductionEndToEnd.lean` |
| **Whole-Pass `SBPF.peepholeOptimize`** | **Bypassed by `--certify`** (TCB in default builds) | Default `lean-svm build` runs `peepholeOptimize` for smaller/faster binaries; `--certify` skips it so shipped `.so` == certified pre-peephole ELF |
| **ELF64 Binary Serializer (`SBPF.emitElf`)** | **Verified per-binary via `Svm.Elf.load` + `Svm.verify`** | For arbitrary uninspected binaries, `emitElf` is in the TCB; for certified binaries, kernel-checked `Svm.Elf.load` + `Svm.verify = .ok ()` + `checkProgramBytesLoaded` removes `emitElf` from the TCB (`ProductionCerts.lean`, `PercolatorEndToEnd.lean`) |

### Detailed Verification Notes

1. **Certified Full-Pipeline Compilation (`Certify.lean`, `OptimizeProofs.lean`, `OptimizeEndToEnd.lean`, `ProgramRefinement.lean`):**
   - `compileEntrypointCertified` (`lake exe lean-svm build ... --certify` and `lake exe lean-svm certify`, verified **10/10** across all `Examples.*`) runs and enforces:
     1. `certifyLoweredProg rawProg = true` (post-lowering CFG/SSA/stack/ABI discipline),
     2. `validateOptProgram rawProg optProg optCert = true` (kernel-sound per-pass translation validation across all 5 optimizer passes + `removeDeadHelpers`),
     3. `validateProgramRefinement optProg entryCert helperCerts = true` (register allocation & sBPF v3 codegen refinement), and
     4. Skips unverified whole-pass `SBPF.peepholeOptimize` so the shipped `.so` is bit-for-bit identical to the certified pre-peephole ELF.
   - *(Reproducibility: `compileEntrypoint_deterministic` in [`LeanSVM/Compiler/Certify.lean`](LeanSVM/Compiler/Certify.lean) proves deterministic emission, cross-checked via `cmp -s` + `sha256sum` in [`scripts/build-and-test.sh`](scripts/build-and-test.sh).)*

2. **Local IR, ISA, CodeGen, and Optimizer Proofs ([`LeanSVM/Compiler/Proofs.lean`](LeanSVM/Compiler/Proofs.lean), [`OptimizeProofs.lean`](LeanSVM/Compiler/OptimizeProofs.lean)):**
   - **sBPF v3 ISA & Trap Semantics**: `pushEhdr_sbpf_v3_header_exact` (`e_flags = 3`), `pushRawInsn_roundtrip`, `sbpf_opcodes_disjoint`, `neg64_v3_sound`, `subImm_to_addImm_sound` & `subImm_minInt32_sound`, `execInsnChecked_divMod_zero_traps` & `execInsnChecked_ok_eq_execInsn`, `evalAlu32SBPF_fixup`, `checkSbpfProgram_forbids_subImm`, `checkProgramCFG_sound`, `checkFuncSSA_sound`, `checkAllocCert_stack_frame_sound`, `emitParallelLocMoves_sound`, `emitStmt_*_sound`, `VRange.*_sound`, `planMemsetStores_sound`, `removeDeadHelpers_sound`, and local peephole lemmas.

3. **Runtime Model & SPL Token v1 CPIs ([`LeanSVM/Runtime.lean`](LeanSVM/Runtime.lean), [`LeanSVM/CPI.lean`](LeanSVM/CPI.lean), [`LeanSVM/Math.lean`](LeanSVM/Math.lean)):**
   - `sysMemcpy` traps on overlapping `[dst, dst+len)` / `[src, src+len)` (`sysMemcpy_overlap_traps`, matching Agave `sol_memcpy_` `CopyOverlapping`).
   - `defaultCpiHandler` enforces real SPL Token v1 validation (`owner == TOKEN_PROGRAM_ID`, `data.size == 165`, `src.mint == dst.mint`, `state == 1` initialized & not frozen `state == 2`, owner OR valid delegate with `delegateOption == 1`, `delegate == authority`, `delegatedAmount ≥ amount` and exact delegated-amount decrement) alongside System Program (`Transfer`, `Allocate`, `Assign`) and legacy compatibility wrappers (`cpiTransferSplTokenLegacy`).
   - **Remaining CPI model abstractions**: Token-2022 extensions (`TransferFee`, `TransferHook`, etc.), SPL multisig authorities, and ed25519 off-curve PDA decompression (`cpiSignedBySeedsLoop` checks SHA-256 PDA derivation only).

- [`Examples/`](Examples/) — 9 Solana example programs (`Noop`, `Counter`, `CertifiedCounter`, `Vault`, `HashCheck`, `Amm`, `Lending`, `DutchAuction`, `BondingCurve`) + `CompilerRegression`
- [`svm-runner/`](svm-runner/) — Minimal-dependency LiteSVM (`0.18.2` / Agave `4.x`, sBPF v3) end-to-end test & Rust comparison benchmark runner
- [`benchmarks/`](benchmarks/) — Zero-dep `#![no_std]` hand-rolled Rust baseline programs

---

## Quick Start

```bash
# 1. Build SDK, compiler, and verify all Lean 4 formal proofs
lake build

# 2. Compile any Lean 4 entrypoint directly to a Solana sBPF v3 .so binary
lake exe lean-svm build Examples.Amm Examples.Amm.entrypoint -o build/amm.so

# Certified build (skips unverified whole-pass peephole so shipped .so == certified pre-peephole ELF):
lake exe lean-svm build Examples.Amm Examples.Amm.entrypoint -o build/amm.cert.so --certify
lake exe lean-svm certify Examples.Amm Examples.Amm.entrypoint

# Optional flags:
#   --certify      Emit exact certified pre-peephole ELF (skips unverified peephole)
#   --dump-ir      Print raw and optimized SbfIR
#   --dump-asm     Print generated sBPF v3 assembly

# 3. Run full build + compile + LiteSVM verification & head-to-head Rust benchmarks
./scripts/build-and-test.sh
```

---

## Consensus Equivalence to `asymmetric-research/lean-svm` (`equiv-asymmetric-svm/`)

To keep core `lean-svm` strictly zero-dependency, the machine-checked equivalence suite against [`asymmetric-research/lean-svm`](https://github.com/asymmetric-research/lean-svm) (rev `61170a60b7ce`, Firedancer/Agave consensus sBPF v3 + SVM runtime specification) lives in the standalone sub-package [`equiv-asymmetric-svm/`](equiv-asymmetric-svm/) (**0 `sorry`, 0 `bv_decide`, strictly `[propext, Classical.choice, Quot.sound]`**):

- [`EquivAsymmetricSvm/SbpfV3EncodingEquiv.lean`](equiv-asymmetric-svm/EquivAsymmetricSvm/SbpfV3EncodingEquiv.lean) — bit-exact `pushRawInsn` → `Svm.RawInstr.ofWord` → `Svm.decode .v3` roundtrip across all `LeanSVM.SBPF.Insn` variants, plus exact Murmur3-32 syscall hash equality (`hashSyscallName = Svm.symbolKey`) across all 23 Solana syscalls.
- [`EquivAsymmetricSvm/CompilerSemEquiv.lean`](equiv-asymmetric-svm/EquivAsymmetricSvm/CompilerSemEquiv.lean) — bridges `LeanSVM.Compiler.Proofs` (`evalAlu64`, `evalAlu32SBPF`, trap-aware `evalAlu64Checked`/`evalAlu32SBPFChecked` via `leanSvm_evalAluChecked_eq_svm_aluEval_v3`, `evalJmpCond`, `execInsn`, `execStraight`, `emitConst64`) and control-flow instructions (`ja`, `jccReg`, `jccImm`, `callSyscall`, `exit`) to `Svm.aluEval .v3`, `Svm.Cond.eval`, `Svm.step`, and `Svm.run`, using non-vacuous PC-indexed `SafeStraightSeqLoaded` (witnessed by `execStraight_refines_svmStepN_v3_nonvacuous`).
- [`EquivAsymmetricSvm/RuntimeAndElfEquiv.lean`](equiv-asymmetric-svm/EquivAsymmetricSvm/RuntimeAndElfEquiv.lean) — `pushEhdr` ↔ `Svm.Elf.Ehdr.read` (`v3` / SIMD-0189), static verifier acceptance under `Svm.verifyInstr` across valid emitted sBPF v3 instructions, and bit-exact `LeanSVM` ↔ `Svm.Memory` load/store agreement.
- [`EquivAsymmetricSvm/BountyEndToEndTransfer.lean`](equiv-asymmetric-svm/EquivAsymmetricSvm/BountyEndToEndTransfer.lean) — conditional transfer lemmas: (a) partial correctness (`Svm.run = .exit`) transferring `SvmState` invariants under `CompiledProgramRefines`, and (b) multi-tx `Svm.SlotBank` induction (`round4_compiled_bounty_inductive_impossibility`) discharging failed-tx rollbacks via `Svm.SlotBank.failed_txn_preserves_program` while taking `hOkPres` (successful `Svm.executeTxn` + `commit` preservation) as an explicit hypothesis.
- [`EquivAsymmetricSvm/LowerAndCfgEquiv.lean`](equiv-asymmetric-svm/EquivAsymmetricSvm/LowerAndCfgEquiv.lean) & [`EquivAsymmetricSvm/FullProgramEquiv.lean`](equiv-asymmetric-svm/EquivAsymmetricSvm/FullProgramEquiv.lean) — interprocedural, spill-aware, syscall/CPI-aware (`env → env'`), and `callLocal`-aware (4096 B call frames, callee-saved `r6..r9`) backend refinement onto `Svm.run` / `Svm.Conformance.observe` under non-vacuous PC-indexed `ProgramLoadedFull` (witnessed by `lowered_program_refines_nonvacuous`).
- [`EquivAsymmetricSvm/SolanaMToIrEquiv.lean`](equiv-asymmetric-svm/EquivAsymmetricSvm/SolanaMToIrEquiv.lean), [`EquivAsymmetricSvm/StaticBytecodeEquiv.lean`](equiv-asymmetric-svm/EquivAsymmetricSvm/StaticBytecodeEquiv.lean), & [`EquivAsymmetricSvm/StaticProgramEquiv.lean`](equiv-asymmetric-svm/EquivAsymmetricSvm/StaticProgramEquiv.lean) — static PC-indexed ELF bytecode contract (`ProgramBytesLoaded`), kernel-proved checker (`checkProgramBytesLoaded_sound`), and partial-correctness refinement (`Svm.run = .exit`) for the deep-embedded `SolanaProg` DSL under `WellFormedSvmMem` (`vasAdjust = false`, `input.size ≤ 1`) and `TraceSpillSafe`.
- [`EquivAsymmetricSvm/PercolatorEndToEnd.lean`](equiv-asymmetric-svm/EquivAsymmetricSvm/PercolatorEndToEnd.lean) — concrete kernel-checked partial-correctness proof (`vault_elf_verified_end_to_end`) compiling the deep-embedded `SolanaProg` example `vaultTransferProg` through `SBPF.emitElf` → `Svm.Elf.load` → `Svm.verify = .ok ()` → `ProgramBytesLoaded`.
- [`EquivAsymmetricSvm/FaultFreedom.lean`](equiv-asymmetric-svm/EquivAsymmetricSvm/FaultFreedom.lean) — explicit non-partial fault-freedom (`Svm.run ≠ .fault`, `≠ .gap`, `= .exit`) strengthening `.stuck => True` across `validateCfgRefinement`, the 4-stage certified pipeline (`certified_full_pipeline_fault_free_svm_run`), and static-bytecode (`StraightBytesAt`, `CmpDiamondLoaded`, `JumpEdgeLoaded`, `exit`) forward steppers.
- [`EquivAsymmetricSvm/ProductionArtifact.lean`](equiv-asymmetric-svm/EquivAsymmetricSvm/ProductionArtifact.lean), [`ProductionCerts.lean`](equiv-asymmetric-svm/EquivAsymmetricSvm/ProductionCerts.lean), [`ProductionEndToEnd.lean`](equiv-asymmetric-svm/EquivAsymmetricSvm/ProductionEndToEnd.lean), & [`ProductionFaultFreedom.lean`](equiv-asymmetric-svm/EquivAsymmetricSvm/ProductionFaultFreedom.lean) — **real production-path `SolanaM` end-to-end ELF verification** of `Examples.CertifiedCounter.entrypoint` (compiled via the real production pipeline to the shipped 1,160-byte sBPF v3 ELF, verified bit-for-bit identical to `compileEntrypointCertified`): kernel-checked `certifyLoweredProg` + `validateOptProgram` (36 pass steps, incl. `.rodata` & `stackAllocBytes`) + `validateProgramRefinement` + `Svm.Elf.load` + `Svm.verify = .ok ()` + `ProgramBytesLoaded`, universal monotonicity & exact equivalence to `SolanaM.runEntry` across ALL inputs (`prod_elf_matches_solanaM_all_inputs`), AND complete 100%-path CU-bounded non-partial fault-freedom across all 15 reachable paths (`increment` 49 CU, `add` 51 CU, all 13 rejection branches, and universal `prod_elf_fault_free_all_1acc_paths`).
- [`EquivAsymmetricSvm/ConcreteMultiTx.lean`](equiv-asymmetric-svm/EquivAsymmetricSvm/ConcreteMultiTx.lean) — **concretely discharges `hOkPres`** with ZERO `hOkPres` assumption: wires `Svm.executeTxn`, `Svm.serializeParameters` (flat ABI), `Svm.BpfRun.committed_slots`, `Svm.BankReadback`, and `Svm.run` on the shipped 1,160-byte production ELF to prove both single-transaction (`concrete_single_tx_preserves_counter_bank_inv`) and multi-transaction `Svm.SlotBank` trace monotonicity (`concrete_multi_tx_slotbank_counter_monotonicity`).

### Explicit Remaining Trust Boundaries

1. **Meta-Level Lean 4 LCNF Extraction (`Lower.lean`) for Arbitrary Unverified Programs**: `Lower.lean` extracts `Lean.Expr` / LCNF in Lean's `MetaM` monad. Post-lowering structural/ABI discipline is kernel-checked on every certified build (`certifyLoweredProg`), scalar/SROA primitives are proved in `LowerProofs.lean`, and individual production programs can close the `SolanaM` ↔ `rawProg` boundary directly (as demonstrated on `Examples.CertifiedCounter.entrypoint` in `ProductionEndToEnd.lean`).
2. **Whole-Pass `SBPF.peepholeOptimize` in Default Builds**: Default optimizing `lean-svm build` runs `peepholeOptimize`; use `--certify` (`compileEntrypointCertified`) to bypass it completely and ship the exact certified pre-peephole ELF.
3. **ELF64 Serializer (`SBPF.emitElf`) for Uninspected Binaries**: For arbitrary binaries not checked by `Svm.Elf.load` + `Svm.verify` + `checkProgramBytesLoaded`, `emitElf` remains in the TCB; for kernel-verified binaries (`ProductionCerts.lean`, `PercolatorEndToEnd.lean`), `emitElf` is removed from the TCB.
4. **External Solana Runtime, Token-2022 Extensions & Consensus**: Real Agave/Firedancer runtime, Token-2022 extensions (`TransferFee`, `TransferHook`, confidential transfers), SPL multisig, ed25519 off-curve PDA decompression, and consensus rules outside `asymmetric-research/lean-svm` remain external to the Lean model.

```bash
cd equiv-asymmetric-svm && lake build
```

---

## License & Disclaimer

Licensed under the [Apache License, Version 2.0](LICENSE).

This repository is experimental and provided **for educational and research purposes only**. Do not deploy compiled binaries or example programs to mainnet with real funds without thorough independent auditing and end-to-end verification.
