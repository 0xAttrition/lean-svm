# Proving Fast at Scale with `lean-svm`

A practical engineering guide for scaling formal verification of real Solana programs from 1k to 200k+ LOC while keeping incremental checks under ~5s, avoiding monolith bottlenecks, and enabling parallel small-model (e.g., Qwen4) proof generation.

---

## 1. Small-Model Sizing Forces Good Architecture

Size every leaf verification module so a **small, fast local prover** (e.g., 3B-active MoE like Qwen4) can hold the entire problem in working context:

| Budget | Target | Hard Split Trigger |
|---|---|---|
| Leaf proof file | **200–500 lines** | `>1,000` lines or `>60s` compile |
| Helper theorem (`private theorem`) | **<60–80 lines** | Approaching default 200k heartbeats |
| Single `lean` check latency | **1–10s** | `>30s` |

When a single file grows to 4,000+ lines, every review round pays 4–5 minutes of full-file recompilation. Splitting upfront turns a 5-round review from 25 minutes of compile wait into ~1 minute.

---

## 2. Wide, Shallow Import DAG

Structure every protocol verification suite as a **3-layer wide DAG**:

```
Layer 1 (Frozen Interfaces, <150 lines each):
  Assumptions.lean  |  Layout.lean  |  StepSpec.lean
          \                |               /
Layer 2 (Independent Leaf Proofs, 200-500 lines each, 0 overlap):
  OpGroupDeposit.lean | OpGroupTrade.lean | OpGroupLiquidate.lean | OpGroupExit.lean
          \                |               /
Layer 3 (Thin Glue & Aggregate Audit, <250 lines):
  Composition.lean  |  HygieneCheck.lean (single-pass auditNamespaces)
```

- **Never edit a hot upstream module** (imported by 10+ files) just to add one extra lemma for a downstream theorem. Put the extension in a sibling leaf module so **0 downstream files recompile**.
- **Never import umbrella modules** (like `MyProtocol.lean` or `HygieneCheck.lean`) inside leaf proof files.

---

## 3. Build & `.olean` Reuse

### 3.1 Isolated Parallel Worktrees (`cp -a`, Never `cp -al`)
Give each parallel worker an isolated git worktree with a warm `.lake/build`:
```bash
git worktree add --detach ../wt-task HEAD
mkdir -p ../wt-task/.lake
cp -a .lake/build ../wt-task/.lake/build   # NEVER cp -al: hardlinks corrupt concurrent builds
```

### 3.2 Reuse `.olean`s When Landing
When copying verified `.lean` files from a worktree rooted at `HEAD` back into the main checkout, copy their freshly built `.olean`/`.ilean`/`.c`/`.o` artifacts alongside them so the final `lake build --wfail` verifies in seconds instead of recompiling 30–50 downstream modules.

### 3.3 Cache `LEAN_PATH` Once in Prover Harnesses
Invoking `lake env lean` on every proof attempt adds ~1–2s of Lake startup overhead per call. Resolve the environment **once** at harness startup and call `lean` directly:
```python
LEAN_PATH = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=repo, text=True).strip()
LEAN_BIN  = subprocess.check_output(["lake", "env", "which", "lean"], cwd=repo, text=True).strip()
# Every check then runs in ~1-2s:
# [LEAN_BIN, "-DwarningAsError=true", str(file)] with env={..., "LEAN_PATH": LEAN_PATH}
```

### 3.4 Fast `--stdin` Slice Iteration
When iterating on one lemma inside an existing 500–1,500 line file, pipe the minimal header + target lemma into `lake env lean --stdin` (~2–3s) until it closes cleanly, then run ONE `lake build MyModule --wfail` at the end.

---

## 4. Single-Pass Aggregate Hygiene & `<1s` Pre-Review Gate

### 4.1 Single-Pass `Hygiene.auditNamespaces`
Never loop `Hygiene.auditNamespace` N separate times in an aggregate audit file (N scans of a large environment takes 15–20 minutes). Use **single-pass** `LeanSVM.Verify.Hygiene.auditNamespaces` instead (~20–30s for 150+ namespaces):
```lean
import LeanSVM.Verify.Hygiene
-- import all Verify leaf modules ...
#eval LeanSVM.Verify.Hygiene.auditNamespaces #[
  "MyProtocol.Verify.OpGroupDeposit.",
  "MyProtocol.Verify.OpGroupTrade.",
  "MyProtocol.Verify.Composition."
]
```

### 4.2 Run the SDK Pre-Review Gate (`<1s`)
Before launching builds or commit reviews, run the zero-dependency gate bundled in `lean-svm`:
```bash
python3 .lake/packages/lean-svm/scripts/verify_gate.py \
  --repo . \
  --hygiene MyProtocol/Verify/HygieneCheck.lean
```
This catches forbidden tokens (`sorry`, `admit`, `native_decide`, `bv_decide`, `maxHeartbeats`, `;`, `<;>`), line lengths `>120`, trailing whitespace, oversized leaf files (`>1,000` lines), and **stale/mismatched namespace prefixes** in `HygieneCheck.lean` in `<1s`.

---

## 5. Architect / Prover / Reviewer Throughput Loop

Use the bundled parallel small-model prover runner (`scripts/lean_prover.py`) with any OpenAI-compatible server (e.g., local vLLM Qwen4 at `http://localhost:8000/v1/chat/completions`):

```bash
python3 .lake/packages/lean-svm/scripts/lean_prover.py tasks.json \
  --repo . --out /tmp/prover_out \
  --agents 16 --lean-slots 16 --attempts 2 \
  --think-tokens 3000 --max-tokens 12000 --precheck
```

1. **Architect (frontier model):** design definitions/invariants, decompose into non-overlapping leaf modules or frozen theorem statements, and run `--precheck` (`sorry`-checks all statements in ~1.5s each before burning GPU/API tokens).
2. **Prover fleet (parallel small models, e.g., 8–16 local Qwen4 workers):**
   - Caches `LEAN_PATH` once at startup for ~1–2s `lean -DwarningAsError=true` checks.
   - Enforces zero warnings, zero style violations, and `[propext, Classical.choice, Quot.sound]` **inside the tool's `check` gate**.
   - Provides read-only `eval_lean` (`#check`/`#print`/`#eval`) so provers inspect exact lemma types instead of guessing.
   - Supports bounded thinking (`--think-tokens 3000`), `--act-first` stagnation bursts, cross-attempt best-attempt warm-start (`nerr <= 4`), early-stop after ~8 stagnant checks, and both single-theorem and `mode: "module"` leaf tasks.
3. **Dual read-only review:** audit every final diff for non-circularity, edge cases, and isolated negative tests (every negative fixture differs from a passing positive fixture by **exactly one** defect) before pushing.

### 5.1 Empirical Small-Model Swarm Sizing Rules (Qwen4-35B / Similar)
- **Target 10–40 line single-conclusion leaf lemmas:** crisp single-conclusion leaves solve in **5–20 seconds** at 75–100% pass rates (~500–970 theorems/hr on a single GPU). Split 5–7 conjunct bundles into individual leaves so the prover never stalls on the last conjunct.
- **Use named `structure`s, never deep `A ∧ B ∧ ...` `local notation` chains:** replacing a 20-way `∧` macro with named `structure` fields cuts per-check Lean latency up to **15×** (`15–26s` → `1.1s`), eliminates `.2.2.2.1` index guesswork, and shrinks error dumps 10×.
- **Tight exploration budgets (`5` before first `check`, `3` between checks, `1` on warm-start):** with 1–2s `lean` checks, compiler feedback beats passive grepping; tightening the explore cap gives 3× more `check` iterations per attempt and prevents burning 16/20 turns on `read_file`/`grep`.
- **Two-stage `check` gate (draft `sorry` feedback + post-Lean style cleanup) & strict header precheck:** enforce hard soundness tokens (`admit`, `axiom`, `native_decide`, `bv_decide`, `maxHeartbeats`, etc.) up front, run Lean in non-accepting **DRAFT CHECK** mode when `sorry` is present (so small models see real intermediate goals instead of blank rejections), run Lean + per-name `_root_.`-qualified `#print axioms` checks on best-effort regex-extracted non-private `theorem`/`lemma`/`def`/`abbrev` declarations (plus explicit `check_axioms` in module mode) *before* `;`/line-length checks (checking assembled indented model lines so `> 120` chars cannot slip in via 2-space proof indentation; trailing whitespace on model output is stripped prior to assembly), and grant up to **3 bonus cleanup turns** (plus `BEST[name]` caching at `nerr = 0`) whenever Lean verifies 0 errors and only style cleanup remains. `--precheck` also verifies every unique frozen header with `-DwarningAsError=true` before launching agents so an unused header variable never makes an entire wave unsolvable. Always still run `scripts/verify_gate.py` + `LeanSVM.Verify.Hygiene` on final committed modules.
- **Use `eval_lean` for scratch goal probes (`example ... := by ... trace_state` / `sorry`):** lets small models inspect intermediate tactic states and exact lemma types in ~1s without cluttering `check`.
- **Paste exact 10–25 line definitions/templates into `hint`, never weaker theorem headers:** small models spend 50%+ of their turns grepping if struct field names or helper signatures aren't in context; pasting the exact target struct/template triples solve rate. However, NEVER paste the `theorem weaker_name ... := by` signature line when you want the prover to reuse the *proof body* for a stronger conclusion — small models will call `weaker_name` and stall trying to bridge the weaker output.
- **Pre-resolve exact signatures with `"helpers"` and `"prints"` (`SIGCHECK`):** add `"helpers": ["Mod.lemma1", ...]` (`#check @...`) and `"prints": ["Mod.Struct", ...]` (`#print ...`) to task JSON entries. `lean_prover.py` batches one Lean query per unique header (~1–2s for 40+ items) and injects the exact resolved signatures directly into the prompt (`RESOLVED HELPER SIGNATURES`), eliminating exploration turns and enabling 1–2 check solves.
- **Draft-mode `trace_state` preservation:** in non-accepting **DRAFT CHECK** mode (0 errors with `sorry`), `lean_prover.py` preserves non-sorry `info:` output (e.g., `trace_state` / `#check`) so provers can inspect intermediate tactic goals before filling the remaining `sorry`s.
- **Keep leaf regression files small too:** append new compiler or protocol regressions into focused sibling modules (`<1,000` lines, ~5s rebuild) rather than growing a 4,000-line monolithic regression file that adds 2–3 min per iteration.
- **Chain Wave N into Wave N+1:** insert already-solved Wave-N lemmas into the frozen header of Wave N+1 so dependent theorems solve in 1 check (~1–2s).
- **Warm-start near-misses in theorem mode (`att > 0`, `nerr <= 4`):** `lean_prover.py` runs staged attempt rounds by default (opt out via `--parallel-attempts`) and in theorem mode automatically feeds the lowest-error previous attempt into the next attempt with an immediate-check budget (`1` explore before first `check`); when a short lemma repeatedly fails on all attempts, check whether the statement itself is false before retrying.
- **Never normalize frozen source:** strip trailing whitespace only on model-generated `helpers`/`proof`/`body`, keeping frozen `header`/`statement`/`footer` byte-identical.
