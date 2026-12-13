#!/usr/bin/env python3
"""Parallel small-model Lean 4 proof & modular-leaf runner for lean-svm projects.

Works with any OpenAI-compatible chat-completions endpoint (e.g., local vLLM Qwen4 on
`http://localhost:8000/v1/chat/completions`, or hosted endpoints via `--api` / `--model`).

Key optimizations for high-throughput proving at scale:
1. Resolves `lake env printenv LEAN_PATH` / `LEAN_SRC_PATH` / `which lean` ONCE at startup
   and invokes `lean -DwarningAsError=true` directly (~1-2s per check vs spawning `lake env`).
2. `--precheck` typechecks every frozen theorem statement with `sorry` before spending GPU/API
   tokens so signature typos fail in ~1.5s.
3. Zero-tolerance mechanical gate inside `check`: rejects `sorry`, `admit`, `axiom`,
   `native_decide`, `bv_decide`, `maxHeartbeats`, `maxRecDepth`, `dbg_trace`,
   `mkPrivateNameCore`, `ofReduceBool`, `trustCompiler`, `;`/`<;>` (unless `--allow-semicolon`),
   lines > 120 chars, trailing whitespace, any Lean warning, and any axiom outside
   `{propext, Classical.choice, Quot.sound}`.
4. Read-only `eval_lean` (`#check` / `#print` / `#eval`) against the frozen header so small
   models inspect exact lemma signatures instead of guessing.
5. Supports both single-theorem tasks (`header` + `statement`) and small leaf-module tasks
   (`mode: "module"` with `header`, optional `footer`, and `check_axioms`).
6. Cross-attempt best-attempt warm-start on subsequent staged attempts (`att > 0`, `nerr <= 4`),
   staged attempt rounds, bounded thinking + `--act-first` stagnation bursts, and early-stop.
"""
import argparse
import asyncio
import json
import os
import pathlib
import re
import subprocess
import sys
import time
import urllib.request

FORBIDDEN_HARD = re.compile(
    r"\b(admit|axiom|native_decide|bv_decide|maxHeartbeats|maxRecDepth|"
    r"ofReduceBool|implemented_by|extern|unsafe|opaque|trustCompiler|"
    r"set_option\s+debug|dbg_trace|mkPrivateNameCore)\b"
)
SORRY_RE = re.compile(r"\bsorry\b")
OK_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

SYSTEM_THEOREM = """You are an expert Lean 4 proof engineer working in PURE LEAN 4 CORE (NO Mathlib!).
Rules:
- Never use Mathlib tactics (`split_ifs`, `set`, `linarith`, `nlinarith`, `ring`, `norm_num`) or `lemma` (use `theorem`).
- Zero-tolerance gate: NO `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `maxHeartbeats`, `maxRecDepth`,
  `dbg_trace`, `;`, `<;>`, trailing whitespace, or lines > 120 chars.
  (Put `all_goals` on a new line instead of `<;>`, and put sequential tactics on separate lines instead of `;`.)
  NEVER pass `sorry` to `check` — if you want to inspect intermediate goal types with `sorry`, use `eval_lean`!
- Use `let x := e` (not `set`), `show P from pf` (no comma before `from`), `ite_eq_left`/`ite_eq_right` (not `if_pos`/`if_neg`).
- Keep proofs succinct and modular: extract small `<60`-line `private theorem` helpers in `helpers` if needed.
- You must prove ONE theorem whose statement is frozen. Do not emit `import` in `helpers` or `proof`.
- Call `grep`/`read_file`/`eval_lean` briefly to verify exact lemma signatures, then call `check` early and iterate on Lean errors.
- Pass ONLY the tactic body in `proof` (no leading `by`)."""

SYSTEM_MODULE = """You are an expert Lean 4 proof engineer writing a small modular leaf file (<= 400 lines) in PURE LEAN 4 CORE (NO Mathlib!).
Rules:
- Never use Mathlib tactics or `lemma` (use `theorem`).
- Zero-tolerance gate: NO `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `maxHeartbeats`, `maxRecDepth`,
  `dbg_trace`, `;`, `<;>`, trailing whitespace, or lines > 120 chars.
  (Use `all_goals` on a new line instead of `<;>`, and separate lines instead of `;`.)
  NEVER pass `sorry` to `check` — use `eval_lean` to inspect intermediate goal types!
- Keep every theorem/def small (<80 lines), clean, and pure-kernel (`[propext, Classical.choice, Quot.sound]`).
- Do NOT write `import` in `body` (all imports/namespace are in the frozen header).
- All required declarations listed in the task prompt MUST appear with exact matching types.
- Call `grep`/`read_file`/`eval_lean` briefly to inspect exact signatures, then call `check` early and iterate."""

TOOLS_THEOREM = [
    {"type": "function", "function": {
        "name": "grep",
        "description": "grep -rnE pattern over a repo path (dir or file). Max 60 lines.",
        "parameters": {"type": "object", "properties": {
            "pattern": {"type": "string"}, "path": {"type": "string"}
        }, "required": ["pattern"]}}},
    {"type": "function", "function": {
        "name": "read_file",
        "description": "Read lines [start, start+count) of a repo file (1-based, count <= 200).",
        "parameters": {"type": "object", "properties": {
            "path": {"type": "string"}, "start": {"type": "integer"}, "count": {"type": "integer"}
        }, "required": ["path"]}}},
    {"type": "function", "function": {
        "name": "eval_lean",
        "description": "Run read-only #eval / #check / #print queries or scratch `example ... := by ... trace_state` / `sorry` goal probes against the frozen header (30s timeout).",
        "parameters": {"type": "object", "properties": {"code": {"type": "string"}}, "required": ["code"]}}},
    {"type": "function", "function": {
        "name": "check",
        "description": "Compile with Lean: helpers inserted before frozen theorem; proof is tactic body after `:= by`.",
        "parameters": {"type": "object", "properties": {
            "helpers": {"type": "string"}, "proof": {"type": "string"}
        }, "required": ["proof"]}}},
]

TOOLS_MODULE = [
    TOOLS_THEOREM[0], TOOLS_THEOREM[1], TOOLS_THEOREM[2],
    {"type": "function", "function": {
        "name": "check",
        "description": "Compile the module body (appended after frozen header) with Lean + full style/axiom gate.",
        "parameters": {"type": "object", "properties": {"body": {"type": "string"}}, "required": ["body"]}}},
]


class RunnerConfig:
    repo: pathlib.Path = pathlib.Path.cwd()
    read_roots: list[pathlib.Path] = []
    lean_env: dict[str, str] = {}
    lean_bin: str = "lean"
    api: str = os.environ.get("PROVER_API", "http://localhost:8000/v1/chat/completions")
    model: str = os.environ.get("PROVER_MODEL", "qwen")
    api_key: str = ""
    think: bool = True
    max_tokens: int = 12000
    think_tokens: int = 3000
    budget: int = 120000
    max_turns: int = 35
    max_stagnant: int = 8
    act_first: bool = False
    lean_timeout: int = 60
    allow_semicolon: bool = False
    max_line_len: int = 120
    send_think_kwarg: bool = True


CFG = RunnerConfig()
SOLVED: set[str] = set()
BEST: dict[str, dict] = {}
STATS: dict[str, int] = {}


def init_lean_env(repo: pathlib.Path, extra_roots: list[str]):
    CFG.repo = repo.resolve()
    roots = [CFG.repo, CFG.repo / ".lake" / "packages"]
    for r in extra_roots:
        p = pathlib.Path(r).resolve()
        if p.exists():
            roots.append(p)
    CFG.read_roots = roots
    elan_bin = os.path.expanduser("~/.elan/bin")
    base_env = dict(os.environ, PATH=f"{elan_bin}:{os.environ.get('PATH', '')}")
    lp = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=CFG.repo, env=base_env, text=True
    ).strip()
    sp = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_SRC_PATH"], cwd=CFG.repo, env=base_env, text=True
    ).strip()
    lean_which = subprocess.check_output(
        ["lake", "env", "which", "lean"], cwd=CFG.repo, env=base_env, text=True
    ).strip()
    CFG.lean_bin = lean_which or "lean"
    CFG.lean_env = dict(base_env, LEAN_PATH=lp, LEAN_SRC_PATH=sp)


def resolve(path: str) -> pathlib.Path:
    if os.path.isabs(path):
        p = pathlib.Path(path).resolve()
    else:
        p = (CFG.repo / path).resolve()
        if not p.exists():
            for r in CFG.read_roots:
                cand = (r / path).resolve()
                if cand.exists():
                    p = cand
                    break
    if not any(str(p).startswith(str(r.resolve())) for r in CFG.read_roots):
        raise ValueError("path outside allowed repo roots")
    return p


def t_grep(pattern: str, path: str = ".") -> str:
    p = resolve(path)
    r = subprocess.run(
        ["grep", "-rnHE", "--include=*.lean", pattern, str(p)],
        capture_output=True, text=True, timeout=30
    )
    lines = [l.replace(str(CFG.repo) + "/", "") for l in r.stdout.splitlines()]
    out = "\n".join(l[:300] for l in lines[:60])
    return (out + (f"\n... ({len(lines)} matches total)" if len(lines) > 60 else "")) or "no matches"


def t_read(path: str, start: int = 1, count: int = 120) -> str:
    p = resolve(path)
    lines = p.read_text().splitlines()
    start = max(1, int(start))
    count = max(1, min(200, int(count)))
    seg = lines[start - 1:start - 1 + count]
    return "\n".join(f"{start + i}: {l[:400]}" for i, l in enumerate(seg)) + f"\n[file has {len(lines)} lines]"


def soundness_check(code: str) -> str | None:
    if re.search(r"^\s*import\s+", code, re.M):
        return "REJECTED: do not write `import`; all imports are in the frozen header."
    bad = FORBIDDEN_HARD.search(code)
    if bad:
        return f"REJECTED: forbidden token `{bad.group(0)}`"
    return None


def format_check(code: str) -> str | None:
    for idx, line in enumerate(code.splitlines(), 1):
        if not CFG.allow_semicolon and (";" in line):
            return f"line {idx} contains `;` (replace `by a; b` with multiline `by\\n  a\\n  b` or `all_goals`): {line[:100]}"
        if len(line) > CFG.max_line_len:
            return f"line {idx} has length {len(line)} > {CFG.max_line_len} (wrap to <= {CFG.max_line_len} chars): {line[:100]}..."
        if line != line.rstrip():
            return f"line {idx} has trailing whitespace"
    return None


def style_check(code: str) -> str | None:
    err = soundness_check(code)
    if err:
        return err
    if SORRY_RE.search(code):
        return "REJECTED: forbidden token `sorry` (remove all sorries to finish)"
    ferr = format_check(code)
    if ferr:
        return f"REJECTED: {ferr}"
    return None


def strip_trailing(text: str) -> str:
    return "\n".join(l.rstrip() for l in text.splitlines())


def assemble_theorem(task: dict, helpers: str, proof: str) -> str:
    body = "\n".join("  " + l.rstrip() if l.strip() else "" for l in proof.strip("\n").splitlines())
    parts = [task["header"]]
    if helpers.strip():
        parts.append(strip_trailing(helpers.strip()))
    parts.append(f"{task['statement']} := by\n{body}\n")
    return "\n\n".join(parts)


def assemble_module(task: dict, body: str) -> str:
    footer = task.get("footer", "")
    parts = [task["header"], strip_trailing(body.strip())]
    if footer:
        parts.append(footer)
    return "\n\n".join(parts) + "\n"


async def lean_check(path: pathlib.Path, text: str, slots: asyncio.Semaphore, warn_as_err: bool = True):
    path.write_text(text)
    async with slots:
        t = time.time()
        cmd = [CFG.lean_bin] + (["-DwarningAsError=true"] if warn_as_err else []) + [str(path)]
        proc = await asyncio.create_subprocess_exec(
            *cmd, cwd=CFG.repo, env=CFG.lean_env,
            stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.STDOUT,
        )
        try:
            out, _ = await asyncio.wait_for(proc.communicate(), timeout=CFG.lean_timeout)
        except asyncio.TimeoutError:
            proc.kill()
            return False, f"TIMEOUT (>{CFG.lean_timeout}s): proof too slow", CFG.lean_timeout
        return proc.returncode == 0, out.decode(errors="replace"), time.time() - t


def fmt_errors(out: str, per: int = 30, cap: int = 9000) -> str:
    blocks, cur = [], None
    for l in out.splitlines():
        if re.match(r"^FILE:\d+:\d+: (error|warning)", l):
            cur = [l]
            blocks.append(cur)
        elif cur is not None:
            cur.append(l)
    blocks = [b for b in blocks if ": error" in b[0]] or blocks
    if not blocks:
        return out[-cap:]
    res = f"{len(blocks)} error(s).\n"
    for b in blocks:
        part = "\n".join(b[:per]) + (f"\n  ...[{len(b) - per} more goal lines]" if len(b) > per else "") + "\n"
        if len(res) + len(part) > cap:
            res += "\n".join(x[0] for x in blocks[blocks.index(b):])[:1500]
            break
        res += part
    return res


def err_score(res: str) -> int:
    sc = len(re.findall(r"FILE:\d+:\d+: error", res))
    if "unexpected token" in res or "expected command" in res:
        sc += 50
    return sc


EVAL_FORBIDDEN = re.compile(
    r"\b(import|IO|System|FilePath|Process|unsafe|extern|implemented_by|"
    r"builtin_initialize|initialize|elab|macro|syntax|run_cmd|run_meta)\b|#exit\b"
)


async def t_eval_lean(task: dict, code: str, workdir: pathlib.Path, slots: asyncio.Semaphore) -> str:
    stripped = code.strip()
    lines = [l for l in stripped.splitlines() if l.strip()]
    if not lines:
        return "eval_lean error: empty snippet."
    if EVAL_FORBIDDEN.search(stripped):
        return "eval_lean error: disallowed command (`import`, `IO`, `System`, `unsafe`, `extern`, `elab`, `#exit`)."
    top_lines = [l for l in lines if not l[0].isspace() and not l.startswith("--")]
    if not top_lines or not all(l.startswith(("#eval", "#check", "#print", "example")) for l in top_lines):
        return "eval_lean error: every top-level command must start with `#eval`, `#check`, `#print`, or `example` (indent proof body lines)."
    f = workdir / f"{task['name']}.eval.lean"
    f.write_bytes(f"{task['header']}\n\n{stripped}\n".encode())
    async with slots:
        proc = await asyncio.create_subprocess_exec(
            CFG.lean_bin, str(f), cwd=CFG.repo, env=CFG.lean_env,
            stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.STDOUT,
        )
        try:
            out, _ = await asyncio.wait_for(proc.communicate(), timeout=30)
        except asyncio.TimeoutError:
            proc.kill()
            return "eval_lean TIMEOUT (>30s)"
        txt = out.decode(errors="replace").replace(str(f), "EVAL")
        return txt[:8000] if txt.strip() else "(no output)"


DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*"
    r"(?:theorem|lemma|def|abbrev)\s+([^\s:({\[<]+)"
)
DECL_SPLIT_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*"
    r"(?:theorem|lemma|def|abbrev)\s*$"
)


def extract_qualified_decls(prefix_code: str, target_code: str) -> list[str]:
    """Extract fully-qualified (`_root_.<ns>.<name>`) non-private decl names from `target_code`,
    tracking `namespace` / `end` stacks opened in `prefix_code` and `target_code`."""
    stack: list[str] = []
    def step_ns(line: str):
        s = line.strip()
        m_ns = re.match(r"^namespace\s+([A-Za-z0-9_'.]+)", s)
        if m_ns:
            stack.extend(m_ns.group(1).split("."))
            return
        m_end = re.match(r"^end(?:\s+([A-Za-z0-9_'.]+))?", s)
        if m_end and m_end.group(1):
            parts = m_end.group(1).split(".")
            if len(parts) <= len(stack) and stack[-len(parts):] == parts:
                del stack[-len(parts):]
    for ln in prefix_code.splitlines():
        step_ns(ln)
    decls: list[str] = []
    lines = target_code.splitlines()
    i = 0
    while i < len(lines):
        ln = lines[i]
        step_ns(ln)
        if DECL_SPLIT_RE.match(ln):
            j = i + 1
            while j < len(lines) and not lines[j].strip():
                j += 1
            if j < len(lines):
                ln = ln.rstrip() + " " + lines[j].lstrip()
                i = j
        i += 1
        if re.match(r"^\s*(?:@\[[^\]]*\]\s*)*private\s+", ln):
            continue
        m = DECL_RE.match(ln)
        if m:
            raw = m.group(1)
            if raw.startswith("_root_."):
                decls.append(raw)
            elif stack:
                decls.append("_root_." + ".".join(stack) + "." + raw)
            else:
                decls.append("_root_." + raw)
    return list(dict.fromkeys(decls))


async def gate(task: dict, args: dict, workdir: pathlib.Path, slots: asyncio.Semaphore):
    mode = task.get("mode", "theorem")
    if mode == "module":
        body = strip_trailing(args.get("body", ""))
        src = body
        err = soundness_check(src)
        if err:
            return False, err
        text = assemble_module(task, body)
        auto_decls = extract_qualified_decls(task.get("header", ""), body)
        explicit = task.get("check_axioms", [])
        axiom_names = list(dict.fromkeys(list(explicit) + auto_decls))
        fmt_src = body
    else:
        helpers = strip_trailing(args.get("helpers", ""))
        proof = strip_trailing(args.get("proof", ""))
        if re.search(r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+)?(?:theorem|lemma|def)\s+", proof, re.MULTILINE):
            return False, "REJECTED: do not repeat the declaration header in `proof`; pass ONLY the tactic body after `:= by`"
        src = helpers + "\n" + proof
        err = soundness_check(src)
        if err:
            return False, err
        text = assemble_theorem(task, helpers, proof)
        axiom_names = extract_qualified_decls(
            task.get("header", ""),
            (helpers + "\n" if helpers.strip() else "") + task["statement"],
        )
        indented_proof = "\n".join("  " + l if l.strip() else "" for l in proof.strip("\n").splitlines())
        fmt_src = (helpers.strip() + "\n" if helpers.strip() else "") + indented_proof

    if SORRY_RE.search(src):
        f = workdir / f"{task['name']}.draft.lean"
        ok, out, dt = await lean_check(f, text, slots, warn_as_err=False)
        msgs = out.replace(str(f), "FILE")
        if not ok or "error:" in out:
            return False, f"DRAFT CHECK ({dt:.1f}s, contains `sorry` — replace all sorries before final check):\n" + fmt_errors(msgs)
        info_lines = [
            l for l in msgs.splitlines()
            if "declaration uses 'sorry'" not in l and "declaration uses `sorry`" not in l and l.strip()
        ]
        extra = ("\n" + "\n".join(info_lines)[-4000:]) if info_lines else ""
        return False, f"DRAFT CHECK ({dt:.1f}s, 0 errors, STILL CONTAINS `sorry` — replace every `sorry` with a real proof to finish!).{extra}"

    ferr = format_check(fmt_src)
    suffix = "\n".join(f"#print axioms {n}" for n in axiom_names)
    f = workdir / f"{task['name']}.lean"
    ok, out, dt = await lean_check(f, text + ("\n" + suffix + "\n" if suffix else ""), slots)
    msgs = out.replace(str(f), "FILE")
    if not ok or "error:" in out:
        note = f"\n[also fix style: {ferr}]" if ferr else ""
        return False, f"Lean errors ({dt:.1f}s):\n" + fmt_errors(msgs) + note
    if "warning:" in out:
        return False, f"Compiles but has warnings ({dt:.1f}s):\n" + msgs[-4000:]
    if axiom_names:
        audited = set(re.findall(r"^'(.+)'\s+(?:depends on axioms:|does not depend on any axioms)", out, re.M))
        missing = [n for n in axiom_names if n.removeprefix("_root_.") not in audited]
        if missing:
            return False, f"Axiom audit incomplete (missing: {missing[:5]})"
    for chunk in out.split("depends on axioms:")[1:]:
        line = chunk.split("\n\n")[0]
        axs = set(re.findall(r"[\w.]+", line.split("]")[0]))
        if not axs <= OK_AXIOMS:
            return False, f"Non-standard axioms: {sorted(axs - OK_AXIOMS)}"
    if ferr:
        return False, f"LOGIC VERIFIED ({dt:.1f}s, 0 Lean errors!), STYLE CLEANUP REQUIRED: {ferr}. Fix ONLY that style issue and resubmit!"
    (workdir / f"{task['name']}.SOLVED.lean").write_bytes(text.encode())
    return True, f"SUCCESS ({dt:.1f}s)."


def post(body: dict):
    headers = {"Content-Type": "application/json"}
    if CFG.api_key:
        headers["Authorization"] = f"Bearer {CFG.api_key}"
    req = urllib.request.Request(CFG.api, json.dumps(body).encode(), headers)
    return json.load(urllib.request.urlopen(req, timeout=3600))


def compact(msgs: list[dict], budget_chars: int = 120000, keep_ids=()):
    size = lambda m: len(json.dumps(m))
    total = sum(size(m) for m in msgs)
    for i in range(2, len(msgs) - 6):
        if total <= budget_chars:
            break
        m = msgs[i]
        before = size(m)
        if m["role"] == "tool" and len(m["content"]) > 400:
            m["content"] = m["content"][:300] + "\n...[truncated]"
        elif m["role"] == "assistant":
            if len(m.get("content") or "") > 1500:
                m["content"] = m["content"][:1000] + "\n...[truncated]"
            for tc in m.get("tool_calls") or []:
                if tc.get("id") in keep_ids:
                    continue
                if len(tc["function"]["arguments"]) > 1500:
                    tc["function"]["arguments"] = json.dumps({"note": "[truncated old attempt]"})
        total -= before - size(m)
    return msgs


async def run_agent(task: dict, workdir: pathlib.Path, slots: asyncio.Semaphore, log, att: int = 0):
    mode = task.get("mode", "theorem")
    sys_prompt = SYSTEM_MODULE if mode == "module" else SYSTEM_THEOREM
    tools = TOOLS_MODULE if mode == "module" else TOOLS_THEOREM
    hint_text = task.get("hint") or task.get("hints") or ""
    sigs_text = task.get("_resolved_sigs") or ""
    if sigs_text:
        hint_text = (hint_text + "\n\n" if hint_text else "") + "RESOLVED HELPER SIGNATURES (verified by Lean):\n```lean\n" + sigs_text + "\n```"
    warm_started = False
    if mode == "module":
        user = (
            f"FROZEN HEADER:\n```lean\n{task['header'][-50000:]}\n```\n\n"
            f"TASK:\n{hint_text}\n\n"
            + (f"FROZEN FOOTER:\n```lean\n{task['footer']}\n```\n" if task.get("footer") else "")
        )
    else:
        user = (
            f"HEADER (frozen):\n```lean\n{task['header'][-50000:]}\n```\n\n"
            f"THEOREM TO PROVE (frozen):\n```lean\n{task['statement']} := by\n  <your proof>\n```\n\n"
            f"Hint:\n{hint_text or '(none)'}"
        )
        b = BEST.get(task["name"])
        if b and att > 0 and b.get("nerr", 999) <= 4:
            warm_started = True
            user += (
                f"\n\nBEST PREVIOUS ATTEMPT ({b['nerr']} Lean errors) — fix from here and call `check` immediately:\n"
                f"helpers:\n```lean\n{b['helpers'][-12000:]}\n```\n"
                f"proof:\n```lean\n{b['proof'][-20000:]}\n```\n"
                f"Errors:\n{b['res'][-4000:]}"
            )
    msgs = [{"role": "system", "content": sys_prompt}, {"role": "user", "content": user}]
    seen, checks, budget, errs, explore, stagnant, total_stagnant = {}, 0, CFG.budget, 0, 0, 0, 0
    nothink_streak = 999999 if CFG.act_first else 0
    best_local, keep_ids = None, set()
    turn_limit = task.get("max_turns", CFG.max_turns)
    style_bonus = 0
    turn = -1
    while turn + 1 < turn_limit:
        turn += 1
        if task["name"] in SOLVED:
            return {"name": task["name"], "solved": False, "skipped": True}
        if turn >= (2 if warm_started else 4) and checks == 0 and turn % 2 == 0:
            msgs.append({"role": "user", "content": "Call `check` NOW with your best attempt and iterate from Lean errors."})
        think = CFG.think and nothink_streak == 0
        if think and CFG.act_first:
            nothink_streak = 999999
        elif nothink_streak > 0:
            nothink_streak -= 1
        payload = {
            "model": CFG.model,
            "messages": compact(msgs, budget, keep_ids),
            "tools": tools,
            "max_tokens": (CFG.think_tokens or CFG.max_tokens) if think else CFG.max_tokens,
            "temperature": 0.6 if think else 0.7,
            "top_p": 0.95 if think else 0.8,
        }
        if CFG.send_think_kwarg:
            payload["chat_template_kwargs"] = {"enable_thinking": think}
        try:
            r = await asyncio.to_thread(post, payload)
        except Exception as e:
            log(f"[{task['name']}] api error {e}")
            budget = int(budget * 0.7)
            errs += 1
            if errs >= 6:
                break
            await asyncio.sleep(5)
            continue
        m = r["choices"][0]["message"]
        fin = r["choices"][0].get("finish_reason")
        STATS[fin] = STATS.get(fin, 0) + 1
        if fin == "length" and not m.get("tool_calls"):
            rs = m.get("reasoning_content") or m.get("reasoning") or ""
            ct = m.get("content") or ""
            partial = any(x in ct for x in ("<tool_call>", "<function=", "<parameter="))
            STATS["cut_partial" if partial else "cut_thinking"] = STATS.get("cut_partial" if partial else "cut_thinking", 0) + 1
            if partial:
                msgs.append({"role": "user", "content": f"Reply truncated ({CFG.max_tokens} tok). Make helpers shorter and call `check`."})
                nothink_streak = max(nothink_streak, 2)
                continue
            rc = (rs or ct)[-3000:]
            if rc:
                msgs.append({"role": "assistant", "content": "(cut-off notes)\n" + rc})
            msgs.append({"role": "user", "content": "Thinking hit token cap. Make one concrete tool call now (prefer `check`)."})
            nothink_streak = 999999 if CFG.act_first else max(nothink_streak, 2)
            continue
        msgs.append({"role": "assistant", "content": m.get("content") or "", "tool_calls": m.get("tool_calls") or []})
        if not msgs[-1]["tool_calls"]:
            del msgs[-1]["tool_calls"]
            msgs.append({"role": "user", "content": "Use tools and call `check` with a complete attempt."})
            continue
        for tc in m["tool_calls"]:
            fn = tc["function"]["name"]
            key = fn + tc["function"]["arguments"]
            seen[key] = seen.get(key, 0) + 1
            try:
                if fn != "check":
                    explore += 1
                    lim = (1 if warm_started else 5) if checks == 0 else 3
                    if explore > lim:
                        raise ValueError("Exploration limit reached; call `check` NOW.")
                if seen[key] > 2 and fn != "check":
                    raise ValueError("Duplicate read/grep call; try something different or call `check`.")
                a = json.loads(tc["function"]["arguments"] or "{}")
                if fn == "grep":
                    res = t_grep(a["pattern"], a.get("path", "."))
                elif fn == "read_file":
                    res = t_read(a["path"], a.get("start", 1), a.get("count", 120))
                elif fn == "eval_lean":
                    res = await t_eval_lean(task, a["code"], workdir, slots)
                elif fn == "check":
                    ok, res = await gate(task, a, workdir, slots)
                    log(f"[{task['name']}] a{att} t{turn} check -> {res.splitlines()[0][:120]}")
                    if res.startswith("REJECTED:"):
                        STATS["style_rejected"] = STATS.get("style_rejected", 0) + 1
                    elif res.startswith("LOGIC VERIFIED"):
                        checks += 1
                        explore = 0
                        STATS["checks"] = STATS.get("checks", 0) + 1
                        STATS["logic_verified_style_fix"] = STATS.get("logic_verified_style_fix", 0) + 1
                        if style_bonus < 3:
                            turn_limit += 1
                            style_bonus += 1
                        keep_ids = {tc.get("id")}
                        stagnant = 0
                        total_stagnant = 0
                        if mode == "theorem":
                            BEST[task["name"]] = {"nerr": 0, "helpers": a.get("helpers", ""), "proof": a.get("proof", ""), "res": res}
                    elif res.startswith("DRAFT CHECK"):
                        checks += 1
                        explore = 0
                        STATS["draft_checks"] = STATS.get("draft_checks", 0) + 1
                    else:
                        checks += 1
                        explore = 0
                        STATS["checks"] = STATS.get("checks", 0) + 1
                    if ok:
                        return {"name": task["name"], "solved": True, "turns": turn + 1, "checks": checks}
                    nerr = err_score(res)
                    if res.startswith("Lean errors") and nerr > 0:
                        if best_local is None or nerr < best_local:
                            best_local = nerr
                            keep_ids = {tc.get("id")}
                            stagnant = 0
                            total_stagnant = 0
                            if best_local <= 3:
                                nothink_streak = max(nothink_streak, 2)
                        else:
                            stagnant += 1
                            total_stagnant += 1
                            if CFG.max_stagnant > 0 and total_stagnant >= CFG.max_stagnant:
                                (workdir / f"{task['name']}.transcript.json").write_text(json.dumps(msgs, indent=1))
                                return {"name": task["name"], "solved": False, "early_stop": True, "best_local": best_local, "checks": checks}
                            if stagnant >= 2 and CFG.act_first and CFG.think:
                                nothink_streak = 0
                        g = BEST.get(task["name"])
                        if mode == "theorem" and (g is None or nerr < g["nerr"]):
                            BEST[task["name"]] = {"nerr": nerr, "helpers": a.get("helpers", ""), "proof": a.get("proof", ""), "res": res}
                else:
                    res = f"unknown tool {fn}"
            except Exception as e:
                res = f"tool error: {e}"
            msgs.append({"role": "tool", "tool_call_id": tc["id"], "content": res})
    (workdir / f"{task['name']}.transcript.json").write_text(json.dumps(msgs, indent=1))
    return {"name": task["name"], "solved": False, "best_local": best_local, "checks": checks}


_LEAN_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$")
_LEAN_DIAG_RE = re.compile(r"(?:^|\s)(?:error|warning)(?:\([^)]*\))?:")
_LEAN_RESERVED_IDENTS = frozenset({
    "_", "sorry", "admit", "axiom", "theorem", "lemma", "def", "abbrev", "opaque",
    "let", "have", "show", "fun", "match", "with", "where", "by", "do", "if",
    "then", "else", "in", "return", "for", "unless", "try", "catch", "finally",
    "Type", "Prop", "Sort", "true", "false",
    "namespace", "import", "end", "inductive", "coinductive", "structure", "class",
    "instance", "open", "section", "variable", "universe", "export", "attribute",
    "set_option", "private", "protected", "partial", "noncomputable", "unsafe",
    "macro", "macro_rules", "syntax", "elab", "elab_rules", "notation", "infix",
    "infixl", "infixr", "prefix", "postfix", "deriving", "mutual", "example",
    "initialize", "builtin_initialize", "local", "scoped", "nomatch", "nofun",
    "calc", "suffices", "from", "extends", "renaming", "hiding", "forall", "exists",
    "include", "omit", "public", "meta", "termination_by", "decreasing_by",
    "haveI", "letI", "let_fun", "while", "until", "break", "continue", "repeat",
    "mut", "nonrec", "using", "at", "generalizing", "as", "module", "prelude",
})


def _quote_ident(ident: str) -> str:
    return ".".join(f"«{p}»" for p in ident.split("."))


def _clean_ident_list(raw) -> list[str]:
    if not isinstance(raw, list):
        return []
    out: list[str] = []
    for x in raw:
        if isinstance(x, str):
            s = x.strip()
            if s and _LEAN_IDENT_RE.match(s):
                parts = s.split(".")
                if all(p != "_" and p not in _LEAN_RESERVED_IDENTS for p in parts):
                    out.append(s)
    return out


async def resolve_helper_sigs(tasks: list[dict], out: pathlib.Path, slots: asyncio.Semaphore, log):
    """Resolve exact Lean `#check @name` / `#print name` outputs for tasks listing `helpers`/`prints`."""
    pdir = out / "_precheck"
    pdir.mkdir(exist_ok=True)
    # Group unique validated identifiers per frozen header to minimize Lean invocations.
    by_hdr: dict[str, tuple[set[str], set[str]]] = {}
    task_items: list[tuple[list[str], list[str]]] = []
    for t in tasks:
        hs = _clean_ident_list(t.get("helpers"))
        ps = _clean_ident_list(t.get("prints"))
        task_items.append((hs, ps))
        if hs or ps:
            h = t.get("header", "")
            cur_h, cur_p = by_hdr.setdefault(h, (set(), set()))
            cur_h.update(hs)
            cur_p.update(ps)
    if not by_hdr:
        return
    resolved: dict[tuple[str, str], str] = {}
    async def run_one(idx: int, hdr: str, hs: set[str], ps: set[str]):
        lines = [hdr, ""]
        order: list[tuple[str, str]] = []
        for name in sorted(hs):
            lines.append(f'#eval IO.println "===SIG:{name}==="')
            lines.append(f"#check @{_quote_ident(name)}")
            order.append(("h", name))
        for name in sorted(ps):
            lines.append(f'#eval IO.println "===PRT:{name}==="')
            lines.append(f"#print {_quote_ident(name)}")
            order.append(("p", name))
        f = pdir / f"_sigs_{idx}.lean"
        try:
            _, res, dt = await lean_check(f, "\n".join(lines) + "\n", slots, warn_as_err=False)
        finally:
            f.unlink(missing_ok=True)
        cur_key = None
        buf: list[str] = []
        def flush():
            if cur_key is not None:
                if any(_LEAN_DIAG_RE.search(l) for l in buf):
                    return
                cleaned = [
                    re.sub(r"^.*?:[0-9]+:[0-9]+:\s*info:\s*", "", l)
                    for l in buf
                ]
                text = "\n".join(cleaned).strip()
                if text:
                    resolved[(hdr, cur_key)] = text
        for line in res.splitlines():
            m = re.match(r"^===(SIG|PRT):(.+)===$", line.strip())
            if m:
                flush()
                cur_key = f"{m.group(1)}:{m.group(2)}"
                buf = []
                continue
            if cur_key is not None:
                buf.append(line)
        flush()
        log(f"SIGCHECK hdr#{idx} resolved {sum(1 for k in resolved if k[0] == hdr)}/{len(order)} items ({dt:.1f}s)")
    await asyncio.gather(*(run_one(i, h, hs, ps) for i, (h, (hs, ps)) in enumerate(by_hdr.items())))
    for t, (hs, ps) in zip(tasks, task_items):
        h = t.get("header", "")
        blocks = []
        for name in hs:
            s = resolved.get((h, f"SIG:{name}"))
            if s:
                blocks.append(s)
        for name in ps:
            s = resolved.get((h, f"PRT:{name}"))
            if s:
                blocks.append(s)
        if blocks:
            t["_resolved_sigs"] = "\n\n".join(blocks)[:12000]


async def precheck_tasks(tasks: list[dict], out: pathlib.Path, slots: asyncio.Semaphore, log):
    pdir = out / "_precheck"
    pdir.mkdir(exist_ok=True)
    # First verify every unique frozen header compiles with ZERO warnings (`-DwarningAsError=true`)!
    hdr_map: dict[str, str] = {}
    for idx, t in enumerate(tasks):
        h = t.get("header", "")
        if h not in hdr_map:
            hdr_map[h] = f"_hdr_{idx}.lean"
    hdr_bad: set[str] = set()
    async def check_hdr(h: str, fname: str):
        f = pdir / fname
        ok, res, dt = await lean_check(f, h + "\n", slots, warn_as_err=True)
        if (not ok) or ("error:" in res) or ("warning:" in res):
            log(f"[PRECHECK HEADER FAIL] {fname} ({dt:.1f}s):\n" + fmt_errors(res.replace(str(f), "HEADER"), per=10, cap=1200))
            hdr_bad.add(h)
    await asyncio.gather(*(check_hdr(h, fn) for h, fn in hdr_map.items()))
    async def check_one(t):
        if t.get("header", "") in hdr_bad:
            return t["name"], False
        if t.get("mode", "theorem") == "module":
            return t["name"], True
        f = pdir / f"{t['name']}.lean"
        ok, res, dt = await lean_check(f, assemble_theorem(t, "", "sorry"), slots, warn_as_err=False)
        bad = (not ok) or ("error:" in res)
        if bad:
            log(f"[PRECHECK FAIL] {t['name']} ({dt:.1f}s):\n" + fmt_errors(res.replace(str(f), "FILE"), per=10, cap=1200))
        return t["name"], not bad
    results = await asyncio.gather(*(check_one(t) for t in tasks))
    ok_n = sum(1 for _, ok in results if ok)
    log(f"PRECHECK {ok_n}/{len(tasks)} tasks valid")
    return [name for name, ok in results if not ok]


async def main():
    ap = argparse.ArgumentParser(description="Parallel small-model Lean 4 prover for lean-svm projects.")
    ap.add_argument("tasks", help="JSON file of proof/module tasks")
    ap.add_argument("--repo", default=".", help="Lean repository root (default: cwd)")
    ap.add_argument("--out", required=True, help="Output directory for solved files and logs")
    ap.add_argument("--api", default=CFG.api, help="OpenAI-compatible chat/completions URL")
    ap.add_argument("--model", default=CFG.model, help="Served model name (default: qwen)")
    ap.add_argument("--api-key-env", default="", help="Optional env var holding Bearer API key")
    ap.add_argument("--no-think-kwarg", action="store_true", help="Omit chat_template_kwargs.enable_thinking")
    ap.add_argument("--extra-read-root", action="append", default=[], help="Additional read-only root dir")
    ap.add_argument("--agents", type=int, default=16)
    ap.add_argument("--lean-slots", type=int, default=16)
    ap.add_argument("--attempts", type=int, default=2)
    ap.add_argument("--no-think", action="store_true")
    ap.add_argument("--max-tokens", type=int, default=12000)
    ap.add_argument("--think-tokens", type=int, default=3000)
    ap.add_argument("--budget", type=int, default=120000)
    ap.add_argument("--max-turns", type=int, default=35)
    ap.add_argument("--max-stagnant-checks", type=int, default=8)
    ap.add_argument("--act-first", action="store_true")
    ap.add_argument("--precheck", action="store_true")
    ap.add_argument("--lean-timeout", type=int, default=60)
    ap.add_argument("--allow-semicolon", action="store_true")
    ap.add_argument("--max-line-len", type=int, default=120)
    ap.add_argument("--parallel-attempts", action="store_true",
                    help="Launch all attempts concurrently instead of staged rounds (disables cross-attempt warm-start on small batches)")
    a = ap.parse_args()

    CFG.api = a.api
    CFG.model = a.model
    CFG.api_key = os.environ.get(a.api_key_env, "") if a.api_key_env else ""
    CFG.send_think_kwarg = not a.no_think_kwarg
    CFG.think = not a.no_think
    CFG.max_tokens = a.max_tokens
    CFG.think_tokens = a.think_tokens
    CFG.budget = a.budget
    CFG.max_turns = a.max_turns
    CFG.max_stagnant = a.max_stagnant_checks
    CFG.act_first = a.act_first
    CFG.lean_timeout = a.lean_timeout
    CFG.allow_semicolon = a.allow_semicolon
    CFG.max_line_len = a.max_line_len

    init_lean_env(pathlib.Path(a.repo), a.extra_read_root)
    tasks = json.load(open(a.tasks))
    out = pathlib.Path(a.out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    slots = asyncio.Semaphore(a.lean_slots)
    agent_sem = asyncio.Semaphore(a.agents)
    logf = open(out / "log.txt", "a")

    def log(s: str):
        line = time.strftime("%H:%M:%S ") + s
        print(line, flush=True)
        logf.write(line + "\n")
        logf.flush()

    if a.precheck:
        bad = await precheck_tasks(tasks, out, slots, log)
        if bad:
            log(f"ABORTING: {len(bad)} tasks failed precheck: {bad}")
            sys.exit(2)
    await resolve_helper_sigs(tasks, out, slots, log)

    t0 = time.time()
    solve_turns: list[int] = []

    async def one(task: dict, k: int):
        async with agent_sem:
            if task["name"] in SOLVED:
                return None
            wd = out / f"{task['name']}.a{k}"
            wd.mkdir(exist_ok=True)
            res = await run_agent(dict(task), wd, slots, log, att=k)
            if res["solved"]:
                SOLVED.add(task["name"])
                solve_turns.append(res.get("turns", 0))
                (out / f"{task['name']}.SOLVED.lean").write_bytes((wd / f"{task['name']}.SOLVED.lean").read_bytes())
            dt_h = max((time.time() - t0) / 3600.0, 1e-6)
            log(f"[{task['name']}] a{k} done: {res} | live={len(SOLVED)}/{len(tasks)} ({len(SOLVED)/dt_h:.1f}/hr)")
            return res

    if a.parallel_attempts:
        await asyncio.gather(*(one(t, k) for k in range(a.attempts) for t in tasks))
    else:
        for k in range(a.attempts):
            pending = [t for t in tasks if t["name"] not in SOLVED]
            if not pending:
                break
            await asyncio.gather(*(one(t, k) for t in pending))
    wall_s = time.time() - t0
    metrics = {
        "wall_s": round(wall_s, 1),
        "solved": len(SOLVED),
        "total": len(tasks),
        "proofs_per_hr": round(len(SOLVED) / max(wall_s / 3600.0, 1e-6), 1),
        "checks": STATS.get("checks", 0),
        "solved_names": sorted(SOLVED),
        "finish_reasons": STATS,
    }
    (out / "metrics.json").write_text(json.dumps(metrics, indent=2))
    log(f"SUMMARY solved {len(SOLVED)}/{len(tasks)} in {wall_s:.1f}s: {sorted(SOLVED)}")


if __name__ == "__main__":
    asyncio.run(main())
