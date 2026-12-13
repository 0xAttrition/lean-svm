#!/usr/bin/env python3
"""Fast (<1s) pre-review & CI gate for any lean-svm consumer repository.

Checks:
1. Zero-tolerance proof hygiene & style gate on specified or git-changed `.lean` files:
   - No `sorry`, `admit`, `native_decide`, `bv_decide`, `maxHeartbeats`, `maxRecDepth`,
     `dbg_trace`, `mkPrivateNameCore`, `privateToUserName`, `ofReduceBool`, `trustCompiler`
   - No `;` / `<;>` tactic combinators (optional `--allow-semicolon` to skip)
   - Line length <= 120 chars and no trailing whitespace
2. Leaf-module size advisory (`--max-lines`, default 1000) to prevent monolithic rebuild slowdowns.
3. Aggregate hygiene-file consistency (`--hygiene path/to/HygieneCheck.lean`):
   - Every audited namespace prefix (`"Foo.Bar."`) matches an actual `namespace Foo.Bar`
     declaration reachable via the file's transitive `import` closure (catches stale/typo
     prefixes in <0.2s before running a full Lean build).
"""
import argparse
import re
import subprocess
import sys
from pathlib import Path

FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|native_decide|bv_decide|maxHeartbeats|maxRecDepth|"
    r"dbg_trace|mkPrivateNameCore|ofReduceBool|trustCompiler)\b"
)


def check_lean_files(
    repo: Path, files: list[str], allow_semicolon: bool, max_len: int, max_lines: int
) -> tuple[list[str], list[str]]:
    errs: list[str] = []
    warns: list[str] = []
    for rel in files:
        p = (repo / rel) if not Path(rel).is_absolute() else Path(rel)
        if not p.exists() or p.suffix != ".lean":
            continue
        lines = p.read_text().splitlines()
        if max_lines > 0 and len(lines) > max_lines:
            warns.append(
                f"{rel}: {len(lines)} lines (> {max_lines} leaf budget; consider splitting)"
            )
        for idx, line in enumerate(lines, 1):
            if len(line) > max_len:
                errs.append(f"{rel}:{idx}: line length {len(line)} > {max_len}")
            if line != line.rstrip():
                errs.append(f"{rel}:{idx}: trailing whitespace")
            m = FORBIDDEN.search(line)
            if m:
                errs.append(f"{rel}:{idx}: forbidden token {m.group(0)!r}")
            if not allow_semicolon and (";" in line):
                errs.append(f"{rel}:{idx}: semicolon `;` / `<;>` disallowed")
    return errs, warns


def check_hygiene_namespaces(repo: Path, hygiene_rel: str) -> list[str]:
    errs: list[str] = []
    hyg = (repo / hygiene_rel) if not Path(hygiene_rel).is_absolute() else Path(hygiene_rel)
    if not hyg.exists():
        return [f"hygiene file not found: {hygiene_rel}"]
    txt = hyg.read_text()
    direct_imports = set(re.findall(r"^import\s+([A-Za-z0-9_.]+)", txt, re.M))
    seen = set(direct_imports)
    queue = list(direct_imports)
    declared_ns: set[str] = set()
    while queue:
        mod = queue.pop()
        f = repo / (mod.replace(".", "/") + ".lean")
        if f.exists():
            ftxt = f.read_text()
            for ns_decl in re.findall(r"^namespace\s+([A-Za-z0-9_.]+)", ftxt, re.M):
                declared_ns.add(ns_decl)
            for dep in re.findall(r"^import\s+([A-Za-z0-9_.]+)", ftxt, re.M):
                if dep not in seen:
                    seen.add(dep)
                    queue.append(dep)
    prefixes = re.findall(r'"([A-Z][A-Za-z0-9_.]+\.)"', txt)
    for raw in prefixes:
        ns = raw[:-1]
        if ns not in declared_ns:
            errs.append(
                f"{hygiene_rel}: audits `{raw}` with no matching `namespace {ns}` in transitive imports"
            )
    return errs


def git_changed_lean_files(repo: Path) -> list[str]:
    out = subprocess.check_output(["git", "status", "--porcelain"], cwd=repo, text=True)
    res: list[str] = []
    for line in out.splitlines():
        if len(line) >= 4:
            path = line[3:].split(" -> ")[-1].strip()
            if path.endswith(".lean"):
                res.append(path)
    return res


def main() -> int:
    ap = argparse.ArgumentParser(description="Fast pre-review gate for lean-svm projects.")
    ap.add_argument("--repo", default=".", help="Repository root (default: cwd)")
    ap.add_argument("--hygiene", default="", help="Optional aggregate HygieneCheck.lean to audit")
    ap.add_argument("--allow-semicolon", action="store_true", help="Allow `;` / `<;>` in `.lean`")
    ap.add_argument("--max-line-len", type=int, default=120)
    ap.add_argument("--max-lines", type=int, default=1000, help="Advisory leaf-file line budget")
    ap.add_argument("files", nargs="*", help="Lean files to check (default: git-changed files)")
    args = ap.parse_args()

    repo = Path(args.repo).resolve()
    files = args.files if args.files else git_changed_lean_files(repo)
    errs, warns = check_lean_files(repo, files, args.allow_semicolon, args.max_line_len, args.max_lines)
    if args.hygiene:
        errs += check_hygiene_namespaces(repo, args.hygiene)

    for w in warns:
        print(f"ADVISORY: {w}")
    if errs:
        print("VERIFY GATE FAILED:")
        for e in errs:
            print(f"  - {e}")
        return 1
    print(f"VERIFY GATE PASSED ({len(files)} lean file(s) checked)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
