#!/usr/bin/env python3
"""Reproduce the source, proof and Comparator checks.

    python3 scripts/check.py
    python3 scripts/check.py --audit
    python3 scripts/check.py --full

Scan the local Lean inputs and check the axioms of the K3 results.
No neighbouring checkout is needed.
"""

import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
REPORT = ROOT / "proof-audit.json"
ALLOWED = {"Classical.choice", "propext", "Quot.sound"}
CONFIG = ("comparator.json", "lean-toolchain", "lake-manifest.json", "lakefile.toml")
LIBS = ("K3HermanRings", "KAM", "Solution", "Challenge")
TOKEN = re.compile(r'--[^\n]*|/-|"(?:[^"\\]|\\.)*"')
BLOCK = re.compile("/-|-/")
IMPORT = re.compile(r"^(?:(?:public|meta|private|all)\s+)*import\s+(?:all\s+)?([\w.']+)", re.M)
FLAG = re.compile(r"\b(?:sorry|admit|sorryAx|axiom|native_decide|ofReduceBool|ofReduceNat|skipKernelTC)\b")
HOLE = re.compile(r":=\s*by\s+sorry\b")


def require(cond, message):
    if not cond:
        raise SystemExit(message)


def read(path):
    return (ROOT / path).read_text(encoding="utf-8")


def run(*cmd, **options):
    print("+", *cmd, flush=True)
    result = subprocess.run(cmd, cwd=ROOT, text=True, **options)
    if result.returncode and result.stdout:
        print(result.stdout, file=sys.stderr)
    result.check_returncode()
    return result.stdout


def code(text):
    """Skip ordinary strings, line comments and nested block comments."""
    chunks, offset = [], 0
    while m := TOKEN.search(text, offset):
        chunks.append(text[offset:m.start()])
        offset = m.end()
        if m[0] == "/-":
            depth = 1
            while depth:
                mark = BLOCK.search(text, offset)
                require(mark, "Unterminated comment")
                depth += 1 if mark[0] == "/-" else -1
                offset = mark.end()
        chunks.append(" " + "\n" * text.count("\n", m.start(), offset))
    return "".join(chunks) + text[offset:]


def lean_files():
    result = {}
    dirs = [ROOT]
    while dirs:
        for p in dirs.pop().iterdir():
            if p.name in {".git", ".lake", "__pycache__"}:
                continue
            require(not p.is_symlink(), f"Unexpected symlink {p}")
            if p.is_dir():
                dirs.append(p)
            elif p.suffix == ".lean":
                rel = p.relative_to(ROOT)
                name = str(rel.with_suffix("")).removeprefix("vendor/").replace("/", ".")
                require(name not in result, f"Duplicate module {name}")
                result[name] = rel
    return result


def fingerprint(files):
    """Hash the bytes and repository-relative path of each proof or build input."""
    manifest = []
    for path in sorted([*files.values(), *map(Path, CONFIG)]):
        digest = hashlib.sha256((ROOT / path).read_bytes()).hexdigest()
        manifest.append(f"{digest}  {path.as_posix()}\n")
    return hashlib.sha256("".join(manifest).encode()).hexdigest()


def challenge(text, deps, targets):
    size = len((ROOT / "Challenge.lean").read_bytes())
    lines = len(text.splitlines())
    require(lines <= 1000 and size <= 100 * 1024, "Challenge exceeds 1000 lines or 100 KiB")
    require(deps and all(x.startswith("Mathlib.") for x in deps), "Unexpected Challenge import")
    print(f"Challenge   {lines} lines, {size} bytes, {len(deps)} direct Mathlib imports")
    if lines > 300 or size > 32 * 1024:
        print("Note   Challenge exceeds the 300-line or 32-KiB review target")
    text = text.replace("@[expose] public noncomputable section", "section")
    holes, scopes = [], []
    split = r"(?m)(?=^(?:theorem |namespace |section\b|end\b))"
    for block in re.split(split, text):
        if ns := re.match(r"namespace ([\w.']+)", block):
            scopes.append(ns[1])
        elif block.startswith("section"):
            scopes.append("")
        elif block.startswith("end"):
            require(scopes, "Unmatched end in Challenge")
            scopes.pop()
        if "sorry" in block:
            header = re.match(r"theorem ([\w.']+)\b", block)
            require(header and len(HOLE.findall(block)) == 1, "Unexpected Challenge hole")
            holes.append(".".join([s for s in scopes if s] + [header[1]]))
    require(not scopes, "Unclosed section in Challenge")
    require(Counter(holes) == Counter(targets), "Challenge holes differ from Comparator targets")
    return HOLE.sub("", text)


def comparator_config():
    config = json.loads(read("comparator.json"))
    require(set(config) == {"challenge_module", "solution_module", "theorem_names", "permitted_axioms"}
            and config["challenge_module"] == "Challenge" and config["solution_module"] == "Solution",
            "Unexpected Comparator configuration")
    require(Counter(config["permitted_axioms"]) == Counter(ALLOWED), "Unexpected axiom list")
    targets = config["theorem_names"]
    require(targets and len(set(targets)) == len(targets), "Expected distinct Comparator targets")
    return config


def inspect():
    targets = comparator_config()["theorem_names"]
    files, imports, counts = lean_files(), {}, {}
    for mod, path in sorted(files.items()):
        raw = read(path)
        counts[mod] = len(raw.splitlines())
        require(counts[mod] < 2000, f"File at or over 2000 lines {path}")
        text = code(raw)
        require(re.match(r"\s*module\b", text), f"Missing module header {path}")
        imports[mod] = IMPORT.findall(text)
        if mod == "Challenge":
            text = challenge(text, imports[mod], targets)
        if bad := FLAG.search(text):
            line = text.count("\n", 0, bad.start()) + 1
            raise SystemExit(f"{path} line {line}   forbidden token {bad[0]}")
    todo, seen = ["Solution"], set()
    while todo:
        mod = todo.pop()
        if mod not in seen:
            seen.add(mod)
            todo.extend(dep for dep in imports[mod] if dep in files)
    require("Challenge" not in seen and not any(m.startswith("scripts.") for m in seen),
            "Invalid Solution import")
    require("K3HermanRings" in seen, "Missing K3HermanRings in Solution")
    orphan = sorted(m for m in files if m.startswith(("K3HermanRings.", "KAM.")) and m not in seen)
    require(not orphan, f"Unreachable local modules {orphan}")
    print(f"Lean   {len(files)} files, {len(seen)} local modules reached from Solution")
    for vendor in (False, True):
        group = [counts[m] for m, path in files.items() if (path.parts[0] == "vendor") == vendor]
        print("Vendor" if vendor else "Project", f"  {len(group)} files, {sum(group)} lines,",
              f"max {max(group)}, at least 1000 lines {sum(v >= 1000 for v in group)}")
    tested = re.findall(r"^\s*audit edges env \x60([\w.']+)", read("scripts/ProofCheck.lean"), re.M)
    require(len(tested) == len(set(tested)), "Duplicate proof audit")
    require(set(targets) <= set(tested), f"Missing proof audit {set(targets) - set(tested)}")
    print(f"Targets   {len(targets)} compared theorems, {len(tested)} proof audits")
    return files, targets, tested


def check_objects(files):
    base = ROOT / ".lake/build/lib/lean"
    for mod in files:
        if not mod.startswith("scripts."):
            path = base / (mod.replace(".", "/") + ".olean")
            require(path.is_file(), f"Missing build product for {mod}")
    print("All local Lake modules have build products")


def audit(files, goals, tested, refresh):
    before = fingerprint(files)
    run("lake", "build", *LIBS)
    check_objects(files)
    run(sys.executable, "scripts/sources.py", "--packages")
    lean = ("lake", "env", "lean", "-j1", "-DElab.async=false")
    run(*lean, "--run", "scripts/Statements.lean")
    probes = ["module", "import Solution"]
    probes.extend("#print axioms " + name for name in tested)
    output = run(*lean, "--stdin", input="\n".join(probes) + "\n",
                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    records = {}
    for name, raw in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output):
        values = {x.strip() for x in raw.split(",") if x.strip()}
        require(values <= ALLOWED, f"Unexpected axioms {values - ALLOWED} in {name}")
        require(name not in records, f"Duplicate axiom report for {name}")
        records[name] = sorted(values)
    for name in re.findall(r"'([^']+)' does not depend on any axioms", output):
        records[name] = []
    require(set(records) == set(tested), f"Missing or extra axiom reports {set(tested) ^ records.keys()}")
    print(f"Lean   {len(records)} individual axiom reports checked")
    log = run(*lean, "--run", "scripts/ProofCheck.lean", stdout=subprocess.PIPE)
    print(log, end="")
    checks = re.findall(r"^(\S+) uses (\d+) declarations\. All checks passed\.$", log, re.M)
    require([n for n, _ in checks] == tested, "Incomplete proof checks")
    require(before == fingerprint(lean_files()), "Proof or build input changed during verification")
    packages = json.loads(read("lake-manifest.json"))["packages"]
    data = {
        "toolchain": read("lean-toolchain").strip(),
        "packages": {p["name"]: p["rev"] for p in sorted(packages, key=lambda p: p["name"])},
        "sources_sha256": before, "permitted_axioms": sorted(ALLOWED),
        "comparator_targets": goals,
        "theorems": {name: records[name] for name in tested},
        "dependency_counts": {n: int(k) for n, k in checks},
    }
    if refresh:
        with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as tmp:
            out = Path(tmp) / REPORT.name
            out.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
            out.replace(REPORT)
        print("Wrote proof-audit.json")
    else:
        require(json.loads(read(REPORT)) == data, "Audit differs from proof-audit.json")
        print("Reproduced proof-audit.json")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--audit", action="store_true", help="rebuild and reproduce proof-audit.json")
    modes.add_argument("--full", action="store_true", help="also run Comparator with Lean's default kernel only")
    modes.add_argument("--refresh", action="store_true", help="regenerate proof-audit.json after review")
    args = parser.parse_args()
    build = any(vars(args).values())
    if build and os.environ.get("K3HERMANRINGS_GUARDED") != "1":
        sys.exit(subprocess.call([sys.executable, str(ROOT / "scripts/limited.py"),
                                  "--rss-gib", "18", "--reserve-gib", "7",
                                  sys.executable, str(Path(__file__).resolve()), *sys.argv[1:]], cwd=ROOT))
    run(sys.executable, "scripts/sources.py")
    files, goals, tested = inspect()
    if build:
        audit(files, goals, tested, args.refresh)
        if args.full:
            run(sys.executable, "scripts/compare.py")
    elif REPORT.is_file():
        require(fingerprint(files) == json.loads(read(REPORT))["sources_sha256"],
                "Inputs changed since proof-audit.json")
        print("Source fingerprint matches proof-audit.json")


if __name__ == "__main__":
    main()
