#!/usr/bin/env python3
"""Trace proof dependencies in the compiled solution. Print Markdown to stdout."""

from collections import deque
from pathlib import Path
import argparse
import json
import os
import re
import subprocess
import sys

import check

# Keep this a read-only probe. Its import and edge functions are the ones
# used in ProofCheck.lean. The restricted graph below is only for display.
PROBE = r'''module
import Lean
import Lake.Check.Util

open Lean

private def readProofEdges (env : Environment) (roots : List String) : IO Unit := do
  let mut todo := roots.map String.toName
  let mut seen : Std.HashSet Name := {}
  while let n :: rest := todo do
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless [`K3HermanRings, `KAM].any (·.isPrefixOf m) do continue
    let some info := env.find? n | throw <| IO.userError s!"Missing {n}"
    let (_, edges) := (Lake.Check.runForUsedConsts (m := StateM (List Name)) info
      fun dep => modify (dep :: ·)).run []
    let range := declRangeExt.find? (level := .exported) env n <|>
      declRangeExt.find? (level := .server) env n
    let line := (range.map (·.selectionRange.pos.line)).getD 0
    IO.println <| Json.compress <| Json.arr #[toJson n.toString, toJson m.toString,
      toJson line, toJson (edges.map Name.toString)]
    todo := edges ++ todo

#eval show IO Unit from do
  let env ← importModules #[{ module := `Solution }] {} (level := .private)
  readProofEdges env '''
FILES = {"K3HermanRings": "", "KAM": "vendor/"}


def audit_specs():
    specs = {}
    pattern = r"audit edges env \x60([\w.']+)\s*\[([^\]]*)\](?:\s*\[([^\]]*)\])?"
    for name, reqs, exclusions in re.findall(pattern, check.read("scripts/ProofCheck.lean")):
        specs[name] = tuple(re.findall(r"\x60([\w.']+)", s) for s in (reqs, exclusions))
    check.require(list(specs) == re.findall(r"^\s*audit edges env \x60([\w.']+)",
                                           check.read("scripts/ProofCheck.lean"), re.M),
                  "Failed to read proof audit specifications")
    return specs


def load(specs):
    cmd = [sys.executable, "scripts/limited.py", "--rss-gib", "15", "--reserve-gib", "8",
           "lake", "env", "lean", "-j1", "-DElab.async=false", "--stdin"]
    result = subprocess.run(cmd, cwd=check.ROOT, input=PROBE + json.dumps(list(specs)) + "\n",
                            stdout=subprocess.PIPE, encoding="utf-8", check=True)
    graph = {}
    for line in result.stdout.splitlines():
        name, module, location, edges = json.loads(line)
        check.require(name not in graph, f"Ambiguous declaration {name}")
        path = FILES[module.split(".")[0]] + module.replace(".", "/") + ".lean"
        graph[name] = (path, location, sorted(set(edges)))
    return graph


def chains(graph, source):
    reached = {source: [source]}
    pending = deque([source])
    while pending:
        node = pending.popleft()
        for edge in graph[node][2]:
            if edge not in graph or edge in reached:
                continue
            reached[edge] = [*reached[node], edge]
            pending.append(edge)
    return reached


def render(specs, graph, prefix=""):
    def link(name):
        path, line, _ = graph[name]
        anchor = f"#L{line}" if line else ""
        label = name.removeprefix("K3HermanRings.")
        if label.startswith("_private."):
            label = label.split(".0.")[-1].removeprefix("K3HermanRings.")
        return f"[\x60{label}\x60]({prefix}{path}{anchor})"

    header = f"""# Proof dependencies for referees

Each row traces a recorded dependency in [the Lean audit]({prefix}scripts/ProofCheck.lean).
The arrows follow constants referenced by the compiled declaration, including its type and proof.
Each displayed path is a shortest path using only the K3HermanRings and KAM modules.
Click a name to open its source. The K3HermanRings namespace is omitted from the link text.

Required paths are listed under each root. Exclusions are checked by the full audit across all
modules, including external libraries. A root without listed paths still has an axiom check and
a [dependency count]({prefix}proof-audit.json). See [the project metadata]({prefix}formalization.yaml) for mathematical scope.
"""
    parts = [header]
    goals = check.comparator_config()["theorem_names"]
    count = 0
    order = goals + [root for root in specs if root not in goals]
    for i, root in enumerate(order):
        required, absent = specs[root]
        if not i:
            parts.append("## Public statements\n")
        if i == len(goals):
            parts.append("## Supporting results\n")
        seen = chains(graph, root)
        parts.append("### " + link(root) + "\n")
        for target in required:
            check.require(target in seen, f"No local witness for {root} -> {target}")
            parts.append("- " + " → ".join(link(n) for n in seen[target][1:]))
            count += 1
        for target in absent:
            check.require(target not in seen, f"Excluded dependency {target}")
        if absent:
            parts.append("\nExcluded by the full audit")
            parts.extend("- " + link(target) for target in absent)
        if required or absent:
            parts.append("")
        else:
            parts.append("No specific intermediate lemmas required by the audit.\n")
    print(len(specs), "audited roots,", count, "required local paths,",
          sum(len(a) for _, a in specs.values()), "specified exclusions", file=sys.stderr)
    return "\n".join(parts).strip() + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", type=Path, metavar="FILE", help="Compare with a saved index")
    mode.add_argument("--write", type=Path, metavar="FILE", help="Save an index with relative links")
    args = parser.parse_args()
    path = args.write or args.check
    base = os.path.relpath(check.ROOT, path.parent) if path else "."
    prefix = "" if base == "." else Path(base).as_posix() + "/"
    specs = audit_specs()
    result = render(specs, load(specs), prefix)
    if args.check:
        check.require(path.read_text(encoding="utf-8") == result, f"Stale index {path}")
        print("Reproduced", path)
    elif args.write:
        path.write_text(result, encoding="utf-8")
    else:
        print(result, end="")


if __name__ == "__main__":
    main()
