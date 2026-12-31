#!/usr/bin/env python3
"""Verify the vendored sources, modification notices and locked Lake packages."""

import argparse
import difflib
import hashlib
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
LIC = ROOT / "vendor-licenses"
KAM = LIC / "KAM-dev"
SOURCE = "https://github.com/scottnarmstrong/KAM-dev"
REV = "b6af80d73f92877f6320683c2a85987b5d765b6b"
UPSTREAM = KAM / "upstream.json"
PATCH = KAM / "changes.patch"
TELESCOPE = "KAM/Apost/Telescope.lean"
LIMIT = "KAM/Apost/Limit.lean"
TAU_PATH = "TauCeti/Dynamics/Ergodic/MeasureEntropy/Pressure/Upper.lean"
TAU_SHA = "29ca0c2b47724da6466096ff0e3b2d24c7354dbcc1e676d6150dc2e3520117ee"
KAM_TAU_LICENSE = "b40930bbcf80744c86c46a12bc9da056641d722716c378f5659b9e555ef833e1"


def read(path):
    return json.loads(path.read_bytes())


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_tau():
    tau = ROOT / ".lake/packages/TauCeti"
    if (digest(tau / TAU_PATH) != TAU_SHA or digest(tau / "LICENSE") != KAM_TAU_LICENSE
            or (tau / "lean-toolchain").read_text().strip() != source_record("tauceti")["Toolchain"]):
        raise SystemExit("Changed TauCeti reference")
    print("TauCeti pressure source and license checked")


def source_record(library):
    text = (LIC / library / "SOURCE.txt").read_text()
    fields = dict(line.split(": ", 1) for line in text.splitlines() if ": " in line)
    for key in ("Source", "Commit", "Authors", "Title", "License", "Toolchain", "Use", "Port"):
        if not fields.get(key):
            raise SystemExit(f"Missing {key} in {library}/SOURCE.txt")
    return fields


def check_notices():
    notice = (ROOT / "NOTICE").read_text()
    packages = read(ROOT / "lake-manifest.json")["packages"]
    tau = next(p for p in packages if p["name"] == "TauCeti")
    libraries = {
        "KAM-dev": (SOURCE, REV, KAM_TAU_LICENSE),
        "tauceti": (tau["url"].removesuffix(".git"), tau["rev"], KAM_TAU_LICENSE),
        "palomar-template": ("https://github.com/PalomarRegistry/PalomarTemplate",
                             "40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6",
                             "c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4"),
    }
    for library, (source, revision, license_hash) in libraries.items():
        info = source_record(library)
        if (info["Source"], info["Commit"], info["License"]) != (source, revision, "Apache-2.0"):
            raise SystemExit(f"Source record mismatch for {library}")
        if library == "tauceti" and (info.get("Path"), info.get("Upstream SHA-256")) != (TAU_PATH, TAU_SHA):
            raise SystemExit("Source record mismatch for TauCeti pressure proof")
        if digest(LIC / library / "LICENSE") != license_hash:
            raise SystemExit(f"Changed license for {library}")
        if f"{source}/tree/{revision}" not in notice or f"vendor-licenses/{library}/LICENSE" not in notice:
            raise SystemExit(f"NOTICE mismatch for {library}")
    apache = (LIC / "palomar-template/LICENSE").read_bytes()
    if (ROOT / "LICENSE").read_bytes() != apache.replace(
            b"Copyright [yyyy] [name of copyright owner]", b"Copyright 2026 Junyu Cao"):
        raise SystemExit("Changed license for K3HermanRings")
    for name in ("Labels", "Limit"):
        header = (ROOT / f"K3HermanRings/Maximal/{name}.lean").read_text().split("-/", 1)[0]
        if not all(text in header for text in (TAU_PATH[:-5].replace("/", "."),
                                               "The Tau Ceti contributors", "Modified for")):
            raise SystemExit(f"Missing TauCeti credit in {name}.lean")


def inventory():
    original = read(UPSTREAM)
    files = {}
    for path in sorted((ROOT / "vendor").rglob("*.lean")):
        key = path.relative_to(ROOT / "vendor").as_posix()
        upstream = LIMIT if key == TELESCOPE else key
        if upstream not in original:
            raise SystemExit(f"KAM-dev inventory mismatch at {key}")
        record = {"source": "KAM-dev", "path": upstream, "sha256": original[upstream]}
        local = digest(path)
        if local != original[upstream]:
            record["modified_sha256"] = local
        files[key] = record
    if len(files) != len(original) or TELESCOPE not in files or LIMIT in files:
        raise SystemExit("KAM-dev inventory mismatch")
    notices = {p.relative_to(LIC).as_posix(): digest(p) for p in sorted(LIC.glob("*/*")) if p.is_file()}
    return {"roots": {"KAM-dev": f"{SOURCE}/blob/{REV}/"}, "files": files, "notices": notices}


def check_local():
    spec = read(LIC / "sources.json")
    check_notices()
    if spec["notices"].get("KAM-dev/changes.patch") != digest(PATCH):
        raise SystemExit("KAM-dev patch mismatch")
    if (LIC / "lake/SOURCE.txt").read_text() != lake_sources():
        raise SystemExit("Lake revision mismatch")
    if spec != inventory():
        raise SystemExit("Source inventory mismatch")
    files = spec["files"]
    same = sum("modified_sha256" not in item for item in files.values())
    print(f"KAM-dev   {len(files)} files, {same} unchanged, {len(files)-same-1} ports, one extract")
    print("Licenses, NOTICE, source records, inventory, patch and Lake source list checked")


def check_originals(root):
    if (root / ".git").exists():
        head = subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True).strip()
        if head != REV:
            raise SystemExit("KAM-dev checkout revision mismatch")
    original = read(UPSTREAM)
    toolchain = root / "lean-toolchain"
    if toolchain.exists() and toolchain.read_text().strip() != source_record("KAM-dev")["Toolchain"]:
        raise SystemExit("Upstream KAM-dev toolchain mismatch")
    if digest(root / "LICENSE") != KAM_TAU_LICENSE:
        raise SystemExit("Upstream license mismatch")
    diff = []
    for path, sha in sorted(original.items()):
        src = root / path
        if digest(src) != sha:
            raise SystemExit(f"Original source mismatch at {src}")
        before = src.read_text().splitlines(keepends=True)
        if path == LIMIT:
            excerpt = "".join(before[52:69])
            local = ROOT / "vendor" / TELESCOPE
            if not excerpt or excerpt not in local.read_text():
                raise SystemExit("Telescope extract mismatch")
            continue
        after = (ROOT / "vendor" / path).read_text().splitlines(keepends=True)
        diff.extend(difflib.unified_diff(before, after, "a/" + path, "b/" + path))
    if "".join(diff) != PATCH.read_text():
        raise SystemExit("Upstream patch mismatch")
    print(f"{len(original)} original KAM-dev sources, the extract and all port changes checked")


def check_packages():
    packages = read(ROOT / "lake-manifest.json")["packages"]
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    if toolchain != "leanprover/lean4:v4.37.1":
        raise SystemExit(f"Unexpected project toolchain {toolchain}")
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True)
    if not version.startswith("Lean (version 4.37.1,"):
        raise SystemExit(f"Wrong Lean release {version}")
    for package in packages:
        path = ROOT / ".lake/packages" / package["name"]
        git = ["git", "-C", path]
        head = subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip()
        changed = subprocess.check_output([*git, "status", "--porcelain", "-uno"])
        if head != package["rev"] or changed or not (path / "LICENSE").is_file():
            raise SystemExit(f"Unexpected checkout or missing license in {path}")
        if package["name"] == "mathlib":
            pinned = subprocess.check_output([*git, "show", head + ":lean-toolchain"], text=True)
            if pinned.strip() != toolchain:
                raise SystemExit("Mathlib and project toolchain differ")
        for name in ("Challenge", "Solution"):
            if (path / name).exists() or (path / (name + ".lean")).exists():
                raise SystemExit(f"Possible module collision {path}/{name}")
    check_tau()
    print(version.strip())
    print(f"{len(packages)} pinned Lake checkouts and licenses checked")


def lake_sources():
    packages = sorted(read(ROOT / "lake-manifest.json")["packages"], key=lambda x: x["name"])
    text = ["Lake dependencies pinned in lake-manifest.json",
            "Each dependency is fetched by Lake. Its license is in the linked source tree.", ""]
    for pkg in packages:
        link = f"{pkg['url'].removesuffix('.git')}/tree/{pkg['rev']}"
        text.append(f"{pkg['name']}  {link}")
    return "\n".join(text) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kam-dev", type=Path, help="Check the original pinned KAM-dev checkout")
    parser.add_argument("--packages", action="store_true", help="Check local Lake revisions and licenses")
    args = parser.parse_args()
    check_local()
    if args.kam_dev:
        check_originals(args.kam_dev)
    if args.packages:
        check_packages()


if __name__ == "__main__":
    main()
