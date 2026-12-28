"""Check archive coverage, local module reachability and the inherited sources."""

import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

F = Path(__file__).resolve().parents[1]
R = F.parent
OLD = R / "verification/part-II.sha256"
PIN = "f00bfb20fd5388e21ccf3133e737cf60b52c5f43d8e447fd47bd13fae7ef84fe"
REVISED = {"README.md", "VERIFICATION.md", "verify.sh", "formal/SHA256SUMS",
           "formal/IItools/check.py", "formal/lakefile.toml"}
LIBS = ("DARC", "DARCOptics", "DARCII", "DARCIII", "DARCIV", "DARCIVContinuum")
PART_III = R / "verification/part-III-formal.sha256"
PART_III_PIN = "0d4cd503facb67656cd2f8955f54b403dcd8191569ea6219fe66cf289a71505d"
CHANGED_TOOLS = {"IItools/check.py", "IIItools/Dependencies.lean", "IIItools/Replay.lean",
                 "IIItools/graph.py", "IIItools/package.py", "data/theorem-dependencies.jsonl"}


def insist(condition, message):
    if not condition:
        raise ValueError(message)


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def manifest(f):
    result = {}
    for line in f.read_text(encoding="utf-8").splitlines():
        h, name = line.split("  ", 1)
        parts = name.split("/")
        insist(name not in result and re.fullmatch("[0-9a-f]{64}", h)
               and not any(v in {"", ".", ".."} for v in parts), f"Bad manifest entry {name}")
        result[name] = h
    return result


def coverage(folder):
    listing = manifest(folder/"SHA256SUMS")
    # Build products and local VCS state are not inputs.
    ignored = {".git", ".lake", "__pycache__", ".cache", "lean-4.24.0-linux_aarch64"}

    def walk(p):
        for q in p.iterdir():
            if q.name in ignored:
                continue
            insist(not q.is_symlink(), f"Unexpected symlink {q}")
            if q.is_dir():
                yield from walk(q)
            elif q.name != ".DS_Store" and q.suffix != ".pyc":
                yield q.relative_to(folder).as_posix()

    names = set(walk(folder)) - {"SHA256SUMS"}
    insist(names == listing.keys(), f"Coverage mismatch: {names ^ listing.keys()}")
    print(f"{folder.name}: complete coverage of {len(names)} files.")


def baseline():
    insist(digest(OLD) == PIN, "Missing or incorrect Part II baseline")
    rows = manifest(OLD)
    insist(len(rows) == 99 and REVISED <= rows.keys(), "Unexpected Part II layout")
    for path, expected in rows.items():
        if path not in REVISED:
            insist(digest(R/path) == expected, f"Inherited file changed: {path}")
    insist(digest(R/"verification/lakefile.part-II.toml") == rows["formal/lakefile.toml"],
           "Part II Lake snapshot does not match the inherited version")
    insist(digest(F/"IItools/check.py") ==
           "310230851567f5ec8df86cdc924088e1b7dbab337e80a7e5783952563009f4c9",
           "Unexpected baseline-checker edit")
    print(f"Part II revision 2: {len(rows)-len(REVISED)} inherited files unchanged, "
          "including every Lean file, both theorem datasets and all original numerical tests.")

    insist(digest(PART_III) == PART_III_PIN, "Missing or incorrect Part III baseline")
    earlier = manifest(PART_III)
    insist(len(earlier) == 111 and CHANGED_TOOLS <= earlier.keys(), "Unexpected Part III layout")
    for path, expected in earlier.items():
        if path not in CHANGED_TOOLS:
            ref = R/"verification/lakefile.part-III.toml" if path == "lakefile.toml" else F/path
            insist(digest(ref) == expected, f"Part III baseline changed: {path}")
    prior_graph = b"".join(line for line in (F/"data/theorem-dependencies.jsonl").read_bytes().splitlines(True)
                           if not json.loads(line)["module"].startswith("DARCIV"))
    insist(hashlib.sha256(prior_graph).hexdigest() == earlier["data/theorem-dependencies.jsonl"],
           "Inherited dependency graph changed")
    print("All earlier library sources, theorem indexes and dependency records match Part III.")


def modules():
    sources = {}
    for lib in LIBS:
        for f in [F/(lib+".lean"), *sorted((F/lib).rglob("*.lean"))]:
            name = ".".join(f.relative_to(F).with_suffix("").parts)
            source = f.read_text(encoding="utf-8")
            code = re.sub(r"/-.*?-/|--[^\n]*", " ", source, flags=re.S)
            insist(not re.search(r"\b(?:sorry|sorryAx|admit|axiom|native_decide|unsafe|partial|implemented_by)\b",
                                 code), f"Check proof or dependency in {f}")
            sources[name] = set(re.findall(r"^import (DARC[\w.]*)\s*$", source, re.M))
    seen = set()
    todo = ["DARCIV"]
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo.extend(sources[name])
    insist(len(seen) == 116 and seen == sources.keys(), f"Unreachable library: {seen ^ sources.keys()}")
    insist(sources["DARCIII.Path"] == {"DARC.Mechanics"}, "Path has an extra import")
    print(f"All {len(seen)} local modules reachable from DARCIV.")


def deps():
    packages = json.loads((F/"lake-manifest.json").read_text())["packages"]
    insist(len(packages) == 9, "Unexpected dependency inventory")
    for pkg in packages:
        path = F/".lake/packages"/pkg["name"]
        insist((path/".git").exists(), f"No git metadata: {path}")
        head = subprocess.check_output(["git","-C",str(path),"rev-parse","HEAD"],text=True).strip()
        insist(head == pkg["rev"], f"Wrong revision: {pkg['name']}")
    print("All nine dependency HEAD revisions match the Lake manifest.")


if __name__ == "__main__":
    if sys.argv[1:] == ["--deps"]:
        deps()
    else:
        coverage(R)
        coverage(F)
        baseline()
        modules()
