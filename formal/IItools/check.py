"""Check source declarations against the Lean environment, audit and index."""

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
INDEX = ROOT / "data" / "signed-theorems.jsonl"
FORBIDDEN = re.compile(r"\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by)\b")
HEAD = [
    "signed_observability", "stabiliser_intersection", "joint_fibre", "joint_unique_iff",
    "directed_stabiliser_iff", "signed_correspondence", "augmented_equivariance",
    "from_rays", "optical_reconstruction", "shell_reconstruction",
    "optical_existence_iff", "coupled_unique_iff", "Validated.optical_fibre",
    "Validated.two_maps", "Validated.rotation_family", "indistinguishable",
    "OneTilt.one_tilt_insufficient", "free_shear_obstruction",
]
HEAD = ["DARC.Optics.Signed." + name for name in HEAD]


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def inventory():
    result = {}
    for path in [ROOT/"DARCII.lean", *sorted((ROOT/"DARCII").glob("*.lean"))]:
        module = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        levels = []
        lines = path.read_text(encoding="utf-8").splitlines()
        for number, line in enumerate(lines, 1):
            require(not FORBIDDEN.search(line), f"Review {path.name}:{number}")
            if line.startswith(("namespace ", "section ")):
                levels.append(tuple(line.split()[:2]))
            if line.startswith("end "):
                require(levels.pop()[1] == line.split()[1], f"Bad namespace in {path}")
            if line.startswith("theorem "):
                scope = [name for kind, name in levels if kind == "namespace"]
                key = ".".join(scope + [line.split()[1]])
                require(key not in result, f"Duplicate declaration {key}")
                result[key] = (module, number)
        require(not levels, f"Open namespace in {path}")
    require(len(result) == 139 and set(HEAD) <= result.keys(), "Unexpected theorem inventory")
    return result


def baseline():
    saved = ROOT.parent / "verification"
    payload = (saved/"part-I.sha256").read_bytes()
    require(sha256(payload).hexdigest() ==
            "ac5344259b588486f8f5f27f2dfdf7c4626de7c9e219c4bbe8aaa56deb9c1eed",
            "Baseline checksum manifest changed")
    found = 0
    for line in payload.decode().splitlines():
        digest, path = line.split("  ", 1)
        source = (saved/"lakefile.part-I.toml") if path == "lakefile.toml" else (ROOT/path)
        require(sha256(source.read_bytes()).hexdigest() == digest, f"Part I changed: {path}")
        found += 1
    old = (saved/"lakefile.part-I.toml").read_text()
    updated = old.replace('defaultTargets = ["DARC", "DARCOptics"]',
                          'defaultTargets = ["DARC", "DARCOptics", "DARCII"]')
    updated = updated.rstrip() + '\n\n[[lean_lib]]\nname = "DARCII"\n' + (
        'globs = ["DARCII", "DARCII.+"]\nleanOptions = {warningAsError = true}\n')
    require((saved/"lakefile.part-II.toml").read_text() == updated, "Part II targets changed")
    updated = updated.replace('"DARCII"]', '"DARCII", "DARCIII"]')
    updated += '\n[[lean_lib]]\nname = "DARCIII"\n' + (
        'globs = ["DARCIII", "DARCIII.+"]\nleanOptions = {warningAsError = true}\n')
    require((saved/"lakefile.part-III.toml").read_text() == updated, "Part III targets changed")
    updated = updated.replace('"DARCIII"]', '"DARCIII", "DARCIVContinuum", "DARCIV"]')
    for name in ("DARCIVContinuum", "DARCIV"):
        updated += f'\n[[lean_lib]]\nname = "{name}"\n' + (
            f'globs = ["{name}", "{name}.+"]\nleanOptions = {{warningAsError = true}}\n')
    require((ROOT/"lakefile.toml").read_text() == updated, "Unexpected change to Lake targets")
    print(f"Baseline: {found} hashes OK. Verified the Lake targets through DARC IV.")


def rows(index, report):
    expected = inventory()
    audit = report.read_text(encoding="utf-8").splitlines()
    allowed = "[propext, Classical.choice, Quot.sound]"
    for label, count in (("II", 530), ("I+II", 1803)):
        require(f"CHECKED {label} {count} declarations (including private and generated)" in audit,
                f"Unexpected declaration count for {label}")
        require(f"AXIOMS {label} {allowed}" in audit, f"Unexpected axiom union for {label}")
    audited = {tuple(s.split()[1:]) for s in audit if s.startswith("THEOREM ")}
    printed = [s for s in audit if "depends on axioms:" in s]
    require(len(printed) == 14 and all(line.endswith((allowed, "[propext, Quot.sound]"))
            for line in printed), "Unexpected named axiom check")
    checked = {}
    for raw in index.read_text(encoding="utf-8").splitlines():
        obj = json.loads(raw)
        name = obj["theorem"]
        if name not in expected:  # e.g. a structure projection with a proposition as type
            continue
        module, start = expected[name]
        require((module, name) in audited and name not in checked, f"Audit mismatch for {name}")
        require((module, start) == (obj["module"], obj["start_line"]), f"Range mismatch: {name}")
        path = module.replace(".", "/") + ".lean"
        source = (ROOT/path).read_bytes()
        lines = source.decode("utf-8").splitlines()
        end = obj["end_line"]
        require(start <= end <= len(lines) and len(lines[end-1]) == obj["end_column"],
                f"Unexpected end of declaration {name}")
        checked[name] = dict(theorem=name, statement=obj["statement"], library="DARCII",
            module=module, source_file=path, start_line=start, end_line=end,
            declaration="\n".join(lines[start-1:end]), file_sha256=sha256(source).hexdigest())
    require(checked.keys() == expected.keys(), f"Missing names: {expected.keys()-checked.keys()}")
    counts = Counter(mod for mod, _ in expected.values())
    print(f"DARC II: {len(checked)} named public theorems in {len(counts)} modules.")
    print("  " + ", ".join(f"{m.split('.')[-1]} {n}" for m,n in sorted(counts.items())))
    rest = sorted(checked.keys() - set(HEAD), key=expected.get)
    return "".join(json.dumps(checked[n], ensure_ascii=False) + "\n" for n in HEAD + rest)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("index", type=Path)
    ap.add_argument("audit", type=Path)
    ap.add_argument("--write", action="store_true", help="maintainer action to rebuild the index")
    args = ap.parse_args()
    baseline()
    output = rows(args.index, args.audit).encode("utf-8")
    if args.write:
        INDEX.write_bytes(output)
    require(INDEX.read_bytes() == output, "Compiled statements or indexed source changed")
    print("Signed theorem index matches the audited Lean names, types, source ranges and hashes.")


if __name__ == "__main__":
    main()
