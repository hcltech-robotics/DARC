"""Check source declarations against the Lean environment, audit and index."""

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
INDEX = ROOT / "data" / "view-theorems.jsonl"
FORBIDDEN = re.compile(r"\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|partial|implemented_by)\b")
HEAD = [
    "DARCIV.Continuum.Optima.costs",
    "DARCIV.Continuum.scan_spec",
    "DARCIV.Continuum.two_iff",
    "DARCIV.Continuum.Protocol.exact_strategy_iff",
    "DARCIV.Continuum.Geometry.three_scans",
    "DARCIV.Continuum.Sensor.from_snapshots",
    "DARCIV.Continuum.run_two_iff",
    "DARCIV.Continuum.policy_iff",
    "DARCIV.Continuum.Protocol.enumerate_iff",
    "DARCIV.Continuum.compact_noisy_iff",
    "DARCIV.Continuum.connected_obstruction",
    "DARCIV.Continuum.collapse_iff",
    "DARCIV.Continuum.Boundary.table_only",
    "DARCIV.Continuum.Guard.promised",
    "DARCIV.Continuum.Refinement.refine_iff",
    "DARCIV.Continuum.Precision.pointwise_only",
    "DARCIV.Acquisition.sign_iff",
    "DARCIV.Acquisition.energy_correct",
    "DARCIV.Acquisition.motion_correct",
    "DARCIV.Intrinsic.membrane_change",
    "DARCIV.Sharp.sharp",
    "DARCIV.Sharp.task_gap",
    "DARCIV.Sharp.every_detector",
    "DARCIV.Oblique.strict_tilts",
    "DARCIV.Unknown.no_picker",
    "DARCIV.Menu.Rig.greedy_iff",
    "DARCIV.Menu.Rig.one_pose_iff",
    "DARCIV.Menu.Rig.sound",
]


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def inventory():
    result = {}
    paths = []
    for lib in ("DARCIV", "DARCIVContinuum"):
        paths.extend([ROOT / (lib + ".lean"), *sorted((ROOT/lib).glob("*.lean"))])
    for path in paths:
        module = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        levels = []
        lines = path.read_text(encoding="utf-8").splitlines()
        code = re.sub(r"/-.*?-/|--[^\n]*", " ", "\n".join(lines), flags=re.S)
        require(not FORBIDDEN.search(code), f"Review {path.name}")
        for number, line in enumerate(lines, 1):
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
    counts = Counter(mod.split(".")[0] for mod, _ in result.values())
    require(counts == {"DARCIV": 247, "DARCIVContinuum": 129} and set(HEAD) <= result.keys(),
            "Unexpected Part IV theorem inventory")
    return result


def rows(index, report):
    expected = inventory()
    audit = report.read_text(encoding="utf-8").splitlines()
    allowed = "[propext, Classical.choice, Quot.sound]"
    for label, count in (("IV", 1244), ("I+II+III+IV", 3543)):
        require(f"CHECKED {label} {count} declarations (including private and generated)" in audit,
                f"Unexpected declaration count for {label}")
        require(f"AXIOMS {label} {allowed}" in audit, f"Unexpected axiom union for {label}")
    audited = {tuple(s.split()[1:]) for s in audit if s.startswith("THEOREM ")}
    printed = [s for s in audit if "depends on axioms:" in s]
    require(len(printed) == len(HEAD) and all(line.endswith((allowed, "[propext, Quot.sound]"))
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
        checked[name] = dict(theorem=name, statement=obj["statement"], library=module.split(".")[0],
            module=module, source_file=path, start_line=start, end_line=end,
            declaration="\n".join(lines[start-1:end]), file_sha256=sha256(source).hexdigest())
    require(checked.keys() == expected.keys(), f"Missing names: {expected.keys()-checked.keys()}")
    counts = Counter(mod for mod, _ in expected.values())
    print(f"DARC IV: {len(checked)} named public theorems in {len(counts)} modules.")
    print("  " + ", ".join(f"{m.split('.')[-1]} {n}" for m,n in sorted(counts.items())))
    rest = sorted(checked.keys() - set(HEAD), key=expected.get)
    return "".join(json.dumps(checked[n], ensure_ascii=False) + "\n" for n in HEAD + rest)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("index", type=Path)
    ap.add_argument("audit", type=Path)
    ap.add_argument("--write", action="store_true", help="maintainer action to rebuild the index")
    args = ap.parse_args()
    output = rows(args.index, args.audit).encode("utf-8")
    if args.write:
        INDEX.write_bytes(output)
    require(INDEX.read_bytes() == output, "Compiled statements or indexed source changed")
    print("Camera selection theorem index matches the audited Lean names, types, source ranges and hashes.")


if __name__ == "__main__":
    main()
