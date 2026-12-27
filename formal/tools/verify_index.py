"""Reconcile the compiled Lean environment, the source and the DARC I theorem index."""

import argparse
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
INDEX = ROOT / "data/theorems.jsonl"
HEADLINES = [
    "Symmetry.correspondence", "Symmetry.calibration_equivariant",
    "Symmetry.observed_orbit", "Symmetry.orbit_iff_checks", "Symmetry.orbit_iff_signature",
    "Symmetry.measured_fibre", "Symmetry.independent_stabiliser",
    "Symmetry.proportional_stabiliser", "Symmetry.stabiliser_dichotomy",
    "Symmetry.determined_iff", "Symmetry.strain_iff", "Symmetry.circular_metric",
    "Symmetry.uniform_strain_iff", "Symmetry.fixes_all_iff",
    "mesh_free_optics", "Joint.compatible_iff", "Joint.two_maps", "Joint.continuum",
    "Joint.wrong_axis", "single_splat", "identifies_iff", "same_observation",
    "cubic_invariant", "specular_change", "fixed_rotation", "ambiguity",
]
HEADLINES = ["DARC.Optics." + name for name in HEADLINES]
FORBIDDEN = re.compile(r"\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by)\b")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def source_map(library):
    result = {}
    for path in [ROOT/f"{library}.lean", *sorted((ROOT/library).glob("*.lean"))]:
        namespace = []
        module = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        for i, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            require(not FORBIDDEN.search(line), f"Review {path} line {i}")
            if line.startswith("namespace "):
                namespace.append(line.split()[1])
            if line.startswith("end "):
                require(namespace.pop() == line.split()[1], f"Bad namespace in {path}")
            if line.startswith("theorem "):
                name = ".".join([*namespace, line.split()[1]])
                require(name not in result, f"Duplicate {name}")
                result[name] = (module, i)
        require(not namespace, f"Open namespace in {path}")
    return result


def make_index(compiled, audit, original):
    mechanics, optics = source_map("DARC"), source_map("DARCOptics")
    expected = {**mechanics, **optics}
    require((len(mechanics), len(optics), len(expected)) == (74, 278, 352),
            "Part 1 source inventory changed")
    require(set(HEADLINES) <= expected.keys(), "Missing headline theorem")
    reports = original.read_text().splitlines()
    union = "[propext, Classical.choice, Quot.sound]"
    require(len(reports) == 74 and set(reports) ==
            {f"'{name}' depends on axioms: {union}" for name in mechanics},
            "Original theorem audit changed")
    checked = audit.read_text().splitlines()
    require(checked[-2:] == ["Checked 1273 declarations including generated auxiliaries.",
                             f"Axiom union {union}"], "Axiom inventory changed")
    inventory = {tuple(s.split()[1:]) for s in checked if s.startswith("THEOREM ")}
    by_name = {}
    for line in compiled.read_text(encoding="utf-8").splitlines():
        item = json.loads(line)
        name = item["theorem"]
        if name not in expected:  # Skip fields and generated declarations.
            continue
        module, start = expected[name]
        require((module, name) in inventory, f"No audited theorem {name}")
        require(item["module"] == module and item["start_line"] == start and name not in by_name,
                f"Source location mismatch for {name}")
        rel = module.replace(".", "/") + ".lean"
        payload = (ROOT/rel).read_bytes()
        lines = payload.decode("utf-8").splitlines()
        end = item["end_line"]
        require(start <= end <= len(lines) and len(lines[end-1]) == item["end_column"],
                f"Non-whole-line declaration for {name}")
        by_name[name] = dict(theorem=name, statement=item["statement"],
                             library=module.split(".")[0], module=module,
                             source_file=rel, start_line=start, end_line=end,
                             declaration="\n".join(lines[start-1:end]),
                             file_sha256=hashlib.sha256(payload).hexdigest())
    require(expected.keys() == by_name.keys(), f"Missing {expected.keys()-by_name.keys()}")
    tail = sorted(by_name.keys() - set(HEADLINES),
                  key=lambda name: (name in mechanics, *expected[name]))
    return "".join(json.dumps(by_name[n], ensure_ascii=False) + "\n" for n in HEADLINES+tail)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("compiled", "audit", "original"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--write", action="store_true", help="regenerate the dataset")
    args = parser.parse_args()
    rows = make_index(args.compiled, args.audit, args.original)
    if args.write:
        INDEX.parent.mkdir(exist_ok=True)
        INDEX.write_bytes(rows.encode("utf-8"))
    require(INDEX.read_bytes() == rows.encode("utf-8"),
            "The DARC I theorem index differs from the current Lean environment")
    print("Matched 74 mechanics and 278 optics statements to 352 dataset rows.")
    print(*args.audit.read_text().splitlines()[-2:], sep="\n")


if __name__ == "__main__":
    main()
