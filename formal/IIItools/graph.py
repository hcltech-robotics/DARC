"""Rebuild the public theorem dependency graph from elaborated Lean declarations."""

import argparse
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TARGET = ROOT / "data" / "theorem-dependencies.jsonl"
OPT = "DARC.Optimisation."


def require(test, message):
    if not test:
        raise ValueError(message)


def rows(path):
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines()]


def graph(path):
    raw = rows(path)
    declarations = {row["name"]: row for row in raw}
    require(len(raw) == len(declarations) == 3543, "Unexpected local environment")
    public = {}
    for name, count in (("theorems", 352), ("signed-theorems", 139), ("optimisation-theorems", 104),
                        ("view-theorems", 376)):
        part = rows(ROOT / "data" / (name + ".jsonl"))
        require(len(part) == count, name)
        for row in part:
            key = row["theorem"]
            require(key not in public and declarations[key]["module"] == row["module"], key)
            public[key] = row["module"]

    # Stop at the next public theorem, walking through definitions, private
    # lemmas and compiler-generated helpers. The complete graph can be recovered
    # with IIItools/Dependencies.lean. Mathematical relevance is not inferred.
    def uses(key, stop):
        todo = list(declarations[key]["uses"])
        seen = {key}
        found = set()
        while todo:
            item = todo.pop()
            if item in seen:
                continue
            seen.add(item)
            if item in public:
                found.add(item)
                if stop:
                    continue
            todo.extend(declarations[item]["uses"])
        return sorted(found)

    # Guard the mathematical bridges used in the programme guide.
    bridges = {
        "Evidence.raw_costs_iff": ["oriented_range", "DARC.Optics.Signed.optical_existence_iff",
                                   "DARC.Optics.Signed.Validated.fits_iff"],
        "oriented_range": ["DARC.Optics.sharp_interval", "DARC.Optics.Joint.compatible_iff"],
        "Poisson.oriented_range": ["Poisson.trace_range", "Poisson.completed_square",
                                   "DARC.Optics.realise_trace"],
        "Evidence.poisson_costs_iff": ["Poisson.oriented_range", "Evidence.residual_fits_iff",
                                      "DARC.Optics.Signed.optical_existence_iff"],
        "Evidence.poisson_unique_iff": ["Evidence.poisson_costs_iff", "Poisson.endpoints_eq_iff"],
        "Proposal.check_iff": ["Evidence.checks_iff", "DARC.Optics.System.decompose"],
        "Proposal.backtracking_iff": ["eventual_margin", "admissible_iff_segment", "DARC.shell_step"],
        "Proposal.observed_backtracking_iff": ["Acquisition.registered", "Proposal.exact_decision"],
        "Proposal.candidate_backtracking_iff": ["Proposal.check_iff", "DARC.shell_step"],
        "Blind.persistent_ambiguity": ["Blind.identical_laws", "Blind.opposite_slopes"],
    }
    for name, required in bridges.items():
        closure = set(uses(OPT + name, False))
        for key in required:
            require((key if key.startswith("DARC.") else OPT + key) in closure,
                    f"Missing dependency {name} -> {key}")
    camera_bridges = {
        "Geometry.three_scans": ["Geometry.three_views", "Geometry.remaining_line"],
        "scan_spec": ["second_direction", "pair_covers"],
        "Protocol.exact_strategy_iff": ["two_iff", "Protocol.separates"],
        "Sensor.from_snapshots": ["design_spec", "Sensor.actual_pool", "Sensor.read_correct"],
        "Optima.costs": ["DARCIV.Sharp.every_detector", "DARCIV.Example.diagonal_energy"],
        "compact_noisy_iff": ["local_constancy", "compact_iff"],
        "Precision.pointwise_only": ["collapse_iff", "Refinement.refine_iff"],
    }
    prefix = "DARCIV.Continuum."
    for name, required in camera_bridges.items():
        closure = set(uses(prefix + name, False))
        for key in required:
            require((key if key.startswith("DARCIV.") else prefix + key) in closure,
                    f"Missing dependency {name} -> {key}")
    for key, module in public.items():
        if module == "DARCIII.Path":
            require(all(public[t].split(".")[0] in {"DARC", "DARCIII"}
                        for t in uses(key, False)), "Unexpected optical dependency")
    output = [dict(theorem=k, module=public[k], uses=uses(k, True)) for k in sorted(public)]
    print(f"Elaborated graph: {len(raw)} declarations, {len(output)} public theorems, "
          f"{sum(len(r['uses']) for r in output)} public dependency edges, {len(bridges)+len(camera_bridges)} bridge checks.")
    return "".join(json.dumps(row, ensure_ascii=False) + "\n" for row in output).encode()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("declarations", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    data = graph(args.declarations)
    if args.write:
        TARGET.write_bytes(data)
    require(TARGET.read_bytes() == data, "The public dependency graph is stale")
