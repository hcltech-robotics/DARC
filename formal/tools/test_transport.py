"""Regression checks for the floating-point demonstration, independent of Lean."""

from copy import deepcopy
import json
import math
from pathlib import Path
import random

import transport as tr

if not __debug__:
    raise RuntimeError("Use plain python3 so all assertions run")

ROOT = Path(__file__).resolve().parents[1]
DEMO = json.loads((ROOT/"examples/transport.json").read_text())


def error(a, b):
    if isinstance(a, list):
        return max(error(x, y) for x, y in zip(a, b, strict=True))
    return abs(a-b)


def check(a, b, tol=1e-9):
    assert error(a, b) < tol, (a, b)


def reject(d):
    try:
        tr.transport(d)
    except ValueError:
        return
    raise AssertionError("malformed demonstration input passed")


def fixtures():
    t = tr.transport(DEMO)
    check(t["normal_brdf_ratio"], 8)
    check(t["measurements"]["new"]["alpha"], 0.5)
    check(t["slopes"], [[1/256, 0], [0, 1/64]])
    check(t["inverse_from_measurements"]["cost"], 9)
    check(t["inverse_from_measurements"]["metric"], [[4, 0], [0, 1]])
    f = t["fixed_world_directions"]
    check(f["old_brdf"], f["fixed_local_law"])
    check(f["attached_relief"]/f["old_brdf"], 8*math.exp(-7.5))
    tilt = deepcopy(DEMO)
    for p in tilt["neighbours"]:
        x, _ = p["material"]
        p["increment"] = [-x/5, 0, -3*x/5]
    tilt["light"] = [0, 0, 1]
    t = tr.transport(tilt)
    check(t["inverse_from_measurements"]["cost"], 0)
    check(t["mirror"], [[0, 0, 1], [24/25, 0, 7/25]])
    check(t["normal_brdf_ratio"], 1)
    singular = dict(DEMO, slopes=[[1/16, 0], [0, 1/4]])
    assert tr.transport(singular)["inverse_from_measurements"]["status"] == "inconclusive"
    for key, v in (("neighbours", DEMO["neighbours"][3:5]), ("slopes", [[1, 2], [2, 1]]),
                   ("light", [0, 0, 0]), ("alpha", 1), ("volume_ratio", 0)):
        reject(dict(DEMO, **{key: v}))
    invalid = deepcopy(DEMO)
    for row in invalid["neighbours"]:
        row["increment"][0] *= -1
    reject(invalid)


def random_cases(n):
    rng = random.Random(1717)

    def rand(magnitude):
        return rng.uniform(-magnitude, magnitude)

    def change(s):
        for p in s["neighbours"]:
            p["increment"] = [rand(0.32) for _ in range(3)]
        s["volume_ratio"] = rng.uniform(0.8, 1.3)

    worst = [0, 0, 0]
    for _ in range(n):
        s = deepcopy(DEMO)
        s["covariance"] = [[1, 0.21, -0.05], [0.21, 0.49, 0.02], [-0.05, 0.02, 0.1]]
        s["slopes"] = [[0.085, 0.022], [0.022, 0.12]]
        for p in s["neighbours"]:
            p["offset"] = tr.add(p["offset"], [rand(0.26) for _ in range(3)])
            p["weight"] = rng.uniform(0.7, 2)
        change(s)
        t = tr.transport(s)
        b = deepcopy(s)
        for p in b["neighbours"]:
            p["offset"] = tr.add(p["offset"], p["increment"])
        change(b)
        b.update(centre=t["centre"], covariance=t["covariance"], slopes=t["slopes"],
                 alpha=t["measurements"]["new"]["alpha"])
        second = tr.transport(b)
        combined = deepcopy(s)
        for p, delta in zip(combined["neighbours"], b["neighbours"]):
            p["increment"] = tr.add(p["increment"], delta["increment"])
        combined["volume_ratio"] *= b["volume_ratio"]
        combined["displacement"] = tr.add(s["displacement"], b["displacement"])
        direct = tr.transport(combined)
        for key in ("covariance", "slopes", "centre"):
            worst[0] = max(worst[0], error(second[key], direct[key]))
        for r, state in zip((t, second, direct), (s, b, combined)):
            check(tr.det(r["world_step"]), state["volume_ratio"])
            check(tr.mm(r["world_step"], r["old_fit"]), r["new_fit"])
            check(tr.push(r["tangent_step"], r["old_footprint"]), r["new_footprint"])
            check(r["normal_brdf_ratio"], r["area_ratio"]**3 / state["volume_ratio"]**2)
            shape = r["inverse_from_measurements"]
            check(shape["relief_ratio"], r["height_ratio"])
            worst[1] = max(worst[1], error(shape["metric"], r["mechanical_relative_metric"]))
            # Numerical directional reciprocity at the same local directions.
            l, v = [tr.unit([rand(1), rand(1), 0.7]) for _ in range(2)]
            worst[2] = max(worst[2], error(tr.brdf(r["slopes"], 0.04, l, v),
                                           tr.brdf(r["slopes"], 0.04, v, l)))
    assert max(worst) < 1e-8, worst
    print(f"{n} three-state trials, seed 1717. Maximum absolute errors for composition, "
          "metric and reciprocity " + ", ".join(f"{d:.3g}" for d in worst))


if __name__ == "__main__":
    fixtures()
    random_cases(256)
