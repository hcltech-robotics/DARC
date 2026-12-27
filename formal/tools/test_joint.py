"""Run the three possible outcomes of the joint form test from Part 1."""

import json
from pathlib import Path

import transport as tr

if not __debug__:
    raise RuntimeError("Use plain python3 so all assertions run")


def run():
    scene = json.loads((Path(__file__).resolve().parents[1]/"examples/transport.json").read_text())
    result = tr.transport(scene)
    inverse = result["inverse_from_measurements"]
    good = inverse["consistency"]
    assert all(row["agrees"] for row in good.values()) and inverse["status"] == "recovered"
    c, d = result["old_footprint"], result["new_footprint"]
    k = tr.inv(scene["slopes"])
    l = tr.times(inverse["slope_precision"], inverse["relief_ratio"]**2)
    m = result["tangent_step"]
    for candidate in (m, tr.times(m, -1)):
        for ref, actual in ((c, d), (k, l)):
            predicted = tr.push(candidate, ref)
            assert max(abs(a-b) for x, y in zip(predicted, actual) for a, b in zip(x, y)) < 1e-9
    print("Consistent pair. Two tangent maps, with the same strain and unit cost 9.")

    # A physically possible slope lobe from stretching along the wrong axis.
    turned = tr.push([[0, 1], [-1, 0]], l)
    wrong = tr.joint_checks(c, k, d, turned, 2)
    assert wrong["spatial"]["agrees"] and wrong["angular"]["agrees"]
    assert not wrong["joint"]["agrees"]
    assert abs(wrong["joint"]["observed"]-1285) < 1e-8
    assert abs(wrong["joint"]["required"]-1105) < 1e-8
    old, new = result["measurements"]["old"], result["measurements"]["new"]
    bad = dict(new, pairs=[new["pairs"][i] for i in (1, 0, 2)])
    try:
        tr.recover(old, bad, k, scene["distance"], scene["tilt"])
    except ValueError as exc:
        assert "joint deformation test" in str(exc)
    else:
        raise AssertionError("wrong-axis change passed")
    print("Wrong axis. Both individual tests pass. Joint determinant 1285 versus 1105. No map.")

    redundant = tr.transport(dict(scene, slopes=[[1/16, 0], [0, 1/4]]))
    estimate = redundant["inverse_from_measurements"]
    assert estimate["status"] == "inconclusive"
    assert all(row["agrees"] for row in estimate["consistency"].values())
    print("Proportional pair. All tests pass. A continuum of maps fits the data.")


if __name__ == "__main__":
    run()
