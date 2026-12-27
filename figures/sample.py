"""Recreate figure 2 and the supplementary transport plots from the unmodified Part I numerical example. Run with python3 -B."""
import json
import math
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
release = here.parent / "formal"
sys.path.insert(0, str(release / "tools"))
import transport as tr

e = json.loads((release / "examples/transport.json").read_text())
t = tr.transport(e)
assert t["tangent_step"] == [[2, 0], [0, 1]]
assert t["old_footprint"] == [[1, 0], [0, 0.25]]
assert t["new_footprint"] == [[4, 0], [0, 0.25]]
assert e["view"] == e["light"]
angle = math.degrees(math.atan2(e["light"][0], e["light"][2]))

def row(deg):
    a = math.radians(deg)
    d = [math.sin(a), 0, math.cos(a)]
    return [deg] + [tr.brdf(p, e["fresnel"], d, d) for p in (e["slopes"], t["slopes"])]

normal, oblique = row(0), row(angle)
r = t["fixed_world_directions"]
assert math.isclose(oblique[1], r["old_brdf"])
assert math.isclose(oblique[2], r["attached_relief"])
assert math.isclose(normal[2] / normal[1], 8.0)
data = dict(normal=normal, oblique=oblique, curve=[row(i/8) for i in range(-200, 201)])
(here / "response.json").write_text(json.dumps(data, separators=(",", ":")) + "\n")
print(normal, oblique)

# Supplementary plot. Detector offsets are relative to each footprint centre.
footprints = (t["old_footprint"], t["new_footprint"])
mass = tr.depth(e["alpha"]) / tr.gaussian(footprints[0], [0, 0])
def profile(i):
    offset = i/40
    slope = i/400
    values = [tr.alpha(mass, c, [offset, 0]) for c in footprints]
    return [offset, *values, slope, *row(math.degrees(math.atan(slope)))[1:]]

profiles = [profile(i) for i in range(-200, 201)]
assert all(math.isclose(x,y) for x,y in zip(profiles[200][1:3], (0.75, 0.5)))
assert all(math.isclose(x,y) for x,y in zip(profiles[300][4:], oblique[1:]))
(here / "profiles.json").write_text(json.dumps(profiles, separators=(",", ":")) + "\n")
