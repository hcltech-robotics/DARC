"""DARC I. Numerical example of local deformation and optical recovery.

This illustration uses floating-point arithmetic, an explicit Schlick Fresnel factor and separable Smith masking.
All vectors are columns and matrices are stored by rows.
"""
from __future__ import annotations

import argparse
import json
import math
from pathlib import Path


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def vector(v, n):
    require(isinstance(v, list) and len(v) == n, f"expected {n} coordinates")
    require(all(type(x) in (float, int) and math.isfinite(x) for x in v),
            "coordinates must be finite")
    return list(map(float, v))


def scalar(x):
    return vector([x], 1)[0]


def add(a, b):
    return [x+y for x, y in zip(a, b, strict=True)]


def sub(a, b):
    return [x-y for x, y in zip(a, b, strict=True)]


def scale(a, t):
    return [x*t for x in a]


def dot(a, b):
    return math.fsum(x*y for x, y in zip(a, b, strict=True))


def norm(a):
    return math.sqrt(dot(a, a))


def unit(a):
    n = norm(a)
    require(n > 0, "zero direction")
    return scale(a, 1/n)


def cross(a, b):
    return [a[i]*b[j]-a[j]*b[i] for i, j in [(1, 2), (2, 0), (0, 1)]]


def transpose(a):
    return list(map(list, zip(*a, strict=True)))


def mv(a, v):
    return [dot(row, v) for row in a]


def mm(a, b):
    return transpose([mv(a, column) for column in transpose(b)])


def times(a, c):
    return [scale(row, c) for row in a]


def push(m, c):
    result = mm(mm(m, c), transpose(m))
    # Average the two round-off paths so a later step can consume the covariance.
    return [[(x+y)*0.5 for x, y in zip(row, col)] for row, col in zip(result, transpose(result))]


def det(a):
    if len(a) == 3:
        return dot(a[0], cross(a[1], a[2]))
    return a[0][0]*a[1][1] - a[0][1]*a[1][0]


def inv(a):
    size = max(abs(z) for row in a for z in row)
    require(abs(det(a)) > 1e-13*size**len(a), "singular or ill-conditioned matrix")
    if len(a) == 2:
        adj = [[a[1][1], -a[0][1]], [-a[1][0], a[0][0]]]
    else:
        adj = transpose([cross(a[1], a[2]), cross(a[2], a[0]), cross(a[0], a[1])])
    return times(adj, 1/det(a))


def trace(a):
    return sum(row[i] for i, row in enumerate(a))


def covariance(a, n):
    require(isinstance(a, list) and len(a) == n, f"expected {n} covariance rows")
    a = [vector(row, n) for row in a]
    require(a == transpose(a), "covariance must be symmetric")
    require(a[0][0] > 0 and det([row[:2] for row in a[:2]]) > 0 and det(a) > 0,
            "covariance must be positive definite")
    return a


def fit(material, current, weights):
    dual = [scale(x, w) for x, w in zip(material, weights, strict=True)]
    return mm(mm(transpose(current), dual), inv(mm(transpose(material), dual)))


def frame(f):
    u, v = transpose(f)
    n = unit(cross(u, v))
    x = unit(u)
    basis = transpose([x, cross(n, x), n])
    return basis, mm(transpose(basis)[:2], f)


def advance(f, g, volume):
    require(volume > 0, "volume ratio must be positive")
    u, a = frame(f)
    v, b = frame(g)
    m = mm(b, inv(a))
    h = volume / det(m)
    local = [m[0]+[0.0], m[1]+[0.0], [0.0, 0.0, h]]
    ambient = mm(mm(v, local), transpose(u))
    return ambient, m, h, u, v


def footprint(s, basis):
    return push(transpose(basis)[:2], s)


def quad(p, precision):
    return dot(p, mv(precision, p))


def gaussian(c, x):
    return math.exp(-0.5 * quad(x, inv(c))) / (2*math.pi*math.sqrt(det(c)))


def alpha(mass, c, x):
    return -math.expm1(-mass*gaussian(c, x))


def depth(a):
    require(0 < a < 1, "opacity outside the measurable range")
    return -math.log1p(-a)


def smith(p, d):
    """Smith G1 for centred Gaussian slopes with covariance p."""
    variance = quad(d[:2], p)
    if variance <= 0:
        return 1.0
    z = d[2]/math.sqrt(variance)
    loss = math.exp(-0.5*z*z)/(math.sqrt(2*math.pi)*z) - 0.5*math.erfc(z/math.sqrt(2))
    return 1/(1+max(0.0, loss))


def brdf(p, f0, l, v):
    """Local scalar reflection in inverse steradians. Both directions point out."""
    if min(l[2], v[2]) <= 0:
        return 0.0
    h = unit(add(l, v))
    slopes = [-h[0]/h[2], -h[1]/h[2]]
    ndf = gaussian(p, slopes)/h[2]**4
    fresnel = f0 + (1-f0)*max(0.0, 1-dot(l, h))**5
    return fresnel*smith(p, l)*smith(p, v)*ndf/(4*l[2]*v[2])


def reflect(l, basis):
    n = transpose(basis)[2]
    return sub(scale(n, 2*dot(n, l)), l)


def samples(c, p, f0, mass, distance, tilt):
    """Four isolated alpha samples, one normal return and three oblique pairs."""
    normal = [0.0, 0.0, 1.0]
    offsets, pairs = [], []
    for w in [[1, 0], [0, 1], [1, 1]]:
        offsets.append(alpha(mass, c, scale(w, distance)))
        l = unit(scale(w, -tilt)+[1.0])
        v = [-l[0], -l[1], l[2]]
        pairs.append([brdf(p, f0, l, l), brdf(p, f0, l, v)])
    return {"alpha": alpha(mass, c, [0, 0]), "offsets": offsets,
            "gloss": brdf(p, f0, normal, normal), "pairs": pairs}


def angular_form(delta, r):
    x, y, z = scale(delta, 1/r**2)
    off = (z-x-y)*0.5
    return [[x, off], [off, y]]


def spatial(scan, d):
    t = depth(scan["alpha"])
    return inv(angular_form([-2*math.log(depth(x)/t) for x in scan["offsets"]], d))


def mixed(a, b):
    j = [[0, 1], [-1, 0]]
    x, y = mm(mm(a, j), b), mm(mm(b, j), a)
    return [sub(u, v) for u, v in zip(x, y)]


def joint_checks(c, k, d, l, area):
    """Three necessary and sufficient determinant equalities in exact arithmetic.

    The tolerance here is a numerical demonstration, with no noise certificate.
    """
    def plus(a, b):
        return [add(u, v) for u, v in zip(a, b, strict=True)]
    result = {}
    for label, ref, new in (("spatial", c, d), ("angular", k, l),
                            ("joint", plus(c, k), plus(d, l))):
        observed, required = det(new), area**2*det(ref)
        require(math.isfinite(required) and math.isfinite(observed) and min(observed, required) > 0,
                "invalid or unresolved determinant")
        result[label] = {"observed": observed, "required": required,
                         "agrees": math.isclose(observed, required, rel_tol=1e-7)}
    return result


def recover(before, after, initial_precision, distance, tilt):
    """No tangents, neighbour positions, height or Fresnel factor enter this inverse."""
    c, d = spatial(before, distance), spatial(after, distance)
    k = initial_precision
    area = depth(before["alpha"])/depth(after["alpha"])
    h2 = area*before["gloss"]/after["gloss"]
    logs = []
    for (a, b), (v, w) in zip(before["pairs"], after["pairs"], strict=True):
        require(min(a, b, v, w) > 0, "specular reading below numerical resolution")
        logs.append(-2 * (math.log(v) - math.log(w) - math.log(a) + math.log(b)))
    difference = angular_form(logs, tilt)
    precision = [add(u, v) for u, v in zip(k, difference)]
    l = times(precision, h2)
    h = mixed(c, k)
    design = [[q[0][0], 2*q[0][1], q[1][1]] for q in (c, k, h)]
    rhs = [trace(d), trace(l), trace(mixed(d, l))/area]
    size = [norm(row) for row in design]
    # Scale against the two original form norms so near-proportional forms
    # cannot pass merely by normalising an almost-zero third row.
    for matrix in (c, k, d, l):
        covariance(matrix, 2)
    checks = joint_checks(c, k, d, l, area)
    result = dict(area_ratio=area, relief_ratio=math.sqrt(h2), slope_precision=precision,
                  consistency=checks)
    require(all(v["agrees"] for v in checks.values()),
            "the calibrated forms fail the joint deformation test at numerical tolerance")
    if abs(det(design)) <= 1e-10*(size[0]*size[1])**2:
        return dict(result, status="inconclusive", reason="redundant or ill-conditioned shapes")
    x, y, z = mv(inv([scale(row, 1/t) for row, t in zip(design, size)]),
                 [b/t for b, t in zip(rhs, size)])
    g = [[x, y], [y, z]]
    require(x > 0 and det(g) > 0 and math.isclose(det(g), area*area, rel_tol=1e-6),
            "inconsistent recovered metric")
    return dict(result, status="recovered", metric=g, cost=(x-1)**2+(z-1)**2+2*y*y)


def transport(data):
    material, weights, source, dest = [], [], [], []
    for row in data["neighbours"]:
        xy = vector(row["material"], 2)
        y = vector(row["offset"], 3)
        weight = scalar(row["weight"])
        require(weight >= 0, "negative weight")
        material.append(xy)
        weights.append(weight)
        source.append(y)
        dest.append(add(y, vector(row["increment"], 3)))
    require(len(weights) >= 2, "need at least two independent neighbours")
    f = fit(material, source, weights)
    g = fit(material, dest, weights)
    volume = scalar(data["volume_ratio"])
    a, m, h, u, v = advance(f, g, volume)
    p = covariance(data["slopes"], 2)
    s = covariance(data["covariance"], 3)
    t = push(a, s)
    new_slopes = push(times(transpose(inv(m)), h), p)
    c, d = footprint(s, u), footprint(t, v)
    f0 = scalar(data["fresnel"])
    require(0 < f0 <= 1, "normal Fresnel factor must be in (0,1]")
    l, eye = unit(vector(data["light"], 3)), unit(vector(data["view"], 3))
    mass = depth(scalar(data["alpha"])) / gaussian(c, [0, 0])
    distance, tilt = scalar(data["distance"]), scalar(data["tilt"])
    require(min(distance, tilt) > 0, "position and slope steps must be positive")
    before = samples(c, p, f0, mass, distance, tilt)
    after = samples(d, new_slopes, f0, mass, distance, tilt)
    inverse = recover(before, after, inv(p), distance, tilt)
    def response(basis, slopes):
        return brdf(slopes, f0, mv(transpose(basis), l), mv(transpose(basis), eye))
    return {
        "old_fit": f, "new_fit": g, "tangent_step": m, "world_step": a,
        "centre": add(vector(data["centre"], 3), vector(data["displacement"], 3)),
        "covariance": t, "slopes": new_slopes,
        "old_footprint": c, "new_footprint": d, "mirror": [reflect(l, u), reflect(l, v)],
        "area_ratio": det(m), "height_ratio": h,
        "mechanical_relative_metric": mm(transpose(m), m),
        "measurements": {"old": before, "new": after},
        "normal_brdf_ratio": after["gloss"]/before["gloss"],
        "fixed_world_directions": {
            "old_brdf": response(u, p), "fixed_local_law": response(v, p),
            "attached_relief": response(v, new_slopes)},
        "inverse_from_measurements": inverse,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path)
    args = parser.parse_args()
    try:
        result = transport(json.loads(args.path.read_text()))
        print(json.dumps(result, indent=2, allow_nan=False))
    except (KeyError, ValueError, TypeError, ArithmeticError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
