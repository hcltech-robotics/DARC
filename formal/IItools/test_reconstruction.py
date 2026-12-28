"""Independent double-precision checks of the DARC II equations.

Only the Python standard library is used. This is a regression test on
synthetic data, not a numerical stability certificate or a camera model fit.
"""

from fractions import Fraction as F
from math import cos, exp, expm1, isfinite, log, log1p, pi, sin, sqrt
from random import Random

rng = Random(20261227)
rand = rng.uniform
worst = {}
TOL = 1e-9
IDENTITY = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]


def transpose(a):
    return list(map(list, zip(*a)))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def mm(a, b):
    return [[dot(row, col) for col in transpose(b)] for row in a]


def mv(a, b):
    return [dot(row, b) for row in a]


def push(m, a):
    return mm(mm(m, a), transpose(m))


def scale(c, a):
    return [[c*x for x in row] for row in a]


def det(a):
    return a[0][0]*a[1][1] - a[0][1]*a[1][0]


def inv(a):
    return scale(1/det(a), [[a[1][1], -a[0][1]], [-a[1][0], a[0][0]]])


def block(m, s, d=(0, 0)):
    return [m[0]+[d[0]], m[1]+[d[1]], [0, 0, s]]


def square(a):
    return mm(a, transpose(a))


def orientation():
    x, y, z = (rand(-pi, pi) for _ in range(3))
    rx = [[1, 0, 0], [0, cos(x), -sin(x)], [0, sin(x), cos(x)]]
    ry = [[cos(y), 0, sin(y)], [0, 1, 0], [-sin(y), 0, cos(y)]]
    rz = block([[cos(z), -sin(z)], [sin(z), cos(z)]], 1)
    return mm(mm(rx, ry), rz)


def check(label, a, b):
    if isinstance(a, (list, tuple)):
        for u, v in zip(a, b, strict=True):
            check(label, u, v)
    else:
        error = abs(a-b)
        if not isfinite(error) or error > TOL:
            raise ValueError((label, a, b, error))
        worst[label] = max(worst.get(label, 0), error)


def offsets(d):
    return [[d, 0], [0, d], [d, d]]


def form(d, vals):
    a, b, z = vals
    cross = (z-a-b)/2
    return scale(1/d**2, [[a, cross], [cross, b]])


def density(a, p):
    return exp(-dot(p, mv(inv(a), p))/2) / (2*pi*sqrt(det(a)))


def acquire(world, axes, theta, d, w):
    # Orthographic detector rows are world-space directions.
    def sample(t):
        plane = mm([[cos(t), 0, sin(t)], [0, 1, 0]], transpose(axes))
        footprint = push(plane, world)
        return [-expm1(-w*density(footprint, p)) for p in [[0, 0], *offsets(d)]]
    return [sample(0), sample(theta), sample(-theta)]


def attenuation(a):
    return -log1p(-a)


def reconstruct(reading, theta, d):
    def view(samples):
        centre, *others = map(attenuation, samples)
        return inv(form(d, [-2*log(z/centre) for z in others]))
    a, plus, minus = map(view, reading)
    c, t = cos(theta), sin(theta)
    b = [(plus[0][0]-minus[0][0])/(4*c*t), (plus[0][1]-minus[0][1])/(2*t)]
    v = (plus[0][0]+minus[0][0]-2*c*c*a[0][0])/(2*t*t)
    return [a[0]+[b[0]], a[1]+[b[1]], b+[v]]


def front(s):
    return [s[0][:2], s[1][:2]]


def adapted(s):
    a = front(s)
    u = [s[0][2]/sqrt(s[2][2]), s[1][2]/sqrt(s[2][2])]
    mate = mv(a, [-u[1], u[0]])
    return transpose([u, [x/sqrt(det(a)) for x in mate]])


def glints(p, step, exposures, f):
    # Coaxial and mirror half-slopes are respectively u and zero.
    z = density(p, [0, 0])
    def pair(u, exposure):
        normal, oblique, mask = exposure
        q = 1 + dot(u, u)
        return [normal*mask*q**3*density(p, u)/4, oblique*mask*q*z/4]
    return [f*z/4] + [pair(u, e) for u, e in zip(offsets(step), exposures, strict=True)]


def precision(g, step, exposures):
    values = [-2*log((a/b)*(e[1]/e[0])/(1+dot(u, u))**2)
              for (a, b), e, u in zip(g[1:], exposures, offsets(step), strict=True)]
    return form(step, values)


def eight(scan):
    face, plus, minus = scan
    return (*face, plus[0], minus[0], plus[2], plus[3])


def reduced(values, theta, d):
    """Decode only the eight retained scalars, with no access to the discarded rays."""
    peak, x, y, diag, a, b, vertical, diagonal = map(attenuation, values)
    c, t = cos(theta), sin(theta)
    C = inv(form(d, [-2*log(v/peak) for v in (x, y, diag)]))
    weight = peak * 2*pi * sqrt(det(C))
    U, V = ((weight/(2*pi*v))**2 for v in (a, b))
    e = C[1][1]
    qdiff = -2*log(diagonal/a) + 2*log(vertical/a)
    cross_plus = (e - U*qdiff/(d*d))/2
    cross_minus = 2*c*C[0][1] - cross_plus
    A = (U + cross_plus**2)/e
    B = (V + cross_minus**2)/e
    mixed = [(A-B)/(4*c*t), (cross_plus-cross_minus)/(2*t)]
    normal = (A+B-2*c*c*C[0][0])/(2*t*t)
    return [C[0]+[mixed[0]], C[1]+[mixed[1]], mixed+[normal]], weight


def reduced_pair(before, after, theta0, theta1, d0, d1, m, s0, s1, w):
    x, w0 = reduced(eight(before), theta0, d0)
    y, w1 = reduced(eight(after), theta1, d1)
    check("eight covariance", (x, y), (s0, s1))
    check("eight weight", (w0, w1), (w, w))
    check("eight motion", mm(adapted(y), inv(adapted(x))), m)
    # An omitted value cannot be a consistency check in this experiment.
    altered = [after[0], after[1], list(after[2])]
    altered[2][1] /= 2
    if eight(altered) != eight(after):
        raise AssertionError("the decoder read a discarded ray")


class RawMismatch(ValueError):
    """An admissible ratio was insufficient to reproduce an absolute sample."""

    def __init__(self, channel, error):
        super().__init__(channel, error)
        self.channel, self.error = channel, error


def residual(recorded, predicted):
    if isinstance(recorded, (tuple, list)):
        return max(residual(x, y) for x, y in zip(recorded, predicted, strict=True))
    error = abs(recorded - predicted)
    if not isfinite(error):
        raise ValueError("non-finite raw residual")
    return error


def validate(scan, theta, d, returns, step, exposures, fresnel):
    """Recover a single state's parameters and test every absolute sample.

    The reference parameters used by the fixture generator never enter this
    calculation. One recovered front weight must explain all three detectors.
    """
    cov = reconstruct(scan, theta, d)
    k = precision(returns, step, exposures)
    a = front(cov)
    if not (a[0][0] > 0 and det(a) > 0 and k[0][0] > 0 and det(k) > 0):
        raise ValueError("invalid recovered form")
    mixed = cov[2][:2]
    if not cov[2][2] > dot(mixed, mv(inv(a), mixed)):
        raise ValueError("invalid recovered spatial covariance")
    weight = attenuation(scan[0][0])*2*pi*sqrt(det(a))
    if not isfinite(weight) or weight <= 0:
        raise ValueError("invalid recovered extinction weight")
    # In local coordinates the pose is the identity. Both tilted centres
    # have to fit the front-derived weight, even when all ratios agree.
    predicted = acquire(cov, IDENTITY, theta, d, weight)
    angular = glints(inv(k), step, exposures, fresnel)
    errors = {"opacity": residual(scan, predicted), "BRDF": residual(returns, angular)}
    for channel, error in errors.items():
        if error > TOL:
            raise RawMismatch(channel, error)
    for channel, error in errors.items():
        worst[channel] = max(worst.get(channel, 0), error)
    return cov, k, weight


def expect_rejection(stats, channel, *readings):
    try:
        validate(*readings)
    except RawMismatch as exc:
        if exc.channel != channel:
            raise
        stats[channel].append(exc.error)
    else:
        raise AssertionError(f"undetected absolute {channel} error")


def controls(stats, after, theta, d, returns, step, later, f, x, y, m, first_k, relief, weight):
    # Either modification preserves all ratios in the affected detector/pair.
    scaled = [returns[0], [2*v for v in returns[1]], *returns[2:]]
    expect_rejection(stats, "BRDF", after, theta, d, scaled, step, later, f)
    doubled = [-expm1(-2*attenuation(v)) for v in after[1]]
    expect_rejection(stats, "opacity", [after[0], doubled, after[2]], theta, d,
                     returns, step, later, f)

    # A target label swap is a valid opposite motion. No residual should
    # reject it. Check the alternative prediction and the decoded sign.
    swap = [after[0], after[2], after[1]]
    z, last, w = validate(swap, theta, d, returns, step, later, f)
    check("weight", w, weight)
    opposite = mm(adapted(z), inv(adapted(x)))
    check("swap sign", opposite, scale(-1, m))
    check("swap rays", z, push(block([[-1, 0], [0, -1]], 1), y))
    predicted_slopes = push(scale(relief, transpose(inv(opposite))), inv(first_k))
    check("swap slopes", inv(last), predicted_slopes)
    check("swap glints", glints(predicted_slopes, step, later, f), returns)


def rounding_example():
    # One particular 8-bit quantiser, not a general bound on detection.
    x = [[1, 0, 0.001], [0, 1, 0], [0.001, 0, 1]]
    y = push(block([[-1, 0], [0, -1]], 1), x)
    a, b = (acquire(c, IDENTITY, pi/4, 1, 1) for c in (x, y))
    def codes(scan):
        return [round(255*v) for row in scan for v in row]
    gap = residual(a, b)
    if not 0.00013573 < gap < 0.00013575 or codes(a) != codes(b):
        raise AssertionError(("unexpected quantisation result", gap, a, b))
    print(f"8-bit example: largest raw opacity difference {gap:.8f}, all 12 codes agree.")


def trials(n):
    stats = {"BRDF": [], "opacity": []}
    for idx in range(n):
        def r():
            return rand(0.7, 1.4)
        def t():
            return rand(-0.32, 0.32)
        b0 = rand(0.15, 0.48) * (-1 if idx % 2 else 1)
        s0 = square([[r(), 0, 0], [t(), r(), 0], [b0, t(), r()]])
        phi = rand(-pi, pi)
        m = mm([[cos(phi), -sin(phi)], [sin(phi), cos(phi)]], [[r(), t()], [0, r()]])
        s, h, w, step, f = r(), r(), r(), rand(0.4, 0.9), 0.04
        p0 = inv(front(s0)) if idx % 4 == 0 else square([[r(), 0], [t(), r()]])
        p1 = push(scale(h, transpose(inv(m))), p0)
        a, b = orientation(), orientation()
        world0 = push(a, s0)
        worldmap = mm(mm(b, block(m, s)), transpose(a))
        world1 = push(worldmap, world0)
        angle0, angle1 = rand(0.28, 1.21), -rand(0.28, 1.21)
        d0, d1 = r(), r()
        before = acquire(world0, a, angle0, d0, w)
        after = acquire(world1, b, angle1, d1, w)
        exposures = [(rand(0.05, 0.4), rand(0.1, 0.5), rand(0.3, 1)) for _ in range(3)]
        later = [(0.8*x, 0.8*y, rand(0.3, 1)) for x, y, _ in exposures]
        g0, g1 = glints(p0, step, exposures, f), glints(p1, step, later, f)

        # Inversion uses only the two sets of 12 + 7 readings and calibrations.
        x, k, w0 = validate(before, angle0, d0, g0, step, exposures, f)
        y, final_k, w1 = validate(after, angle1, d1, g1, step, later, f)
        check("conserved weight", w0, w1)
        decode = mm(adapted(y), inv(adapted(x)))
        bulk = sqrt(y[2][2]/x[2][2])
        recovered = mm(mm(b, block(decode, bulk)), transpose(a))
        area = attenuation(before[0][0])/attenuation(after[0][0])
        relief = sqrt(area*g0[0]/g1[0])
        changed = [dot(u, mv(k, u))-2*log((c/d)/(a0/b1))
                   for u, (a0, b1), (c, d) in zip(offsets(step), g0[1:], g1[1:], strict=True)]
        corrected = scale(relief**2, form(step, changed))
        check("covariance", x, s0)
        check("covariance", y, push(block(m, s), s0))
        check("weight", w0, w)
        check("tangent", decode, m)
        check("world", recovered, worldmap)
        check("bulk", bulk, s)
        check("area", area, det(m))
        check("relief", relief, h)
        check("slopes", inv(k), p0)
        check("angular", corrected, push(decode, k))
        check("angular", corrected, scale(relief**2, final_k))
        reduced_pair(before, after, angle0, angle1, d0, d1, m, s0, push(block(m, s), s0), w)
        controls(stats, after, angle1, d1, g1, step, later, f, x, y, m, k, relief, w0)

        # Reversing M with a suitable normal shear preserves the full covariance.
        shear = [2*z/s0[2][2] for z in mv(m, [s0[0][2], s0[1][2]])]
        check("shear", push(block(scale(-1, m), s, shear), s0), push(block(m, s), s0))
        aligned = block(front(s0), s0[2][2])
        check("aligned", push(block(m, s), aligned), push(block(scale(-1, m), s), aligned))

    print(f"Eight fixed readings per state: {n}/{n} covariance, weight and signed motion checks passed.")
    for name, failures in stats.items():
        if len(failures) != n or min(failures) <= TOL:
            raise AssertionError(("negative control", name, len(failures)))
        print(f"{name}: {n}/{n} corrupt targets rejected, smallest residual {min(failures):.3e}.")
    print(f"Tilt swap: {n}/{n} targets still fit all readings and decode the opposite map.")


def alias():
    # At 45 degrees the first variance of the tilted view is (a+v)/2 + b.
    for a, b, v, c, z, expected in [
        (1, F(5,16), F(1), -F(3,16), F(2), F(21,16)),
        (4, F(5,16), F(1,4), F(3,16), F(1,2), F(39,16)),
    ]:
        if not ((a+v)/2+b == (a+z)/2+c == expected and (a+v)/2-b != (a+z)/2-c):
            raise ValueError("One-tilt example")
    print("One-tilt alias at 45 degrees: 21/16, 39/16. Opposite projections differ.")


if __name__ == "__main__":
    alias()
    rounding_example()
    trials(512)
    print("512 deterministic round trips (128 proportional). Absolute tolerance 1e-9.")
    print("Worst absolute entry errors:", " ".join(f"{k}={v:.3e}" for k, v in sorted(worst.items())))
