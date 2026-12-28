"""Small standalone illustration for DARC-IV. Python 3.10+, no packages.

Give directions in a common orthonormal world frame. Nonzero integer or
Fraction triples represent whole unoriented lines, without normalisation.
These functions use exact rational arithmetic. They are a separate
implementation, not code extracted from the Lean development.
"""
from fractions import Fraction as Q


def line(v):
    v = tuple(v)
    if len(v) != 3 or not all(isinstance(a, (int, Q)) for a in v) or not any(v):
        raise ValueError("Expected three rational coordinates and a nonzero line")
    return tuple(map(Q, v))


def cross(x, y):
    a, b, c = x
    i, j, k = y
    return b*k-c*j, c*i-a*k, a*j-b*i


def choose_views(front, permitted):
    """Indices of at most two views that preserve exact decision coverage.

    The menu order sets the preference. In exact arithmetic antipodal
    lines, camera roll and translation add no independent projection.
    Caller supplies calibrated, registered, reachable orthographic views.
    """
    n = line(front)
    rays = tuple(map(line, permitted))
    first = next((i for i, a in enumerate(rays) if any(cross(n, a))), None)
    if first is None:
        return ()
    second = next((j for j, b in enumerate(rays)
                   if any(cross(n, b)) and any(cross(rays[first], b))), None)
    return (first,) if second is None else (first, second)


def rational(*values):
    if not all(isinstance(x, (int, Q)) for x in values):
        raise ValueError("Use integers or fractions.Fraction for exact readings")
    return tuple(map(Q, values))


def energy(z, t=1):
    """Worked family only. z = true side cross term, t = normal variance."""
    z, t = rational(z, t)
    if t <= 0:
        raise ValueError("Normal variance must be positive")
    return (1+8*z*z/t)**2-1


def interval(z, t, error, *, known_normal=False):
    """A conservative interval from one observed side reading.

    In known_normal mode the supplied t is exact. Otherwise both entries
    have the same absolute allowance. None requests a finer measurement.
    Requires an admissible true state and valid calibration.
    """
    z, t, error = rational(z, t, error)
    if error < 0:
        raise ValueError("Negative allowance")
    et = 0 if known_normal else error
    if t+et <= 0:
        raise ValueError("No positive variance in this interval")
    if t-et <= 0:
        return None
    return (energy(max(0, abs(z)-error), t+et),
            energy(abs(z)+error, t-et))


def classify(bounds, limit=4):
    """True for a certified pass, False for a certified fail, else None."""
    limit, = rational(limit)
    if bounds is not None:
        low, high = bounds
        if high <= limit:
            return True
        if low > limit:
            return False
    return None


def promised_cut(z):
    """Requires s=1, |error|<=.03, and true energy <=3 or >=5. Limit 4."""
    z, = rational(z)
    return abs(z) <= Q(39, 100)


if __name__ == "__main__":
    views = [(0, 0, -1), (1, 0, 1), (-1, 0, -1), (0, 1, 0)]
    print("Exact menu indices (from 0)", choose_views((0, 0, 1), views))
    print("Known s=1, measured cross term, certified interval, verdict")
    for z in (Q(3, 10), Q(39, 100), Q(1, 2)):
        band = interval(z, 1, Q(3, 100), known_normal=True)
        print(z, band, classify(band))
