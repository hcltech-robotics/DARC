"""Exact rational cross-checks, independent of the Lean build."""
from itertools import product
from select_views import Q, choose_views, cross, line, energy, interval, classify, promised_cut


def plane(n):
    axis = (1, 0, 0) if n[1] or n[2] else (0, 1, 0)
    a = cross(n, axis)
    return a, cross(n, a)


def restricted(n):
    # On the residual S-T = f z^T + z f^T, f=(0,0,1), each independent
    # detector entry is a linear functional of the three coordinates of z.
    a, b = plane(n)
    return [tuple(u[2]*v[i]+v[2]*u[i] for i in range(3))
            for u, v in [(a, a), (a, b), (b, b)]]


def rank(rows):
    rows = [row for row in rows if any(row)]
    if not rows:
        return 0
    a = rows[0]
    b = next((b for b in rows if any(cross(a, b))), None)
    if b is None:
        return 1
    c = cross(a, b)
    return 3 if any(sum(x*y for x, y in zip(c, row)) for row in rows) else 2


def directions():
    front = (0, 0, 1)
    cases = [(0, 0, 1), (0, 0, -2), (1, 0, 0), (-2, 0, 0),
             (1, -1, 2), (2, -2, 4), (0, 1, -2), (1, 0, 10**20)]
    count = 0
    for size in range(5):
        for ds in product(cases, repeat=size):
            indices = choose_views(front, ds)
            all_rows = [row for d in ds for row in restricted(d)]
            selected = [row for j in indices for row in restricted(ds[j])]
            assert len(set(indices)) == len(indices) <= 2
            assert rank(selected) == rank(all_rows) == (0, 2, 3)[len(indices)]
            count += 1
    assert choose_views((1, 1, 1), [(-1, -1, -1), (1, 0, 0), (0, 1, 1)]) == (1, 2)
    assert choose_views(front, [(Q(1, 10**30), 0, 1), (0, 0, 1)]) == (0,)
    for invalid in [(0, 0, 0), (2, 1), (1.1, 0, 0)]:
        try:
            line(invalid)
        except ValueError:
            continue
        raise AssertionError("Invalid line accepted")
    print(f"Exact projection rank matched on {count} menus, plus orientation checks")


def bands():
    counts = {True: 0, False: 0, None: 0}
    promised = 0
    e = Q(3, 100)
    # The exact side family has (z,t)=(s*u,s^2), u^2 <= 9/32.
    for i in range(-53, 54):
        u = Q(i, 100)
        assert u*u <= Q(9, 32)
        w = energy(u)
        for s in (Q(1, 10000), Q(1, 4), Q(1), Q(20)):
            z, t = s*u, s*s
            assert energy(z, t) == w
            assert classify(interval(z, t, 0)) == (w <= 4)
            for a, b in product((-e, 0, e), repeat=2):
                band = interval(z+a, t+b, e)
                if band is not None:
                    assert band[0] <= w <= band[1]
                result = classify(band)
                assert result is None or result == (w <= 4)
                counts[result] += 1
        for a in (-e, 0, e):
            low, high = interval(u+a, 1, e, known_normal=True)
            assert low <= w <= high
            if w <= 3 or w >= 5:
                assert promised_cut(u+a) == (w <= 4)
                promised += 1
    assert all(counts.values())
    assert classify(interval(Q(39, 100), 1, e, known_normal=True)) is None
    assert promised_cut(Q(39, 100))
    assert not promised_cut(Q(39, 100) + Q(1, 10**20))
    print(f"Variable stretch: {counts[True]} pass, {counts[False]} fail, {counts[None]} abstain")
    print(f"Fixed stretch: {promised} promised decisions correct, including error endpoints")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without Python optimisation")
    directions()
    bands()
