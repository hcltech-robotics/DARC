"""Exact rational examples for the simultaneous congruence action in DARC I."""
from fractions import Fraction as Q
from itertools import product
from transport import det, transpose, times

if not __debug__:
    raise RuntimeError("Use plain python3 so all assertions run")


def mm(a, b):
    return [[sum(x*y for x,y in zip(row,col,strict=True)) for col in transpose(b)] for row in a]


def plus(a, b):
    return [[x+y for x,y in zip(row,col,strict=True)] for row,col in zip(a,b,strict=True)]


def inv(a):
    (x,y),(z,w) = a
    return times([[w,-y],[-z,x]], Q(1)/det(a))


def push(m, c):
    return mm(mm(m,c),transpose(m))


def act(g, pair):
    assert det(g) > 0
    return tuple(push(g,c) for c in pair)


def metric(g):
    return mm(transpose(g),g)


def signature(x):
    c,k = x
    return det(k)/det(c), det(plus(c,k))/det(c)


def checks(x, y, area):
    c,k = x
    d,l = y
    return area > 0 and all(det(t) == area**2*det(s) for s,t in
                            ((c,d),(k,l),(plus(c,k),plus(d,l))))


def calibrate(state):
    c,p,z = state
    return c,times(inv(p),z*z)


def step(g, h, state):
    c,p,z = state
    return push(g,c),push(times(transpose(inv(g)),h),p),h*z


def main():
    eye = [[Q(1),Q(0)],[Q(0),Q(1)]]
    a = [[Q(2),Q(0)],[Q(1,3),Q(3,4)]]
    c = push(a,eye)
    p = [[Q(1,16),Q(1,128)],[Q(1,128),Q(1,4)]]
    state = c,p,Q(7,5)
    x = calibrate(state)
    g = [[Q(1),Q(-2,3)],[Q(1,5),Q(3,2)]]
    h = Q(5,8)
    b = [[Q(2),Q(3,8)],[Q(-1,2),Q(4,3)]]
    assert mm(g,b) != mm(b,g)
    assert calibrate(step(g,h,state)) == act(g,x)
    assert step(b,Q(1,3),step(g,h,state)) == step(mm(b,g),h/3,state)
    assert act(b,act(g,x)) == act(mm(b,g),x)
    assert act(eye,x) == x and act(inv(g),act(g,x)) == x
    assert act(times(g,-1),x) == act(g,x)
    assert signature(act(g,x)) == signature(x)
    assert checks(x,act(g,x),det(g))
    assert not checks(x,act(g,x),-det(g))
    assert not checks(x,act(g,x),2*det(g))
    print("Exact action, physical calibration, composition, sign and area checks passed.")

    proportional = c,times(c,16)
    circular_map = times(inv(a),3)
    assert act(circular_map,proportional)[0] == times(eye,9)
    round_metrics, elongated_metrics = set(),set()
    for j in range(-16,17):
        t = Q(j,16)
        u,v = (1-t*t)/(1+t*t),2*t/(1+t*t)
        turn = [[u,-v],[v,u]]
        q = mm(mm(a,turn),inv(a))
        assert det(q) == 1 and act(q,proportional) == proportional
        for m,bucket in ((circular_map,round_metrics),(g,elongated_metrics)):
            n = mm(m,q)
            assert act(n,proportional) == act(m,proportional)
            bucket.add(tuple(z for row in metric(n) for z in row))
            if m is circular_map:
                assert metric(n) == times(inv(c),9)
        if j == 16:
            assert act(mm(q,g),proportional) != act(g,proportional)
            assert act(q,x) != x
    assert len(round_metrics)==1 and len(elongated_metrics)>1
    print("33 conjugated rotations. Distinct metrics for circular and elongated targets:",
          len(round_metrics),len(elongated_metrics))

    # A bounded regression for non-proportional data, separate from the Lean proof.
    count = 0
    for i,j,k,l in product(range(-2,3),repeat=4):
        n = [[Q(i),Q(j)],[Q(k),Q(l)]]
        if det(n) <= 0:
            continue
        count += 1
        y = act(n,x)
        assert checks(x,y,det(n)) and signature(x)==signature(y)
        for t in (Q(-1),Q(0),Q(1,3),Q(1),Q(3)):
            assert det(plus(y[0],times(y[1],t))) == det(n)**2*det(plus(x[0],times(x[1],t)))
    print(count,"positive-determinant integer maps. Five pencil evaluations per map.")


if __name__ == "__main__":
    main()
