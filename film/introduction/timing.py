"""The mould rotates to face the viewer, then stretches at a fixed angle."""
from math import pi, cos

FPS=30
TURN=54
PULL=90
BOUNCE=22
LAST=TURN+PULL+BOUNCE

def ease(u):
    return .5-.5*cos(pi*max(0.,min(1.,u)))

def key(index):
    if index<=TURN:
        return 0., -31.+36.*ease(index/TURN)
    if index<=TURN+PULL:
        return ease((index-TURN)/PULL), 5.
    # A small compressive overshoot on release. Every pose remains regular.
    return -.073*ease((index-TURN-PULL)/BOUNCE), 5.

def pull_index(t):
    return min(TURN+PULL,max(TURN,TURN+int(round(t*FPS))))

def recoil_index(t):
    if t<=0: return TURN+PULL
    if t<=1.38:
        return TURN+PULL-int(round(t*PULL/1.38))
    if t<=1.80:
        return TURN+PULL+int(round((t-1.38)*BOUNCE/.42))
    if t<=2.27:
        return LAST-int(round((t-1.8)*BOUNCE/.47))
    return TURN
