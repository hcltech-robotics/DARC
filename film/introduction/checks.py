"""Numerical and continuity checks for the DARC I introduction."""
from math import pi
from pathlib import Path
import numpy as np
from PIL import Image
import pictures as art
import mechanics as m
from timing import TURN, PULL, LAST, key, recoil_index, pull_index
from mould import deform
from explainer import SECTIONS

def validate():
    if not __debug__:raise RuntimeError('Run with assertions enabled.')
    m.self_test()
    assert sum(s[2] for s in SECTIONS)==78
    assert pull_index(0)==TURN and pull_index(3)==TURN+PULL
    assert recoil_index(0)==TURN+PULL and recoil_index(1.8)==LAST and recoil_index(3)==TURN
    for index in range(LAST+1):
        with Image.open(art.DIR/f'{index:03d}.png') as im:
            assert im.size==(1088,832) and im.mode=='RGB'
            im.verify()
    # The continuous spatial warp preserves volume. Check its numerical
    # Jacobian on the belly centre and a reproducible set of other points.
    pts=np.random.default_rng(51).uniform([-1.26,-.8,.05],[1.26,.68,3.55],size=(95,3))
    pts=np.vstack(([0.,-.823,1.34],pts))
    for i in range(LAST+1):
        a,yaw=key(i)
        assert -.0731<=a<=1.
        if i>=TURN:assert np.isclose(yaw,5.)
        steps=np.eye(3)*1.e-5
        j=np.stack([(deform(pts+d,a)-deform(pts-d,a))/(2.e-5) for d in steps],axis=-1)
        np.testing.assert_allclose(np.linalg.det(j),1.,atol=3.e-9,rtol=0)
        np.testing.assert_allclose(j[0],np.diag([1+a,1/(1+a),1]),atol=3.e-9,rtol=0)
    for s in np.linspace(1.,2.,31):
        x=np.linspace(-.52,.52,81)
        y=np.linspace(.35,-.13,81)
        ans=m.brdf(s,np.arctan(x))/m.brdf(s,0.)
        np.testing.assert_allclose(art.relative_light(s,x,0.),ans,rtol=1.e-12)
        np.testing.assert_allclose(art.relative_light(s,x,y,pi),art.relative_light(s,x,y),atol=1.e-14)
        np.testing.assert_allclose(art.relative_light(s,x,y,-pi/2),art.relative_light(s,y,x),atol=1.e-14)
        for u in (-.255,.255):
            a,b=art.wave(s,u)
            np.testing.assert_allclose((art.wave(s,u+1.e-5)[0]-art.wave(s,u-1.e-5)[0])/(2.e-5*art.UNIT*s),b,rtol=1.e-8)
            norm=np.array([b,-1.])/np.hypot(1.,b)
            incoming=np.array([0.,1.])
            np.testing.assert_allclose(incoming-2*norm.dot(incoming)*norm,[2*b/(1+b*b),(b*b-1)/(1+b*b)])
    assert np.isclose(m.brdf(2,0)/m.brdf(1,0),8)
    ratio=m.brdf(2,m.TILT)/m.brdf(1,m.TILT)
    assert np.isclose(ratio,.00442468,rtol=2.e-5) and ratio<.01
    # Two separate determinant tests still pass after the erroneous quarter-turn.
    det=np.linalg.det
    wrong=m.turned(-pi/2)
    assert np.isclose(det(m.D),4*det(m.C)) and np.isclose(det(wrong),4*det(m.K))
    assert np.isclose(det(m.D+wrong),1285) and np.isclose(4*det(m.C+m.K),1105)
    M=np.diag([2.,1.])
    for sign in (-1,1):
        np.testing.assert_allclose(m.move(sign*M,(m.C,m.K)),(m.D,m.L))
    np.testing.assert_array_equal(art.dots(2.,-pi,True),art.dots(2.,0.,True))
    print(f'Passed {LAST+1} Blender poses, 96 Jacobians per pose, 31 angular sweeps and both optical examples.')
    print(f'Head-on ratio 8. At {np.degrees(m.TILT):.7f} degrees the ratio is {ratio:.9f}. Joint test 1285 versus 1105.')

if __name__=='__main__':validate()
