"""DARC I. The equations driving the film, in normalised tangent coordinates.

The reviewed example has fixed normal, unit volume ratio and relief attached to
bulk thickness. This module requires only NumPy and SciPy. Values are not read
from pre-rendered figures. All angular arguments are in radians unless marked.
"""
from math import atan, log, pi
import numpy as np
from scipy.special import erfc

C = np.diag([1., .25])                    # footprint covariance
K = np.diag([16., 16.])                   # slope precision
D = np.diag([4., .25])                    # final footprint covariance
L = np.diag([64., 16.])                   # final height-corrected precision
TILT = atan(.25)
THETA = np.unique(np.r_[np.linspace(-25.,25.,501), np.degrees(TILT)])
PHI = np.linspace(0.,2*pi,193)
CIRCLE = np.column_stack([np.cos(PHI),np.sin(PHI)])

def rot(angle):
    c,s=np.cos(angle),np.sin(angle)
    return np.array([[c,-s],[s,c]])

def stretch(s):
    """Deformation M, area a, height ratio h, footprint D and raw and corrected precisions."""
    m=np.diag([s,1.])
    a=float(s)
    h=1./a
    d=m@C@m.T
    l=m@K@m.T
    return m,a,h,d,l/(h*h),l

def opacity(s):
    return -np.expm1(-log(4.)/s)

def brdf(s, rad):
    """Coaxial single scattering BRDF (sr^-1), stretch axis, Schlick F0=0.04.

    At a coaxial setting both half-vector cosines are one, so Fresnel is F0.
    Slopes have std. devs. 1/(4s^2), 1/(4s). Each path has Smith masking G1.
    """
    u=np.asarray(rad,dtype=float)
    if np.any(np.abs(u)>=pi/2): raise ValueError('The illustration uses the upper hemisphere.')
    sx,sy=.25/(s*s),.25/s
    slopes=np.tan(u)
    co=np.cos(u)
    density=np.exp(-.5*(slopes/sx)**2)/(2*pi*sx*sy)
    z=1./np.maximum(1.e-15,np.abs(slopes)*sx)
    loss=np.exp(-.5*z*z)/(np.sqrt(2*pi)*z) - .5*erfc(z/np.sqrt(2.))
    g1=1./(1.+np.maximum(loss,0.))
    return .04*g1*g1*density/(4.*co**6)

def contour(form, precision=False, points=CIRCLE):
    """Column-vector square-root map for x^T S^-1 x=1 or p^T Q p=1."""
    eig,U=np.linalg.eigh(form)
    if not (eig>0).all(): raise ValueError('Expected a positive definite form')
    return points @ (U @ np.diag(eig**(-.5 if precision else .5)) @ U.T)

def turned(angle):
    q=rot(angle)
    return q@L@q.T

def family(angle, target=D):
    """Reference K=16C and current L=16*target. Return a full fitting map."""
    if target.shape != (2,2) or not np.allclose(target, target.T):
        raise ValueError('Expected a symmetric 2 by 2 target.')
    vals, basis=np.linalg.eigh(target)
    if not (vals>0).all(): raise ValueError('Expected a positive definite target.')
    root=(basis*np.sqrt(vals))@basis.T
    return root @ rot(angle) @ np.diag([1.,2.])

def calibrate(c,p,z):
    return c,z*z*np.linalg.inv(p)

def advance(m,h,surface):
    c,p,z=surface
    u=h*np.linalg.inv(m).T
    return m@c@m.T,u@p@u.T,h*z

def move(m,pair):
    return tuple(m@u@m.T for u in pair)

def self_test():
    assert np.allclose([opacity(1),opacity(2)],[.75,.5])
    assert np.allclose([brdf(1,0),brdf(2,0),brdf(1,TILT),brdf(2,TILT)],
        [.025464790894703257,.20371832715762606,.018525915955916208,.00008197115646311694],rtol=2e-13,atol=1e-15)
    for s in np.linspace(1.,2.,101):
        m,a,h,d,k1,l=stretch(s)
        assert np.isclose(a,np.linalg.det(m)) and np.isclose(a*h,1.)
        assert np.isclose(h*h,a*brdf(1,0)/brdf(s,0))
        assert np.isclose(log(.25)/np.log1p(-opacity(s)),a)
        assert np.isclose(np.linalg.det(d+l),a**2*np.linalg.det(C+K))
        assert np.allclose(h*h*k1,l)
        state=C,np.linalg.inv(K),1.
        assert np.allclose(calibrate(*advance(m,h,state)),(d,l))
        b=np.array([[1.,-.24],[.3,1.2]])
        u=advance(m,h,state)
        assert np.allclose(calibrate(*advance(b,.7,u)), move(b,calibrate(*u)))
        assert np.allclose(move(b,move(m,(C,K))), move(b@m,(C,K)))
        assert np.allclose(np.sum((contour(d) @ np.linalg.inv(d))*contour(d),axis=1),1.)
        assert np.allclose(np.sum((contour(l,True)@l)*contour(l,True),axis=1),1.)
    for angle in np.linspace(0.,pi,201):
        l=turned(angle)
        assert np.isclose(np.linalg.det(l),1024.)
        assert np.isclose(np.linalg.det(D+l),1105.+180.*np.sin(angle)**2)
        a=np.diag([1.,.5])
        q=a@rot(angle)@np.linalg.inv(a)
        assert np.allclose(move(q,(C,16*C)),(C,16*C))
        assert np.isclose(np.linalg.det(q),1.)
        for target in [D,np.eye(2)]:
            m=family(angle,target)
            assert np.isclose(np.linalg.det(m),2.)
            assert np.allclose(family(0,target)@q,m)
            assert np.allclose(move(m,(C,16*C)),(target,16*target))
            if np.array_equal(target,D):
                assert np.isclose(m[:,0]@m[:,0],.25+3.75*np.cos(angle)**2)
            else:
                assert np.allclose(m.T@m,np.linalg.inv(C))
        assert np.allclose(move(-np.diag([2.,1.]),(C,K)),(D,L))
    assert np.isclose(np.linalg.det(D+turned(pi/2)),1285.)
    assert not np.allclose(family(0).T@family(0),family(pi/2).T@family(pi/2))
    print('Passed 101 stretch states and 201 rotations, including equivariance, the coset, both target metrics and the BRDF and determinant checks.')

if __name__=='__main__':
    self_test()
