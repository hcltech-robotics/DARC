"""Build an original, one-piece moulded sweet. Run with the system Python."""
from pathlib import Path
import numpy as np
import argparse

OUT=Path(__file__).resolve().parent / '.build'

def smooth_min(a,b,k):
    h=np.maximum(k-np.abs(a-b),0.)
    return np.minimum(a,b)-h*h/(4*k)

def mould(x,y,z):
    def ell(cx,cy,cz,rx,ry,rz,angle=0,tilt=0):
        xx,yy,zz=x-cx,y-cy,z-cz
        if angle:
            c,s=np.cos(angle),np.sin(angle)
            xx,zz=c*xx+s*zz,-s*xx+c*zz
        if tilt:
            c,s=np.cos(tilt),np.sin(tilt)
            yy,zz=c*yy+s*zz,-s*yy+c*zz
        return min(rx,ry,rz)*(np.sqrt((xx/rx)**2+(yy/ry)**2+(zz/rz)**2)-1)
    solid=ell(0,.01,1.29,.817,.664,1.01)
    def add(e,k):
        nonlocal solid
        solid=smooth_min(solid,e,k)
    def carve(e,k):
        nonlocal solid
        solid=-smooth_min(-solid,e,k)
    # A softly convex belly and a gentle neck transition.
    add(ell(0,-.36,1.235,.685,.475,.716),.123)
    add(ell(0,.015,2.631,.964,.682,.829),.144)
    add(ell(0,-.54,2.417,.563,.349,.351),.100)
    for sign in (-1,1):
        x0=sign
        add(ell(x0*.663,.017,3.206,.344,.28,.37),.103)
        carve(ell(x0*.696,-.260,3.24,.202,.077,.197),.042)
        add(ell(x0*.898,-.071,1.613,.367,.404,.531,-x0*.50),.102)
        add(ell(x0*1.065,-.251,1.43,.335,.393,.362),.126)
        add(ell(x0*.563,-.189,.521,.488,.646,.517,.11*x0,.032),.124)
        add(ell(x0*.582,-.622,.446,.451,.35,.423,.09*x0),.116)
        # A very subtle pad and toes moulded in the same material.
        add(ell(x0*.59,-.937,.38,.226,.067,.171),.034)
        for dx in (-.166,0,.166):
            zz=.622 if dx else .667
            add(ell(x0*.59+dx,-.906+(abs(dx)*.185),zz,.064,.053,.078),.025)
        # Recessed eye surrounds, with glossy, raised centres.
        carve(ell(x0*.347,-.646,2.861,.143,.092,.153),.029)
        add(ell(x0*.347,-.612,2.862,.092,.091,.105),.021)
    # A moulded nose and an incised smile following the curvature of the muzzle.
    add(ell(0,-.877,2.55,.193,.109,.115),.027)
    t=np.clip(x,-.269,.269)
    zz=2.316+1.34*t*t
    yy=-.54-.349*np.sqrt(np.maximum(.001,1.-(t/.563)**2-((zz-2.417)/.351)**2))
    carve(np.sqrt((x-t)**2+(z-zz)**2+(y-(yy-.002))**2)-.029,.013)
    # Slightly flattened bottoms.
    carve(z-.050,.03)
    return solid

def deform(v,pull):
    # The centre of the belly doubles in width at full pull. Horizontal
    # slices thin by the reciprocal amount. The three-dimensional Jacobian
    # is triangular up to the two shears in z, and has determinant one.
    x,y,z=v.T
    profile=np.exp(-((z-1.34)/.82)**2)
    b=np.tanh(.88*x)
    scale=1.+pull*(.05+.95*profile*(1.-b*b))
    wide=x+pull*(.05*x+.95*profile*b/.88)
    return np.c_[wide,y/scale,z]

def mesh(step):
    from skimage.measure import marching_cubes
    from scipy import sparse
    lo=np.array([-1.52,-1.15,-.09])
    hi=np.array([1.52,.82,3.70])
    axes=[np.arange(a,b,h,dtype='float32') for a,b,h in zip(lo,hi,[step]*3)]
    f=np.empty(tuple(map(len,axes)),dtype='float32')
    x,y,z=[a.reshape(tuple(-1 if i==j else 1 for j in range(3))) for i,a in enumerate(axes)]
    for k in range(0,len(axes[2]),12):
        f[:,:,k:k+12]=mould(x,y,z[:,:,k:k+12])
    v,tri,_,_=marching_cubes(f,0,spacing=(step,)*3,allow_degenerate=False,gradient_direction='descent')
    v=np.array(v,dtype='float64')+lo
    i,j,k=v[tri].transpose(1,0,2)
    if np.einsum('ij,ij->',i,np.cross(j,k))<0:
        tri=tri[:,::-1]
    # Taubin smoothing reduces sampling artefacts without inflating the features.
    edges=np.concatenate([tri[:,[0,1]],tri[:,[1,2]],tri[:,[2,0]]])
    adj=sparse.csr_matrix((np.ones(len(edges)),(edges[:,0],edges[:,1])),shape=(len(v),len(v)))
    avg=sparse.diags(1./np.maximum(1,adj.sum(axis=1).A1))@adj
    for _ in range(4):
        for alpha in (.48,-.485):
            v+=alpha*(avg@v-v)
    return v,tri.copy().astype('int32')

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--step',type=float,default=.015)
    opt=ap.parse_args()
    OUT.mkdir(exist_ok=True)
    v,t=mesh(opt.step)
    print(len(v),'vertices,',len(t),'triangles',v.min(0),v.max(0))
    np.savez(OUT/'sweet.npz',v=v,tri=t)
