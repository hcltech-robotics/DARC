"""The two-map result, the proportional exception and the inference boundary."""
import math as ma
import numpy as np
from darc import (C, D, PI, family, cross, ellipse, step, window, mix, PAPER, FAINT, MUTED, REFERENCE,
                  ACCENT, RULE, INK, BOLD, MEDIUM, SEMIBOLD, G)

def sign(b,t):
    b.title('The stabiliser of the reference pair',sz=47,maxw=1310)
    b.math(r'X=(C,K)',1819,194,34,MUTED,align='r')
    b.math(r'H_X=\{Q:Q\cdot X=X\}=\{I,-I\}',99,293,35,REFERENCE,align='l',maxw=1010)
    b.math(r'K\notin\{bC:b>0\}',1819,289,33,MUTED,align='r')
    # A signed vector is a hypothetical tracer, not one of the input data.
    # Both ellipses are static as the same test direction ranges over the
    # initial unit contour. Each prediction uses its own fixed fitting map.
    phase=(28.-88*step(t,5.4,11.8))*PI/180.
    r=np.array([ma.cos(phase),.5*ma.sin(phase)])
    b.line([(960,358),(960,655)],RULE,2)
    for i,(x,y,sign,eq) in enumerate(((509,534,1,r'M=\diag(2,1)'),(1411,534,-1,r'-M=\diag(-2,-1)'))):
        b.math(eq,x,381,37,INK)
        k=155.
        o=np.array([x,y])
        ref=o+k*r*[1,-1]
        tip=o+k*(sign*np.diag([2.,1.])@r)*[1,-1]
        cross(b,x,y,353,113)
        ellipse(b,x,y,D,k,False,ACCENT)
        ellipse(b,x,y,C,k,False,REFERENCE,ref=True,shade=False)
        when=step(t,2.4+i*.64,3.6+i*.64)
        b.arrow(o,tip,PAPER,11,when,head=27,portion=when)
        b.arrow(o,tip,ACCENT,5.,when,head=21,portion=when)
        b.dot(*ref,8.3,REFERENCE,step(t,.62,1.47),PAPER,square=True)
        b.dot(*o,6.,INK,1.,PAPER)
    a=step(t,.30,1.4)
    b.dot(509,699,8.,REFERENCE,a,PAPER,square=True)
    b.label('Reference point',543,699,24,REFERENCE,align='l',op=a)
    b.arrow((1024,699),(1090,699),ACCENT,4.8,step(t,2.2,3.1),head=18)
    b.label('Predicted direction',1112,699,24,ACCENT,align='l',op=step(t,2.2,3.1))
    b.math(r'\{N:N\cdot X=Y\}=MH_X=\{M,-M\}',960,822,39,INK,op=window(t,1.00,9.35,.53))
    e=step(t,9.35,9.98)
    b.math(r'G=M^{\top}M=(-M)^{\top}(-M)=\diag(4,1)',960,820,40,INK,op=e)
    b.caption('Return to the compatible stretch. The reference forms are independent.',window(t,0.,4.83,.46))
    b.caption('Apply a symmetry of X first, then M. This gives every solution.',window(t,4.83,8.99,.42))
    b.caption('Opposite directions give the same observations and the same metric.',window(t,8.99,13.1,.48))
    c=step(t,13.10,13.66)
    b.label('Relative strain',795,954,31,INK,align='r',op=c)
    b.math(r'E=\tfrac12(G-I)=\diag(\tfrac32,0)',840,952,36,REFERENCE,align='l',op=c)

def continuum(b,t):
    # K=16C and L=16D. A fixed X and two targets with the same determinant.
    # In either panel M_phi = M_0 (A R_phi A^-1), where C = A A^T.
    a=step(t,14.35,13.77)
    b.title('Proportional reference forms',op=a,sz=48,maxw=1040)
    b.math(r'K=16C,\qquad L=16D',1820,195,34,MUTED,op=a,align='r')
    b.math(r'H_X=A\,\mathrm{SO}(2)\,A^{-1},\quad C=AA^{\top}',100,302,33,INK,op=a,
           maxw=866,align='l')
    b.math(r'M_\varphi=D^{1/2}R_\varphi C^{-1/2}',1810,302,35,INK,op=a,align='r')
    b.line([(94,371),(1826,371)],RULE,1.8,a)
    b.line([(960,409),(960,861)],RULE,1.8,a)
    q=.5*PI*step(t,3.1,10.05)
    y,k=629.,145.
    for j,(x,target,col,eq) in enumerate((
            (508.,D,ACCENT,r'D=\diag(4,\tfrac14)'),
            (1412.,np.eye(2),REFERENCE,r'D=I'))):
        b.math(eq,x,433,33,col,op=a)
        m=family(q,target)
        o=np.array([x,y])
        cross(b,x,y,345,163,a)
        ellipse(b,x,y,target,k,False,col,a)
        for d in (-1,1):
            b.line([(x+d*k,y-7),(x+d*k,y+7)],MUTED,2.,a)
            b.line([(x-7,y+d*k),(x+7,y+d*k)],MUTED,2.,a)
        # Draw the image of the same unit input vector. Values below are
        # squared lengths measured in coordinate units, never in pixels.
        v=m[:,0]
        z=o+k*v*[1,-1]
        b.arrow(o,z,PAPER,11.,a,head=26)
        b.arrow(o,z,col,5.5,a,head=21)
        b.dot(*o,6.,INK,a,PAPER)
        measure=a*(step(t,10.56,10.13) if j else 1.)
        b.math(r'\|M_\varphi\mathbf e_1\|^2',x+47,843,37,INK,op=measure,align='r')
        mid=0. if j else window(t,2.82,10.35,.23)
        b.math(r'\approx',x+101,843,33,INK,op=measure*mid)
        b.math(r'=',x+101,843,33,INK,op=measure*(1.-mid))
        b.number(f'{v@v:.2f}',x+214,843,34,col,op=measure)
    b.math(r'G=C^{-1}=\diag(1,4)',1412,843,36,REFERENCE,op=a*step(t,10.56,11.04))
    b.caption('Each pair admits a continuous family. The arrows track the same unit vector.',window(t,0.,4.84,.50),sz=30)
    b.caption('On the left, squared stretch changes while both forms stay fixed.',window(t,4.84,9.50,.48),sz=30)
    b.caption('On the right, the circular footprint fixes the entire relative strain.',window(t,9.50,14.25,.5),sz=30)
    closing=step(t,14.35,15.03)
    b.title('The limit of the inference',x=960,y=287,align='c',op=closing,sz=56)
    b.math(r'Y=M\cdot X',551,462,46,REFERENCE,op=closing)
    b.line([(960,400),(960,522)],RULE,2.,closing)
    b.math(r'\{N:N\cdot X=Y\}=MH_X',1394,462,39,ACCENT,op=closing,maxw=770)
    b.caption('The orbit tests consistency.',closing,y=629,sz=31)
    b.caption('The stabiliser gives every alternative to M.',step(t,14.92,15.62),y=718,sz=31)
    b.caption('Consistency alone cannot tell us which motion occurred.',step(t,15.75,16.39),y=824,sz=32,weight=MEDIUM)
    b.label('Chris von Csefalvay     ·     DARC I     ·     MIT licence     ·     Synthetic observations',960,964,23,MUTED,op=step(t,16.18,16.85))
