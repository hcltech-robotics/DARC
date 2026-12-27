"""DARC I · On the correspondence between mechanical deformation and specular light transport.

Render with python render.py. Every shot is a Manim CE Scene. The same functions
drive preview frames and the final camera. All time arguments are seconds.
"""
import math as ma
import numpy as np
from ink import (Plate, PAPER, INK, MUTED, FAINT, RULE, REFERENCE, ACCENT, PALE,
                 G, NORMAL, MEDIUM, SEMIBOLD, BOLD, U, step, window, mix, tone)
from mechanics import C,K,D,L,PHI,CIRCLE,THETA,TILT,opacity,brdf,stretch,contour,rot,turned,family

PI=ma.pi
RAD=PI/180
TILT_DEG=ma.degrees(TILT)
ANG=THETA*RAD
R0=brdf(1.,ANG)
R1=brdf(2.,ANG)

def cross(b,x,y,rx,ry,op=1.,col=FAINT):
    b.line([(x-rx,y),(x+rx,y)],col,1.65,op)
    b.line([(x,y-ry),(x,y+ry)],col,1.65,op)

def ellipse(b,x,y,form,scale,prec=False,col=REFERENCE,op=1.,ref=False,shade=True):
    curve=contour(form,prec)*[scale,-scale]+[x,y]
    if ref: b.dashed(curve,col,3.9,op,15,10)
    else:
        b.line(curve,col,4.5,op,fill=col if shade else None,fo=.085)
    return curve

def patch(b,t):
    """Orthographic view of a parametric saddle. Its shading follows a directional
    source. This schematic is distinct from the calibrated measurements below."""
    zoom=step(t,13.25,17.6)
    bend=step(t,.1,6.8)-.4*step(t,8.5,13)
    span=1.-.77*zoom
    size=mix(340.,274.,zoom)/span
    az=(32.-6.*step(t,0,12))*(1.-zoom)*RAD
    el=mix((29.+6*step(t,1,13))*RAD,PI*.5,zoom)
    co,si,ce,se=ma.cos(az),ma.sin(az),ma.cos(el),ma.sin(el)
    cx=mix(960.,489.,zoom)
    cy=686.-110*step(t,4.5,5.75)+20*zoom
    sx=.90+.19*bend
    sy=.76
    shear=.14*bend*(1.-zoom)
    height=.23*bend
    def project(x,y,z):
        return np.stack([cx+size*(co*x+si*y),cy+size*(se*(si*x-co*y)-ce*z)],axis=-1)
    def grid(u,v):
        return project(sx*u+shear*v,sy*v,height*(u*u-1.14*v*v+.95*u*v))
    # A true surface in 3-space, with a continuously shrinking material domain.
    def boundary(u0,u1,v0,v1,n=7):
        f=np.linspace(0.,1.,n)
        a=mix(u0,u1,f); d=mix(v0,v1,f)
        return grid(np.r_[a,np.full(n,u1),a[::-1],np.full(n,u0)],
                    np.r_[np.full(n,v0),d,np.full(n,v1),d[::-1]])
    n,m=10,8
    us=np.linspace(-span,span,n+1); vs=np.linspace(-span,span,m+1)
    b.line(boundary(-span,span,-span,span,33),REFERENCE,1,fill=PALE,closed=True)
    for u0,u1 in zip(us,us[1:]):
        for v0,v1 in zip(vs,vs[1:]):
            u=(u0+u1)/2; v=(v0+v1)/2
            nx=-height*(2*u+.95*v)/sx
            ny=-(height*(-2.28*v+.95*u)+shear*nx)/sy
            dot=(.80-.60*(co*nx+si*ny))/ma.sqrt(1+nx*nx+ny*ny)
            paint=tone('#BEBEBE','#F8F8F8',.04+1.42*(dot-.35))
            b.line(boundary(u0,u1,v0,v1,4),paint,.6,fill=paint,closed=True)
    sample=np.linspace(-span,span,65)
    for u in us:b.line(grid(np.full(65,u),sample),'#737373',1.74)
    for v in vs:b.line(grid(sample,np.full(65,v)),'#737373',1.74)
    b.line(boundary(-span,span,-span,span,33),REFERENCE,3.5,closed=True)
    # Equal-angle illumination at the central tangent. Arrowheads follow light.
    rays=window(t,4.6,14.55,1.)
    if rays:
        q=np.array([cx,cy])
        src=project(-.585*co,-.585*si,.78)
        eye=project(.585*co,.585*si,.78)
        norm=project(0,0,.98)
        for start,end,col,a in ((q,norm,INK,rays),(src,q,ACCENT,step(t,4.95,5.95)*rays),
                (q,eye,ACCENT,step(t,5.5,6.55)*rays)):
            b.arrow(start,end,PAPER,9,rays,head=25,portion=a/rays)
            b.arrow(start,end,col,4.6,rays,head=19,portion=a/rays)
        b.math(r'\mathbf n',norm[0]+31,norm[1],29,INK,op=rays,moving=True)
        b.label('Incident light',src[0]-30,src[1]-17,26,ACCENT,align='r',op=rays,moving=True)
        b.label('View',eye[0]+29,eye[1]-14,26,ACCENT,align='l',op=rays,moving=True)
        b.dot(cx,cy,8,INK,rays,PAPER)
    ring=window(t,12,19,.85)
    if ring:
        b.line(boundary(-.222,.222,-.222,.222),ACCENT,4,ring,fill=ACCENT,fo=.09,closed=True)
    q=step(t,16.,17.6)
    if q:
        # Local tangent basis projected to the current view.
        o=project(0,0,0)
        for i,to in enumerate((project(.164,0,0),project(0,.108,0))):
            b.arrow(o,to,PAPER,10,q,head=27)
            b.arrow(o,to,INK,4.3,q,head=21)
            b.math((r'\mathbf t_1',r'\mathbf t_2')[i],to[0]+26,to[1]-22,28,INK,op=q,moving=True)
        b.dot(*o,7,INK,q,PAPER)

def opening(b,t):
    mark=window(t,0.,5.1,.68)
    b.title('On the correspondence between mechanical',y=191,x=960,align='c',sz=44,op=mark)
    b.title('deformation and specular light transport',y=269,x=960,align='c',sz=44,op=window(t,.25,5.1,.67))
    b.label('Chris von Csefalvay',960,361,28,ACCENT,weight=MEDIUM,op=window(t,.57,4.55,.56))
    mid=window(t,4.92,13.37,.64)
    b.label('Physical state',525,210,42,INK,font=G,weight=SEMIBOLD,op=mid)
    b.label('Optical evidence',1395,210,42,INK,font=G,weight=SEMIBOLD,op=mid)
    b.arrow((795,208),(1090,208),REFERENCE,4,window(t,5.25,9.12,.42),head=23,portion=step(t,5.28,6.13))
    b.arrow((1090,208),(795,208),ACCENT,4,window(t,9.0,13.30,.39),head=23,portion=step(t,9.05,9.9))
    patch(b,t)
    b.caption('Given a motion and a material law, predict the change in appearance.',window(t,5.3,9.25,.45))
    b.caption('Several motions can explain the same optical evidence.',window(t,9.30,13.7,.48))
    b.title('One material neighbourhood',op=step(t,13.35,14.42))
    a=step(t,16.05,17.18)
    cross(b,1052,435,158,96,a)
    ellipse(b,1052,435,C,130,op=a)
    b.dot(1052,435,5,REFERENCE,a)
    b.label('Projected footprint',1270,397,31,INK,align='l',op=a,weight=SEMIBOLD,maxw=550)
    b.label('Where light is attenuated',1270,458,26,MUTED,align='l',op=a,maxw=548)
    a=step(t,17.6,18.7)
    # Match the reference footprint above. Show a wider, normalised angular
    # interval here so both tails are visible before the quantitative plot.
    preview=np.linspace(-57.,57.,457)
    plot=np.column_stack([1052+2.65*preview,772-155*brdf(1.,preview*RAD)/brdf(1.,0.)])
    b.line([(894,772),(1210,772)],FAINT,2.,a)
    b.line([(1052,590),(1052,788)],FAINT,2.,a)
    b.line(plot,ACCENT,4.3,a,fill=ACCENT,fo=.08)
    b.label('Specular lobe',1270,660,31,INK,align='l',op=a,weight=SEMIBOLD)
    b.label('How reflection varies with angle',1270,720,26,MUTED,align='l',op=a,maxw=545)
    b.caption('Track the same isolated patch in two calibrated scans.',step(t,15.,16.3))

def graph_base(b):
    # Spatial axes use the SAME magnification in x and y.
    x,y,k=494,558,162
    left,right=x-2.24*k,x+2.24*k
    ylo,yhi=y+1.27*k,y-1.27*k
    b.line([(left,yhi),(left,ylo),(right,ylo)],MUTED,2.45)
    b.dashed([(left,y),(right,y)],FAINT,1.7,on=5,off=7)
    b.dashed([(x,yhi),(x,ylo)],FAINT,1.7,on=5,off=7)
    for j in (-2,-1,0,1,2):
        u=x+j*k
        b.line([(u,ylo),(u,ylo+10)],MUTED,2.2)
        b.label(str(j).replace('-','−'),u,ylo+36,22,MUTED)
    for j in (-1,0,1):
        v=y-j*k
        b.line([(left-10,v),(left,v)],MUTED,2.2)
        b.label(str(j).replace('-','−'),left-23,v,22,MUTED,align='r')
    b.label('Local position',x,852,25,MUTED)
    b.label('Projected footprint',x,292,30,INK,weight=SEMIBOLD)
    b.label('Specular BRDF',1404,292,30,INK,weight=SEMIBOLD)
    b.math(r'(\mathrm{sr}^{-1})',1605,290,21,MUTED)
    x0,x1=1034,1794
    for v in (0,.05,.10,.15,.20):
        ly=ylo-1840*v
        if v>0:b.line([(x0,ly),(x1,ly)],RULE,1.25)
        b.line([(x0-10,ly),(x0,ly)],MUTED,2.1)
        b.label('0' if not v else f'{v:.2f}',x0-23,ly,22,MUTED,align='r')
    b.line([(x0,yhi),(x0,ylo),(x1,ylo)],MUTED,2.4)
    for j in (-20,-10,0,10,20):
        u=1414+15.2*j
        b.line([(u,ylo),(u,ylo+10)],MUTED,2.2)
        b.label((str(j)+'°').replace('-','−'),u,ylo+36,22,MUTED)
    b.label('Light and view angle from the normal',1414,852,25,MUTED)
    return x,y,k,ylo

def experiment(b,t):
    s=1+step(t,3.3,11.6)
    _,_,h,d,_,_=stretch(s)
    b.title('A stretch at constant volume',sz=47,maxw=1060)
    b.math(r'M=\diag(s,1)',1295,193,31)
    b.math(r's=',1606,193,32,ACCENT)
    b.number(f'{s:.2f}',1734,193,32,ACCENT)
    x,y,k,base=graph_base(b)
    vals=brdf(s,ANG)
    ellipse(b,x,y,d,k,col=ACCENT)
    ellipse(b,x,y,C,k,col=REFERENCE,ref=True)
    b.dot(x,y,5,INK)
    curve=np.column_stack([1414+15.2*THETA,base-1840*vals])
    b.line(curve,ACCENT,5.,fill=ACCENT,fo=.065)
    b.dashed(np.column_stack([1414+15.2*THETA,base-1840*R0]),REFERENCE,4.5,on=15,off=9)
    b.dashed([(194,365),(248,365)],REFERENCE,4.,on=14,off=7)
    b.label('Reference',266,365,23,REFERENCE,align='l')
    b.line([(510,365),(567,365)],ACCENT,4.)
    b.label('Current',585,365,23,ACCENT,align='l')
    # These values are evaluations at the exact probe directions, not samples
    # rounded to a graph pixel or to the displayed angle.
    n=step(t,7.3,8.5); ob=step(t,13.6,14.65)
    a=TILT_DEG*15.2+1414
    for x0,theta,z in ((1414.,0.,n),(a,TILT,ob)):
        b.dot(x0,base-1840*brdf(1,theta),7,PAPER,z,REFERENCE,True)
        b.dot(x0,base-1840*brdf(s,theta),8,ACCENT,z,PAPER)
    b.label('Centre opacity',x,696,24,MUTED,op=1.,align='r')
    b.number(f'{opacity(s)*100:4.1f}%',x+95,696,25,ACCENT)
    hi=step(t,11.35,12.30)
    b.line([(1306,465),(1324,465),(1398,base-1840*R1.max()+1)],MUTED,2.,hi)
    b.label('At the normal',1068,415,23,MUTED,align='l',op=hi)
    b.label('8× reference',1068,449,25,ACCENT,align='l',weight=SEMIBOLD,op=hi)
    b.dashed([(a,604),(a,base-51)],FAINT,2.1,ob,on=7,off=6)
    b.label('At 14.04°',a,526,24,MUTED,op=ob)
    b.label('0.4425% left',a,571,26,ACCENT,op=ob,weight=SEMIBOLD)
    b.caption('Hold the normal fixed. Let the microscopic relief follow the thickness.',window(t,0.,6.8,.55))
    b.caption('The footprint widens as the specular peak narrows.',window(t,6.8,12.45,.65))
    b.caption('The peak grows eightfold, yet the oblique response nearly disappears.',window(t,12.45,16.75,.48))
    b.caption('Calibrate the two measurements to compare them.',step(t,16.75,17.20))
