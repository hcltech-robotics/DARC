"""A gummy bear under tension. Manim artwork on a 1920 x 1080 drawing plane."""
from pathlib import Path
from functools import lru_cache
import sys
import math
import numpy as np
from scipy.special import erfc
from PIL import Image
from manim import ImageMobject, NORMAL, SEMIBOLD, BOLD, MEDIUM
from timing import TURN,FPS,key,pull_index,recoil_index

ROOT=Path(__file__).resolve().parent
SHARED=ROOT if (ROOT/'ink.py').is_file() else ROOT.parent/'source'
sys.path.insert(0,str(SHARED))
from ink import INK, PAPER, RULE, ACCENT, U, p, step, mix, window, brand_mark
from mechanics import brdf, TILT, rot, CIRCLE
from math import sin, cos, pi, sqrt

GRAY='#595959'
PALE='#F0EBFB'
EDGE='#A7A7A7'
DIR=ROOT/'.build'/'bear'
CY=533.
LX=480.
RX=1420.
UNIT=167.

def identity(b):
    b.label('DARC I',96,67,26,ACCENT,align='l',weight=BOLD)
    b.line([(240,48),(240,85)],'#BBBBBB',1.5)
    b.label('Chris von Csefalvay',267,67,22,INK,align='l',weight=MEDIUM)
    b.item(brand_mark())

def lines(b,copy,x,y,size,op=1.,col=INK,weight=NORMAL,align='l',maxw=730,spacing=1.67):
    if op*b.opacity<.001:return
    for j,line in enumerate(copy.split('|')):
        b.label(line,x,y+j*spacing*size,size,col,weight=weight,align=align,maxw=maxw,op=op)

def voice(b,copy,op=1.,size=35,y=931):
    lines(b,copy,960,y,size,op,INK,MEDIUM,'c',1720)

def oval(b,x,y,rx,ry,stroke=ACCENT,w=3.5,fill=None,op=1.,angle=0.,dashed=False):
    a=CIRCLE*[rx,ry]
    if angle:a=a@rot(-angle).T
    a+=[x,y]
    if dashed:b.dashed(a,stroke,w,op,12,10)
    else:b.line(a,stroke,w,op,fill=fill,closed=True)

def tag(b,txt,x,y,op=1.,sz=31,col=INK):
    b.label(txt,x,y,sz,col,weight=SEMIBOLD,op=op)

def material(b,x,y,s,unit=UNIT,op=1.,angle=0.,guide=False,cut=False):
    """The level set of a spatial Gaussian, not its specular observation."""
    if op*b.opacity<=.001:return
    if guide and s>1.01:
        oval(b,x,y,s*unit,unit*.5,stroke=PALE,w=.1,fill=PALE,op=op,angle=angle)
        oval(b,x,y,unit,unit*.5,stroke=GRAY,w=3.,op=op,angle=angle,dashed=True)
    else:
        oval(b,x,y,s*unit,unit*.5,stroke=PALE,w=.1,fill=PALE,op=op,angle=angle)
    transform=rot(-angle).T
    for u in np.arange(-.8,.81,.20):
        m=.5*sqrt(max(0.,1-u*u))
        end=(np.array([[u*s,-m],[u*s,m]])*unit)@transform+[x,y]
        b.line(end,'#C8B7E9',1.45,op)
    for v in [-.3,-.15,0.,.15,.3]:
        m=s*sqrt(1-4*v*v)
        end=(np.array([[-m,v],[m,v]])*unit)@transform+[x,y]
        b.line(end,'#C8B7E9',1.45,op)
    oval(b,x,y,unit*s,.5*unit,w=4.2,op=op,angle=angle)
    if cut:
        b.line([(x-s*unit,y),(x+s*unit,y)],ACCENT,2.8,op*cut)
        for end in (-1,1):b.dot(x+end*unit*s,y,6.,ACCENT,op*cut,PAPER)

@lru_cache(maxsize=5)
def sweet_pixels(idx):
    file=DIR/f'{idx:03d}.png'
    if not file.exists():raise FileNotFoundError(f'Bake the Blender sequence first. Missing {file}.')
    # The Cycles render has a white cyclorama. Add a soft contact shadow only
    # in the empty region below the feet; the projected body is never warped.
    rgb=np.asarray(Image.open(file).convert('RGB')).copy()
    a,yaw=key(idx)
    height,width=rgb.shape[:2]
    block=rgb[round(.81*height):]
    x=(np.arange(width)[None,:]-width*.5)/height
    y=np.arange(height-len(block),height)[:,None]/height
    sh=np.exp(-((y-.924)/.030)**2-(x/(.208+.041*a))**2)*.079
    for d in (-1,1):
        angle=math.radians(yaw)
        foot=(.57+.169*a)*d
        x0=(foot*cos(angle)+.48*sin(angle))/4.1
        y0=.917-.0362*(foot*sin(angle)-.48*cos(angle))
        sh+=.195*np.exp(-((x-x0)/.083)**2-((y-y0)/.012)**2)
    background=np.min(block,axis=2)>250
    block[background]=np.minimum(255.,255*(1.-sh[background,None]*np.array([.95,1,.80]))).astype(np.uint8)
    return rgb

def bear(b,idx,x=1336,y=559,h=805,op=1.):
    if op*b.opacity<.001:return
    m=ImageMobject(sweet_pixels(idx))
    m.height=h*U
    m.move_to(p(x,y))
    if op*b.opacity<.999:m.set_opacity(op*b.opacity)
    b.item(m)
    # Projection of the local patch at the centre of the moulded belly.
    a,yaw=key(idx)
    rad=math.radians(yaw)
    yy=-.823/(1+a)
    cc=math.atan2(1.8,12.)
    cx=x+h/4.1*(-yy*sin(rad))
    cy=y-h/4.1*((1.34-1.78)*cos(cc)+yy*cos(rad)*sin(cc))
    return cx,cy

def opening(b,t):
    # Early rotation stops before the pull. The camera and lights remain fixed.
    idx=min(TURN,max(0,round((t-.15)*FPS)))
    if t>=2.50:idx=pull_index(t-2.50)
    if t>=7.15:idx=pull_index(3.-(t-7.15)*3./2.12)
    a,_=key(idx)
    out=step(t,9.42,10.26)
    anchor=bear(b,idx,op=1-out)
    title=step(t,5.53,5.09)
    lines(b,'A gummy bear|under tension',100,389,65,title,INK,SEMIBOLD,maxw=720,spacing=1.46)
    lines(b,'Watch the reflection on its belly.',102,614,31,window(t,.20,5.49,.44),GRAY,maxw=710)
    next_=window(t,5.57,9.88,.45)
    lines(b,'How far did|it stretch?',100,365,66,next_,INK,SEMIBOLD,maxw=696,spacing=1.44)
    lines(b,'Follow one tiny patch.',103,601,33,window(t,6.27,9.72,.52),ACCENT,MEDIUM)
    visible=step(t,6.41,7.01)
    if not visible:return
    if anchor is None:
        anchor=(1336+805/4.1*.823*sin(math.radians(5)),559+805/4.1*.555)
    glide=step(t,9.65,11.)
    x,y=mix(np.array(anchor),np.array([LX,CY]),glide)
    size=mix(56.,UNIT,glide)
    leader=window(t,6.54,9.56,.37)
    if leader:
        b.line([(104,663),(723,663),(x-size*(1+a),y)],PAPER,6.,leader)
        b.line([(104,663),(723,663),(x-size*(1+a),y)],ACCENT,2.7,leader)
        b.dot(x-size*(1+a),y,7.,ACCENT,leader,PAPER)
    if glide<1.:
        oval(b,x,y,size*(1+a),size*.5,INK,8.,op=.26*visible*(1.-glide))
        oval(b,x,y,size*(1+a),size*.5,PAPER,4.7,op=visible*(1.-glide))
    material(b,x,y,1+a,size,op=out*visible)

def wave(s,u):
    # Side section of a single illustrative wave. Horizontal length scales
    # by s, height by its reciprocal, so the slopes scale by 1/s².
    amp=24.
    phase=1.24*pi*u
    y=546.-(amp/s)*np.cos(phase)
    slope=amp*1.24*pi*np.sin(phase)/(UNIT*s*s)
    return y,slope

def section(b,s,op,rays):
    if op<.001:return
    u=np.linspace(-1,1,181)
    y,_=wave(s,u)
    xs=RX+UNIT*s*u
    top=np.c_[xs,y]
    bottom=546+104./s
    b.line(np.vstack((top,[xs[-1],bottom],[xs[0],bottom])),ACCENT,3.5,op,fill=PALE,closed=True)
    for dv in (.32,.65):
        b.line(np.c_[xs,(1-dv)*y+dv*bottom],'#C8B7E9',1.6,op)
    for v in np.linspace(-.8,.8,9):
        x=RX+v*UNIT*s
        b.line([(x,wave(s,v)[0]+2),(x,bottom-3)],'#C8B7E9',1.55,op)
    b.line(top,ACCENT,4.2,op)
    if rays<.001:return
    for v in (-.255,.255):
        yy,m=wave(s,v)
        pt=np.array([RX+v*UNIT*s,yy])
        reflected=np.array([2*m,(m*m-1)])/(1+m*m)
        b.arrow(pt-[0,163],pt-[0,10],INK,3.5,rays,head=15.)
        b.arrow(pt+reflected*6,pt+reflected*211,ACCENT,5.,rays,head=19.)
        b.dot(*pt,6.,ACCENT,rays,PAPER)

def closeup(b,t):
    zoom=step(t,0.,.62)
    cut=step(t,.3,1.1)
    reveal=step(t,.85,1.65)
    rays=step(t,1.9,2.6)
    stretch_now=step(t,4.0,8.42)
    s=1.+stretch_now
    b.opacity=step(t,13.,12.48)
    tag(b,'From above',LX,214,zoom,35)
    tag(b,'From the side',RX,214,reveal,35)
    material(b,LX,CY,s,guide=True,cut=cut)
    b.line([(955,200),(955,793)],RULE,1.65,reveal)
    section(b,s,reveal,rays)
    left,right=LX-UNIT*s,LX+UNIT*s
    for x in (left,right):
        b.line([(x,CY+28),(x,702)],EDGE,1.7,reveal)
        b.line([(x-5,681),(x+5,701)],INK,2.7,reveal)
    b.line([(left,691),(right,691)],INK,2.4,reveal)
    b.label('Original width',LX,749,27,GRAY,op=window(t,1.25,4.34,.4))
    tag(b,'Twice as wide',LX,749,step(t,8,8.60),30,ACCENT)
    b.arrow((1163,734),(1163,780),INK,3.,rays,head=14.)
    b.label('Light in',1194,758,25,INK,align='l',op=rays)
    b.arrow((1424,780),(1424,734),ACCENT,4.,rays,head=14.)
    b.label('Light out',1454,758,25,ACCENT,align='l',op=rays)
    voice(b,'Imagine the surface is covered in tiny bumps.',window(t,.22,4.7,.4))
    voice(b,'As the patch stretches, those bumps flatten.',window(t,4.7,8.66,.4))
    voice(b,'The light now bounces back over a narrower range of angles.',step(t,8.66,9.13),33)

def camera_arm(b,theta,signal):
    """A side view of a camera with a concentric flash. The path is circular."""
    at=np.array([LX,674.])
    arm=371.
    R=rot(theta)
    def loc(x,y):
        return at+R@[x,y]
    def path(seq,colour=INK,w=3.,fill=None,alpha=1.):
        b.line(np.asarray(seq)@R.T+at,colour,w,alpha,fill=fill,closed=bool(fill))
    def plate(x0,y0,x1,y1,colour=INK,fill=INK,stroke=2.):
        path([(x0,y0),(x1,y0),(x1,y1),(x0,y1)],colour,stroke,fill)
    def arc(radius,lo,hi,n=80):
        u=np.linspace(lo,hi,n)
        return np.c_[np.sin(u),-np.cos(u)]*radius+at
    arcmax=pi*.307
    b.line(arc(arm,-arcmax,arcmax),RULE,2.7)
    for i in range(-11,12):
        ang=pi*i/36.
        b.line([at+rot(ang)@[0,-arm],at+rot(ang)@[0,-arm-(17 if i%3==0 else 9)]],EDGE,2.)
    b.dashed([at,at+[0,-arm]],EDGE,2.2,.80,9,9)
    w=260
    xs=np.linspace(-w,w,510)
    ys=4.*(1.-np.cos(xs*.091))
    b.line(np.vstack((np.c_[xs,ys],[w,39],[-w,39]))+at,ACCENT,3.2,fill=PALE,closed=True)
    # Two separated arrows show the two directions along the shared optical axis.
    path([(-39,-arm+52),(-7,-3),(7,-3),(39,-arm+52)],PALE,1.,PALE)
    b.arrow(loc(-18,-arm+73),loc(-3,-13),INK,3.6,head=18.)
    b.arrow(loc(4,-13),loc(18,-arm+73),ACCENT,6.,.11+.89*signal**.5,head=22.)
    b.dot(*at,7.,ACCENT,1.,PAPER)
    # Lens barrel and flash collar. All parts rotate about the same patch.
    u=-arm
    path([(-67,u-24),(-62,u-29),(61,u-29),(67,u-23),(67,u+23),
          (63,u+28),(-63,u+28),(-67,u+24)],INK,2.,INK)
    plate(-48,u-37,-19,u-28)
    plate(27,u-36,52,u-30)
    plate(-35,u+28,35,u+43)
    plate(-42,u+43,42,u+54)
    path([(-30,u+34),(30,u+34)],PAPER,2.)
    path([(-33,u+47),(33,u+47)],PAPER,2.)
    b.dot(*loc(-44,u-4),6.,PAPER)
    plate(-50,u+56,50,u+65,ACCENT,ACCENT)
    path([(-43,u+60.5),(43,u+60.5)],PAPER,3.)
    if theta>.005:
        a=min(1.,theta*9)
        b.line(arc(200,0,theta),ACCENT,3.,a)

def meter(b,x,y,w,text,value,colour):
    b.label(text,x,y,30,INK,align='l',weight=MEDIUM)
    y+=67.
    b.line([(x,y),(x+w,y)],'#ECECEC',47.)
    if value>0:
        b.line([(x,y),(x+w*value,y)],colour,47.)

def light(b,t):
    b.opacity=window(t,0.,13.,.49)
    theta=TILT*step(t,6.42,8.96)
    reference=brdf(2.,0.)
    before=brdf(1.,theta)/reference
    after=brdf(2.,theta)/reference
    tag(b,'Camera with flash',LX,185,1.,35)
    tag(b,'Reflected light',RX,185,1.,35)
    b.line([(955,172),(955,835)],RULE,1.65)
    camera_arm(b,theta,after)
    meter(b,1110,352,631,'Before the stretch',before,INK)
    meter(b,1110,538,631,'After the stretch',after,ACCENT)
    tag(b,'Straight on',LX,793,step(t,6.92,6.37),30,GRAY)
    tag(b,'14° to one side',LX,793,step(t,8.61,9.12),30,GRAY)
    tag(b,'8 times as bright',RX,793,window(t,2.57,6.43,.42),33,ACCENT)
    tag(b,'Less than 1% as bright',RX,793,step(t,9.16,9.67),33,ACCENT)
    voice(b,'Photograph the patch before and after the stretch.',window(t,0.,3.29,.37))
    voice(b,'Straight on, the stretched patch looks much brighter.',window(t,3.29,6.8,.4))
    voice(b,'Move the camera a little to the side.',window(t,6.8,9.54,.35))
    voice(b,'Now the reflection almost disappears.',step(t,9.54,9.94))

def relative_light(s,x,y,angle=0.):
    """Return / peak for a flash and camera sharing a direction (x,y,1).
    Rotate the full slope distribution, including its masking term.
    """
    xx,yy=cos(angle)*x+sin(angle)*y,-sin(angle)*x+cos(angle)*y
    sx=.25/(s*s)
    sy=.25/s
    density=np.exp(-.5*((xx/sx)**2+(yy/sy)**2))
    z=1./np.maximum(1e-15,np.hypot(sx*xx,sy*yy))
    loss=np.exp(-.5*z*z)/(np.sqrt(2*pi)*z) - .5*erfc(z/np.sqrt(2.))
    g=1./(1.+np.maximum(loss,0.))
    return density*g*g*(1.+x*x+y*y)**3

@lru_cache(maxsize=8)
def dots(s,angle,small):
    # Even sampling of camera slopes. Soften the half-maximum threshold
    # slightly to avoid a strobe as the boundary moves through the samples.
    half,pitch,rad=(9,12,4.7) if small else (16,16,6.18)
    coords=np.arange(-half,half+1)
    xx,yy=np.meshgrid(coords*.415/half,-coords*.415/half)
    value=relative_light(s,xx,yy,angle)
    outside=np.hypot(xx,yy)>.41500001
    f=np.clip((value-.385)/.23,0.,1.)
    f=f*f*(3.-2.*f)
    d=np.arange(pitch)+.5-pitch/2
    disk=np.clip(rad+.50-np.hypot(d[:,None],d[None,:]),0.,1.)
    col=np.array([218.,218.,218.])
    purple=np.array([95.,30.,190.])
    cols=col+(purple-col)*f[...,None]
    cols[outside,:]=255.
    a=255.+(cols[:,None,:,None,:]-255.)*disk[None,:,None,:,None]
    return np.rint(a.reshape((len(xx)*pitch,len(xx)*pitch,3))).astype('uint8')

def views(b,x,y,s,angle=0.,small=False,op=1.):
    if op*b.opacity<=.001:return
    pix=dots(s,angle,small)
    m=ImageMobject(pix)
    m.height=len(pix)*U
    m.move_to(p(x,y))
    if op*b.opacity<.999:m.set_opacity(op*b.opacity)
    b.item(m)

def arc_arrow(b,x,y,r,start,end,op=1.,col=ACCENT):
    if op*b.opacity<.001 or abs(start-end)<.05:return
    def at(t):return [x+r*np.cos(t),y+r*np.sin(t)]
    a=end-np.sign(end-start)*min(.128,.58*abs(end-start))
    b.line(np.array(at(np.linspace(start,a,85))).T,col,3.5,op)
    b.arrow(at(a),at(end),col,3.5,op,head=18.)

def match(b,t):
    b.opacity=window(t,0.,20.,.45)
    s=1.+step(t,3.85,7.29)
    angle=-pi*.5*step(t,11.32,13.86)
    y=502.
    tag(b,'Shape of the patch',LX,178,1.,35)
    tag(b,'Bright viewing angles',RX,178,1.,35)
    b.line([(955,164),(955,850)],RULE,1.65)
    material(b,LX,y,s,guide=True)
    views(b,RX,y,s,angle)
    arrow=window(t,11.1,15.19,.51)
    arc_arrow(b,RX,y,274.,-.5*pi,-.5*pi-angle,arrow)
    show=window(t,6.92,11.01,.41)
    tag(b,'Twice as wide',LX,812,show,29,ACCENT)
    tag(b,'Narrower from side to side',RX,812,show,29,ACCENT)
    change=window(t,11.,15.55,.39)
    tag(b,'Same shape',LX,812,change,29,GRAY)
    tag(b,'A quarter-turn',RX,812,change,29,ACCENT)
    cue=step(t,15.55,15.91)
    tag(b,'Wider from side to side',LX,812,cue,29,ACCENT)
    tag(b,'Narrower from top to bottom',RX,812,cue,29,ACCENT)
    voice(b,'Each dot is a camera angle. Purple marks the brightest views.',window(t,0.,4.51,.37),33)
    voice(b,'As the patch widens, fewer angles catch the light.',window(t,4.51,7.87,.38))
    voice(b,'One stretch explains both changes.',window(t,7.87,11.,.36))
    voice(b,'Now turn just the pattern of bright views.',window(t,11.,15.55,.37))
    voice(b,'Each change is possible.',window(t,15.55,17.59,.28))
    voice(b,'No single movement can explain this pair.',step(t,17.59,17.92))

def turn(b,t):
    b.opacity=window(t,0.,14.,.45)
    tag(b,'Stretch',LX,163,1.,34)
    tag(b,'Stretch and a half-turn',RX,163,1.,34)
    b.line([(955,151),(955,878)],RULE,1.65)
    s=1.+step(t,1.6,4.69)
    phi=-pi*step(t,4.99,8.41)
    visible=window(t,.73,9.83,.57)
    y=421.
    unit=106.
    for cx,angle in [(LX,0.),(RX,phi)]:
        material(b,cx,y,s,unit,angle=angle)
        views(b,cx,772.,s,angle,small=True)
        # A signed material mark. The two quadratic observations carry no such sign.
        mark=rot(-angle)@[.68*s*unit,-.127*unit]+[cx,y]
        b.dot(*mark,14.,INK,visible,PAPER)
    arc_arrow(b,RX,y,228.,-.094,-.094-phi,window(t,5.0,8.88,.44),GRAY)
    voice(b,'Two different moves can also fit. Watch the black dots.',window(t,0.,4.3,.4),34,954)
    voice(b,'Only the patch on the right turns.',window(t,4.3,8.72,.38),34,954)
    voice(b,'Take away the black dots.',window(t,8.72,11.12,.32),34,954)
    voice(b,'The shapes and the reflections look identical.',step(t,11.12,11.49),34,954)

def ending(b,t):
    b.opacity=step(t,0.,.53)
    idx=recoil_index(t-1.14)
    bear(b,idx)
    lines(b,'The patch doubled|in width.',100,318,55,1.,INK,SEMIBOLD,maxw=726,spacing=1.46)
    lines(b,'Did it turn as well?',102,534,39,step(t,.78,1.36),INK,MEDIUM)
    lines(b,'We’d need another clue.',102,613,34,step(t,2.83,3.46),ACCENT,MEDIUM)
    lines(b,'Deformation–Appearance|Reciprocity and Consistency',103,823,22,step(t,3.53,4.19),GRAY,MEDIUM,spacing=1.72)
