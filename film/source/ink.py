"""Drawing primitives. 1920 by 1080 design grid, mapped to Manim's 16:9 frame."""
from functools import lru_cache
from math import pi
import numpy as np
from manim import (config, Text, MathTex, SVGMobject, VMobject, VGroup, ManimColor, TexTemplate,
                   LEFT, RIGHT, ORIGIN, NORMAL, BOLD, MEDIUM, SEMIBOLD, WHITE)
from pathlib import Path

PAPER='#FFFFFF'
INK='#000000'
MUTED='#393939'
FAINT='#AAAAAA'
RULE='#D4D4D4'
REFERENCE=INK
ACCENT='#5F1EBE'
PALE='#EEEEEE'
G='Geist'
U=1./135.
config.background_color=PAPER
config.frame_height=8
config.frame_width=128/9
config.disable_caching=True
TEMPLATE=TexTemplate()
TEMPLATE.add_to_preamble(r"\usepackage{sfmath}")
TEMPLATE.add_to_preamble(r"\usepackage{bm}")
TEMPLATE.add_to_preamble(r"\newcommand{\diag}{\operatorname{diag}}")
TEMPLATE.add_to_preamble(r"\newcommand{\tr}{\operatorname{tr}}")

def p(x,y):
    return np.array([(x-960)*U,(540-y)*U,0.])

def xyz(a):
    a=np.asarray(a,dtype=float)
    return np.column_stack([(a[:,0]-960)*U,(540-a[:,1])*U,np.zeros(len(a))])

def smooth(x):
    y=max(0.,min(1.,x))
    return y*y*(3.-2.*y)

def step(t,a,b):
    return smooth((t-a)/(b-a))

def window(t,a,b,r=.52):
    return step(t,a,a+r)*step(t,b,b-r)

def mix(a,b,z):
    return (1-z)*a+z*b

def tone(a,b,f):
    """Interpolate two palette colours in sRGB."""
    rgb=lambda s: np.array([int(s[i:i+2],16) for i in (1,3,5)])
    return '#%02X%02X%02X'%tuple(np.rint(mix(rgb(a),rgb(b),max(0.,min(1.,f)))).astype(int))

@lru_cache(maxsize=40)
def cap(font,weight):
    return Text('H',font=font,weight=weight,font_size=56).height

@lru_cache(maxsize=8)
def texcap():
    return MathTex('H',tex_template=TEMPLATE,font_size=48).height

@lru_cache(maxsize=700)
def vector(txt,font,weight,sz,col):
    if font=='math':
        m=MathTex(txt,tex_template=TEMPLATE,font_size=48,color=col)
        scale=U*sz/texcap()
    else:
        m=Text(txt,font=font,weight=weight,font_size=56,color=col,line_spacing=0.88)
        scale=U*sz/cap(font,weight)
    return m.scale(scale)

@lru_cache(maxsize=1800)
def fixed(txt,x,y,sz,col,font,weight,align,maxw,rot):
    m=vector(txt,font,weight,sz,col).copy()
    if maxw is not None and m.width > U*maxw:
        m.scale_to_fit_width(U*maxw)
    if rot: m.rotate(rot)
    m.move_to(p(x,y),aligned_edge={'c':ORIGIN,'l':LEFT,'r':RIGHT}[align])
    return m

@lru_cache(maxsize=1)
def brand_mark():
    """The supplied horizontal lockup, with its original paths and proportions."""
    path=Path(__file__).resolve().parent / "assets" / "HCLTech.svg"
    return SVGMobject(str(path)).scale_to_fit_width(313*U).move_to(p(1825,64),aligned_edge=RIGHT)

class Plate:
    """Everything on a plate is native Manim vector geometry or TeX outlines."""
    def __init__(self):
        self.objects=[]
        self.opacity=1.
        self.labels=[]

    def item(self,m):
        self.objects.append(m)
        return m

    def label(self,s,x,y,sz=28,col=INK,*,font=G,weight=NORMAL,align='c',maxw=None,op=1.,rot=0.,moving=False):
        alpha=min(1.,op*self.opacity)
        if alpha<=.001: return
        s=str(s)
        factory=fixed.__wrapped__ if moving else fixed
        m=factory(s,x,y,sz,col,font,weight,align,maxw,rot)
        if alpha<.999: m=m.copy().set_opacity(alpha)
        self.labels.append((s,m))
        return self.item(m)

    def math(self,s,x,y,sz=36,col=INK,**kw):
        return self.label(s,x,y,sz,col,font='math',**kw)

    def title(self,s,y=198,op=1.,x=94,align='l',maxw=1720,sz=50):
        return self.label(s,x,y,sz,font=G,weight=SEMIBOLD,align=align,maxw=maxw,op=op)

    def number(self,s,x,y,sz=29,col=INK,op=1.,align='c'):
        # Digit outlines stay fixed; there is no TeX or Pango call per new value.
        # Use tabular positions for Geist digits with natural punctuation widths.
        widths=[sz*{'.':.39,'%':1.28}.get(ch,.875) for ch in s]
        cursor=x-{'l':0.,'c':.5,'r':1.}[align]*sum(widths)
        for ch,width in zip(s,widths):
            if ch!=' ':
                dy=.412*sz if ch=='.' else 0.
                self.label(ch,cursor+width/2,y+dy,sz,col,font=G,op=op)
            cursor+=width

    def line(self,points,col=INK,w=3.,op=1.,fill=None,fo=1.,closed=False):
        alpha=min(op*self.opacity,1.)
        if alpha<=.001: return
        pts=xyz(points)
        if closed: pts=np.vstack((pts,pts[0]))
        if len(pts)<2: return
        m=VMobject(stroke_color=col,stroke_width=w/1.35,stroke_opacity=alpha,
                    fill_color=fill or col,fill_opacity=fo*alpha if fill else 0)
        m.set_points_as_corners(pts)
        return self.item(m)

    def dashed(self,points,col=MUTED,w=2.3,op=1.,on=12.,off=8.):
        if op*self.opacity<=.001:return
        Q=np.array(points,dtype=float)
        d=np.cumsum(np.r_[0.,np.hypot(*np.diff(Q,axis=0).T)])
        if d[-1]<.01:return
        starts=np.arange(0.,d[-1],on+off)
        samples=np.minimum(starts[:,None]+np.linspace(0,on,6)[None,:],d[-1])
        xx=np.interp(samples,d,Q[:,0]); yy=np.interp(samples,d,Q[:,1])
        pts=xyz(np.stack((xx,yy),axis=-1).reshape(-1,2)).reshape(-1,6,3)
        a=pts[:,:-1,:].reshape(-1,3); b=pts[:,1:,:].reshape(-1,3)
        m=VMobject(stroke_color=col,stroke_width=w/1.35,stroke_opacity=min(op*self.opacity,1.))
        m.set_points(np.stack([a,(2*a+b)/3,(a+2*b)/3,b],axis=1).reshape(-1,3))
        return self.item(m)

    def dot(self,x,y,r=6,col=INK,op=1.,outline=None,square=False):
        q=np.linspace(0,2*pi,33)
        xy=np.array([[-1,-1],[1,-1],[1,1],[-1,1]]) if square else np.c_[np.cos(q),np.sin(q)]
        return self.line(xy*r+[x,y],outline or col,2.5 if outline else .1,op,fill=col,closed=True)

    def arrow(self,a,b,col=INK,w=3.3,op=1.,head=16.,portion=1.):
        if portion<=.001 or op*self.opacity<=.001: return
        a=np.array(a); b=mix(a,np.array(b),portion)
        length=np.linalg.norm(b-a)
        if length<=.1:return
        d=(b-a)/length; n=np.array([-d[1],d[0]])
        h=min(head,length*.46)
        self.line([a,b-d*h*.68],col,w,op)
        self.line([b,b-d*h+n*h*.405,b-d*h-n*h*.405],col,.4,op,fill=col,closed=True)

    def header(self,chapter,op=1.,chapter_op=1.):
        self.label('DARC I',95,64,25,ACCENT,align='l',weight=BOLD,op=op)
        self.line([(239,46),(239,82)],FAINT,1.65,op)
        self.label('Deformation–Appearance Reciprocity and Consistency',266,65,20,INK,align='l',op=op,maxw=732)
        self.label(chapter,1453,65,20,MUTED,align='r',weight=MEDIUM,op=chapter_op,maxw=412)
        if op>.001:
            logo=brand_mark()
            self.item(logo if op>=.999 else logo.copy().set_opacity(op))
        self.line([(95,111),(1825,111)],RULE,1.65,op)

    def caption(self,txt,op=1.,y=947,col=INK,sz=32,weight=NORMAL):
        self.label(txt,960,y,sz,col,weight=weight,op=op,maxw=1710)
