"""Manim CE scenes for the DARC I film. Times in seconds at any frame rate."""
import numpy as np
from manim import config, Scene, Animation, VGroup, VectorizedPoint, linear
import darc
import inference
import limits
from ink import Plate, U, step, window, PAPER

SECTIONS = [
    ('Inquiry','Physical inference',22, darc.opening),
    ('Experiment','The forward model',20,darc.experiment),
    ('Forms','Equivariance',27,inference.forms),
    ('Criterion','Orbit membership',20,inference.criterion),
    ('QuarterTurn','An incompatible observation',20,inference.quarter_turn),
    ('SignedMaps','The stabiliser',18,limits.sign),
    ('Proportional','Strain and symmetry',21,limits.continuum),
]

# Alternate cut for uploads with a 140 s limit. Resample each scene at the
# new times before drawing any geometry. The main timeline is unchanged.
ORIGINAL = tuple(SECTIONS)
SHORT_SECONDS = (21, 19, 25, 18, 19, 17, 19)

def set_cut(short=False):
    if not short:
        SECTIONS[:] = ORIGINAL
        return
    def retime(draw, ratio):
        return lambda plate, t: draw(plate, t*ratio)
    SECTIONS[:] = [
        (name, topic, length, retime(draw, original/length))
        for (name,topic,original,draw),length in zip(ORIGINAL,SHORT_SECONDS,strict=True)
    ]

def frame(index,t):
    _,chapter,duration,draw=SECTIONS[index]
    b=Plate()
    begin=step(t,0.,.55) if index==0 else 1.
    end=step(t,duration,duration-.65) if index==len(SECTIONS)-1 else 1.
    b.header(chapter,begin*end,window(t,0,duration,.45))
    b.opacity=window(t,0,duration,.52)
    draw(b,t)
    return b

class Timeline(Animation):
    """Update native Manim geometry at absolute time instead of interpolating image pixels."""
    def __init__(self,index):
        self.index=index
        self.length=SECTIONS[index][2]
        super().__init__(VGroup(VectorizedPoint()),run_time=self.length,rate_func=linear)
    def interpolate_mobject(self,alpha):
        self.mobject.submobjects=frame(self.index,alpha*self.length).objects

class Shot(Scene):
    index=0
    def construct(self):
        self.play(Timeline(self.index))

class Inquiry(Shot): index=0
class Experiment(Shot): index=1

class Forms(Shot): index=2
class Criterion(Shot): index=3

class QuarterTurn(Shot): index=4

class SignedMaps(Shot): index=5
class Proportional(Shot): index=6

class DARC(Scene):
    """Render as one standard Manim scene, or render the component scenes separately."""
    def construct(self):
        for i in range(len(SECTIONS)):
            self.clear()
            self.play(Timeline(i))
