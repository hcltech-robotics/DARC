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

def frame(index,t):
    _,chapter,duration,draw=SECTIONS[index]
    b=Plate()
    begin=step(t,0.,.55) if index==0 else 1.
    end=step(t,duration,duration-.65) if index==len(SECTIONS)-1 else 1.
    b.header('',begin*end)
    b.label(chapter,1824,65,23,darc.MUTED,align='r',weight=darc.MEDIUM,op=window(t,0,duration,.45))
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
