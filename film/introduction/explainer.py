"""DARC I, an illustrated introduction for a general audience."""
from manim import Scene, Animation, Group, VectorizedPoint, linear
import pictures as art
from ink import Plate

SECTIONS=[
    ('Bear','A gummy bear under tension',11,art.opening),
    ('Patch','A closer look',13,art.closeup),
    ('Light','Changing the viewing angle',13,art.light),
    ('Match','Putting the two clues together',20,art.match),
    ('Turn','The hidden half-turn',14,art.turn),
    ('Return','The stretch we can measure',7,art.ending),
]

def frame(index,t):
    b=Plate()
    _,_,duration,draw=SECTIONS[index]
    draw(b,t)
    b.opacity=1.
    art.identity(b)
    return b

class Timeline(Animation):
    def __init__(self,index):
        self.index=index
        self.seconds=SECTIONS[index][2]
        super().__init__(Group(VectorizedPoint()),run_time=self.seconds,rate_func=linear)
    def interpolate_mobject(self,alpha):
        self.mobject.submobjects=frame(self.index,self.seconds*alpha).objects

class Chapter(Scene):
    def get_moving_and_static_mobjects(self,animations):
        # Each timeline replaces the children of its root Group every frame.
        # Keep only the live roots. Capturing their initial children separately
        # would paint the first pose over all subsequent frames.
        return [animation.mobject for animation in animations], []
    def construct(self):
        self.play(Timeline(self.index))
class Bear(Chapter): index=0
class Patch(Chapter): index=1
class Light(Chapter): index=2
class Match(Chapter): index=3
class Turn(Chapter): index=4
class Return(Chapter): index=5
