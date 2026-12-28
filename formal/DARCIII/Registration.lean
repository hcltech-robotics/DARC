import DARCIII.Evidence

/-!
# Linking an optical experiment to mechanical gradients

Registration is a statement about the true state and the observation model.
Passing a sensor test cannot establish it. We prove it for records generated
by the Part I shell map, without identifying relief with thickness stretch.
-/

noncomputable section
open Matrix
namespace DARC.Optimisation
open Optics Optics.Signed Optics.Symmetry

/-- The data and the *independently supplied* material calibration. -/
structure Sample where
  data : Evidence
  A : Motion

namespace Sample

variable (z : Sample)

def band : Band := z.data.bounds z.A
def base : ℝ := cost (mat z.A)
def trial (g : Motion) : ℝ := work z.A g
def precise := z.data.exactCost z.A

/-- In addition to matching the true tangent axes at both states, the
actual relative motion has to reproduce every measured sample. -/
structure Registered (z : Sample) (F H : ShellGradient) : Prop where
  source : Regular F
  target : Regular H
  before : z.data.p.tracks F
  after : z.data.q.tracks H
  reference : mat z.A = z.data.p.inPlane F
  motion : ∃ g, z.data.fits g ∧ mat (g*z.A) = z.data.q.inPlane H

namespace Registered

variable {z} {F H : ShellGradient} (h : z.Registered F H)
include h

theorem valid : z.data.valid := by
  obtain ⟨g,hg,_⟩ := h.motion
  exact z.data.exists_iff.mp ⟨g,hg⟩

theorem baseline : z.base = elastic 1 F := by
  unfold Sample.base
  rw [h.reference]
  exact cost_eq (z.data.p.local_metric h.source h.before).1

theorem realised : ∃ g, z.data.fits g ∧ z.trial g = elastic 1 H := by
  obtain ⟨g,hg,he⟩ := h.motion
  refine ⟨g,hg,?_⟩
  rw [trial, work, he]
  exact cost_eq (z.data.q.local_metric h.target h.after).1

theorem encloses : z.band.contains (elastic 1 H) :=
  ((z.data.raw_costs_iff z.A _).mp h.realised).2

end Registered
end Sample

/-- Inputs of a calibrated forward experiment. S is in world coordinates,
P in the first tangent frame; the volume ratio and relief stretch have
different physical roles. -/
structure Acquisition where
  p : Pose
  q : Pose
  i : Rig
  j : Rig
  k : SpecMeter
  x : V3
  y : V3
  w : ℝ
  S : Cov3
  P : Cov2
  ν : ℝ
  relief : ℝ
  weight : 0 < w
  spatial : S.PosDef
  angular : P.PosDef
  volume_pos : 0 < ν
  relief_pos : 0 < relief

namespace Acquisition

variable (a : Acquisition) {F H : ShellGradient}

/-- Measurements from the actual world-space shell step. -/
def record (F H : ShellGradient) : Evidence :=
  ⟨a.p,a.q,a.i,a.j,a.k,a.x,a.y,referenceReading a.p a.i a.k a.x a.w a.S a.P,
    ⟨a.j.measure a.q a.w (carry (shellMap F H a.ν) a.S) a.y,
      reflectAt a.k a.k.after (roughness (relativeTangent a.p a.q F H) a.relief a.P)⟩⟩

def observe (H : ShellGradient) (hf : Regular F) (hp : a.p.tracks F) : Sample :=
  ⟨a.record F H,liftMap (a.p.inPlane F) (in_plane_positive hf hp)⟩

theorem registered (hf : Regular F) (hh : Regular H)
    (hp : a.p.tracks F) (hq : a.q.tracks H) :
    (a.observe H hf hp).Registered F H := by
  let g := liftMap (relativeTangent a.p a.q F H) (relative_positive hf hh hp hq)
  refine ⟨hf,hh,hp,hq,rfl,g,?_,relative_on_tangents a.q H hf hp⟩
  have ht : 0 < heightStep F H a.ν := div_pos a.volume_pos (tangent_step_pos hf hh)
  refine ⟨heightStep F H a.ν,a.relief,a.P,
    ⟨ht,a.S,a.w,a.spatial,a.weight,rfl,?_⟩,a.angular,a.relief_pos,rfl,rfl⟩
  exact congrArg (fun T => a.j.measure a.q a.w (carry T a.S) a.y)
    (shell_coordinates hf hh hp hq a.ν).symm

/-- Either a signed cue or two independent forms suffice for a zero-width
energy test. These are sufficient design conditions, not necessities. -/
theorem precise (H : ShellGradient) (hf : Regular F) (hp : a.p.tracks F)
    (hc : mixedColumn (localCov a.p a.S) ≠ 0 ∨
      (instrument (front (localCov a.p a.S)) a.P⁻¹).det ≠ 0) :
    (a.observe H hf hp).precise := by
  have hr : a.i.covariance (a.i.measure a.p a.w a.S a.x) = localCov a.p a.S :=
    a.i.recovered a.p a.weight a.spatial a.x
  rcases hc with hc|hc
  · left
    change mixedColumn (a.i.covariance (a.i.measure a.p a.w a.S a.x)) ≠ 0
    rwa [hr]
  · right; left
    have hk : initialK a.k (referenceReading a.p a.i a.k a.x a.w a.S a.P) = a.P⁻¹ :=
      precision_eq a.k.step_pos a.angular a.k.before
    change (instrument (front (a.i.covariance (a.i.measure a.p a.w a.S a.x)))
      (initialK a.k (referenceReading a.p a.i a.k a.x a.w a.S a.P))).det ≠ 0
    rwa [hr,hk]

end Acquisition
end DARC.Optimisation
