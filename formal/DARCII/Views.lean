import DARCII.Correlation

/-!
# Recovery of a full covariance from three calibrated projections

The front detector has axes (e₁,e₂) and oriented normal n. The tilted
detectors have axes (c e₁ ± t n,e₂) with c² + t² = 1. They share a
coordinate convention. Both c and t must be nonzero.
-/

noncomputable section
open Matrix Real
namespace DARC.Optics.Signed

structure Tilt where
  c : ℝ
  t : ℝ
  unit : c^2 + t^2 = 1
  cos_ne : c ≠ 0
  sin_ne : t ≠ 0

def fortyFive : Tilt :=
  ⟨√2/2, √2/2, by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)],
    by positivity, by positivity⟩

def Tilt.opposite (a : Tilt) : Tilt :=
  ⟨a.c,-a.t, by rw [neg_sq,a.unit], a.cos_ne, neg_ne_zero.mpr a.sin_ne⟩

def Tilt.axes (a : Tilt) : Cov3 :=
  !![a.c,0,-a.t; 0,1,0; a.t,0,a.c]

theorem axes_ortho (a : Tilt) : a.axesᵀ * a.axes = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Tilt.axes, mul_apply, Fin.sum_univ_succ] <;>
    nlinarith [a.unit]

theorem axes_det (a : Tilt) : a.axes.det = 1 := by
  simp [Tilt.axes, det_fin_three]
  nlinarith [a.unit]

def oblique (p : Pose) (a : Tilt) : Pose where
  axes := p.axes * a.axes
  origin := p.origin
  ortho := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc p.axesᵀ, p.ortho,
      Matrix.one_mul, axes_ortho]
  oriented := by rw [det_mul, p.oriented, axes_det, one_mul]

def localCov (p : Pose) (S : Cov3) := p.axesᵀ * S * p.axes
def tilted (a : Tilt) (S : Cov3) := front (a.axesᵀ * S * a.axes)

theorem oblique_footprint (p : Pose) (a : Tilt) (S : Cov3) :
    (oblique p a).footprint S = tilted a (localCov p S) := by
  simp only [Pose.footprint, oblique, tilted, front, localCov, transpose_mul, Matrix.mul_assoc]

/-- The second detector coordinate is unchanged. The off-diagonal entry of
each footprint contains the second component of the mixed column. -/
theorem tilted_entries (a : Tilt) {S : Cov3} (hs : S.PosDef) :
    tilted a S 0 0 = a.c^2 * S 0 0 + 2*a.c*a.t * S 0 2 + a.t^2 * S 2 2 ∧
    tilted a S 0 1 = a.c * S 0 1 + a.t * S 1 2 := by
  constructor <;>
    simp [tilted, front, views, axes, Tilt.axes, mul_apply,
      Fin.sum_univ_succ, symmetric_entry hs 0 2, symmetric_entry hs 1 2]
  ring

/-- Three ordered measurements. The sign of the tilt is part of calibration. -/
structure Triple (α : Type) where
  centre : α
  plus : α
  minus : α

def Triple.map {α β : Type} (f : α → β) (p : Triple α) : Triple β :=
  ⟨f p.centre, f p.plus, f p.minus⟩

def projections (a : Tilt) (S : Cov3) : Triple Cov2 :=
  ⟨front S, tilted a S, tilted a.opposite S⟩

def recoverMixed (a : Tilt) (p : Triple Cov2) : Vec 2 :=
  ![(p.plus 0 0 - p.minus 0 0) / (4*a.c*a.t),
    (p.plus 0 1 - p.minus 0 1) / (2*a.t)]

def recoverNormal (a : Tilt) (p : Triple Cov2) : ℝ :=
  (p.plus 0 0 + p.minus 0 0 - 2*a.c^2*p.centre 0 0) / (2*a.t^2)

def recoverCov (a : Tilt) (p : Triple Cov2) : Cov3 :=
  assemble p.centre (recoverMixed a p) (recoverNormal a p)

theorem recover_mixed (a : Tilt) {S : Cov3} (hs : S.PosDef) :
    recoverMixed a (projections a S) = mixedColumn S := by
  have cp := a.cos_ne
  have tp := a.sin_ne
  obtain ⟨x,y⟩ := tilted_entries a hs
  obtain ⟨z,w⟩ := tilted_entries a.opposite hs
  ext i
  fin_cases i <;> simp [recoverMixed, projections, x, y, z, w, mixedColumn] <;>
    simp only [Tilt.opposite] <;>
    field_simp <;> ring

theorem recover_normal (a : Tilt) {S : Cov3} (hs : S.PosDef) :
    recoverNormal a (projections a S) = normalVar S := by
  have ht := a.sin_ne
  have e := (tilted_entries a hs).1
  have f := (tilted_entries a.opposite hs).1
  simp only [recoverNormal, projections, e, f, normalVar]
  simp only [Tilt.opposite]
  change (_ + _ - 2*a.c^2*S 0 0) / (2*a.t^2) = _
  field_simp
  ring

theorem recover_cov (a : Tilt) {S : Cov3} (hs : S.PosDef) :
    recoverCov a (projections a S) = S := by
  rw [recoverCov, recover_mixed a hs, recover_normal a hs]
  exact reassemble hs

theorem projections_injective (a : Tilt) {S T : Cov3} (hs : S.PosDef) (ht : T.PosDef) :
    projections a S = projections a T ↔ S = T :=
  ⟨fun e => (recover_cov a hs).symm.trans
    ((congrArg (recoverCov a) e).trans (recover_cov a ht)), congrArg _⟩

end DARC.Optics.Signed
