import DARCII.Rays

/-!
# Consistency of arbitrary opacity readings

Real division, square root and logarithm are total functions in Lean.
A decoded value alone therefore cannot certify admissibility. We recover
the single extinction weight, require positivity and check all twelve
samples by reprojecting. These conditions are necessary and sufficient.
-/

noncomputable section
open Matrix Real
namespace DARC.Optics.Signed

structure Rig where
  tilt : Tilt
  step : ℝ
  step_pos : 0 < step

namespace Rig
variable (i : Rig)

def measure (p : Pose) (w : ℝ) (S : Cov3) (y : V3) : Scan :=
  capture p i.tilt i.step w S y

def covariance (r : Scan) := fromRays i.tilt i.step r

def weight (r : Scan) : ℝ :=
  attenuation r.centre.centre * (2 * π * √(front (i.covariance r)).det)

def project (w : ℝ) (S : Cov3) : Scan :=
  (projections i.tilt S).map (ideal i.step w)

def Valid (r : Scan) : Prop :=
  (i.covariance r).PosDef ∧ 0 < i.weight r ∧
    i.project (i.weight r) (i.covariance r) = r

theorem measure_eq (p : Pose) (w : ℝ) {S : Cov3} (hs : S.PosDef) (y : V3) :
    i.measure p w S y = i.project w (localCov p S) := by
  simp only [measure, capture, sample_ideal _ i.step w hs, project, projections,
    Triple.map, oblique_footprint]
  rfl

theorem recovered (p : Pose) {w : ℝ} (hw : 0 < w) {S : Cov3} (hs : S.PosDef) (y : V3) :
    i.covariance (i.measure p w S y) = localCov p S :=
  from_rays p i.tilt i.step_pos hw hs y

theorem weight_recovered (p : Pose) {w : ℝ} (hw : 0 < w)
    {S : Cov3} (hs : S.PosDef) (y : V3) :
    i.weight (i.measure p w S y) = w := by
  have hp := (p.footprint_pd hs).det_pos
  rw [weight, i.recovered p hw hs, i.measure_eq p w hs]
  change attenuation (opacity (peakDepth w (p.footprint S))) *
    (2 * π * √(p.footprint S).det) = _
  rw [attenuation_eq, peakDepth, div_mul_cancel₀ _]
  positivity

theorem valid_measure (p : Pose) {w : ℝ} (hw : 0 < w)
    {S : Cov3} (hs : S.PosDef) (y : V3) :
    i.Valid (i.measure p w S y) := by
  rw [Valid, i.weight_recovered p hw hs, i.recovered p hw hs]
  exact ⟨p.rotated_pd hs, hw, (i.measure_eq p w hs y).symm⟩

theorem realise (p : Pose) (y : V3) {r : Scan} (hr : i.Valid r) :
    (carry p.axes (i.covariance r)).PosDef ∧
      i.measure p (i.weight r) (carry p.axes (i.covariance r)) y = r := by
  have hp := carry_pd hr.1 (show 0 < p.axes.det by rw [p.oriented]; norm_num)
  exact ⟨hp,by rw [i.measure_eq p _ hp,local_world,hr.2.2]⟩

/-- Input validation is expressed entirely in measured numbers and calibration.
A pose and centre can be chosen arbitrarily when constructing a witness. -/
theorem valid_iff (p : Pose) (y : V3) (r : Scan) :
    i.Valid r ↔ ∃ (S : Cov3) (w : ℝ), S.PosDef ∧ 0 < w ∧ i.measure p w S y = r := by
  constructor
  · intro hr
    obtain ⟨h,e⟩ := i.realise p y hr
    exact ⟨_,_,h,hr.2.1,e⟩
  · rintro ⟨S,w,hp,hw,rfl⟩
    exact i.valid_measure p hw hp y

theorem project_left_inverse {w : ℝ} (hw : 0 < w)
    {S : Cov3} (hs : S.PosDef) :
    i.covariance (i.project w S) = S ∧ i.weight (i.project w S) = w := by
  let p : Pose := ⟨1,0, by simp, det_one⟩
  let y : V3 := 0
  have hp := carry_pd hs (show 0 < p.axes.det by rw [p.oriented]; norm_num)
  have e : i.measure p w (carry p.axes S) y = i.project w S := by
    rw [i.measure_eq p _ hp, local_world]
  rw [← e, i.recovered p hw hp, i.weight_recovered p hw hp, local_world]
  exact ⟨rfl,rfl⟩

end Rig
end DARC.Optics.Signed
