import DARCII.Views

/-!
# From measured full-line opacities to a signed spatial reading

Each detector supplies a centre opacity and the three off-centre
opacities at (d,0), (0,d), (d,d). The centre is registered separately
on each detector. No extinction weight is passed to the inverse.
-/

noncomputable section
open Matrix Real
namespace DARC.Optics.Signed

structure Samples where
  centre : ℝ
  offsets : V3

abbrev Scan := Triple Samples

/-- This acquisition uses the volume-density integral in Pose.alpha. -/
def sample (p : Pose) (d w : ℝ) (S : Cov3) (y : V3) : Samples :=
  ⟨p.alpha w S y (p.screen y),
    fun i => p.alpha w S y (tilts d i + p.screen y)⟩

def ideal (d w : ℝ) (C : Cov2) : Samples :=
  ⟨opacity (peakDepth w C), fun i => opacity (depth w C (tilts d i))⟩

def readFootprint (d : ℝ) (r : Samples) : Cov2 :=
  (angularForm d (fun i => -2 * log (attenuation (r.offsets i) / attenuation r.centre)))⁻¹

theorem sample_ideal (p : Pose) (d w : ℝ) {S : Cov3} (hs : S.PosDef) (y : V3) :
    sample p d w S y = ideal d w (p.footprint S) := by
  simp only [sample, ideal, p.peak_eq w hs, p.alpha_eq w hs, add_sub_cancel_right]

theorem ideal_decode {C : Cov2} (hc : C.PosDef) {d w : ℝ} (hd : 0 < d) (hw : 0 < w) :
    readFootprint d (ideal d w C) = C := by
  have he (p : Vec 2) : -2 * log (depth w C p / peakDepth w C) = p ⬝ᵥ C⁻¹ *ᵥ p := by
    rw [depth, mul_div_cancel_left₀ _ (peak_pos hw hc).ne', Real.log_exp]
    ring
  simp only [readFootprint, ideal, attenuation_eq, he, angularForm_eq hd (symmetric₂ hc.inv),
    nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hc.det_pos.ne')]

theorem sample_decode (p : Pose) {d w : ℝ} (hd : 0 < d) (hw : 0 < w)
    {S : Cov3} (hs : S.PosDef) (y : V3) :
    readFootprint d (sample p d w S y) = p.footprint S := by
  rw [sample_ideal p d w hs, ideal_decode (p.footprint_pd hs) hd hw]

def capture (p : Pose) (a : Tilt) (d w : ℝ) (S : Cov3) (y : V3) : Scan :=
  ⟨sample p d w S y, sample (oblique p a) d w S y, sample (oblique p a.opposite) d w S y⟩

def fromRays (a : Tilt) (d : ℝ) (r : Scan) : Cov3 :=
  recoverCov a (r.map (readFootprint d))

theorem captured_projections (p : Pose) (a : Tilt) {d w : ℝ} (hd : 0 < d) (hw : 0 < w)
    {S : Cov3} (hs : S.PosDef) (y : V3) :
    (capture p a d w S y).map (readFootprint d) = projections a (localCov p S) := by
  simp only [capture, Triple.map, sample_decode _ hd hw hs, oblique_footprint, projections]
  rfl

/-- Twelve real samples recover the covariance in the oriented observer frame.
The theorem makes no assumption that the tangent axes follow material fibres. -/
theorem from_rays (p : Pose) (a : Tilt) {d w : ℝ} (hd : 0 < d) (hw : 0 < w)
    {S : Cov3} (hs : S.PosDef) (y : V3) :
    fromRays a d (capture p a d w S y) = localCov p S := by
  rw [fromRays, captured_projections p a hd hw hs]
  exact recover_cov a (p.rotated_pd hs)

theorem world_local (p : Pose) (S : Cov3) : carry p.axes (localCov p S) = S := by
  have h := Matrix.mul_eq_one_comm.mp p.ortho
  rw [carry, localCov, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.one_mul,
    Matrix.mul_assoc, h, Matrix.mul_one]

theorem local_world (p : Pose) (S : Cov3) : localCov p (carry p.axes S) = S := by
  rw [localCov, carry, ← Matrix.mul_assoc, ← Matrix.mul_assoc, p.ortho, Matrix.one_mul,
    Matrix.mul_assoc, p.ortho, Matrix.mul_one]

theorem world_from_rays (p : Pose) (a : Tilt) {d w : ℝ} (hd : 0 < d) (hw : 0 < w)
    {S : Cov3} (hs : S.PosDef) (y : V3) :
    carry p.axes (fromRays a d (capture p a d w S y)) = S := by
  rw [from_rays p a hd hw hs, world_local]

/-- Matched readings force equal world covariances even at two different
registered centres and two different positive extinction weights. -/
theorem equal_scans (p : Pose) (a : Tilt) {d w w' : ℝ} (hd : 0 < d)
    (hw : 0 < w) (hw' : 0 < w') {S T : Cov3} (hs : S.PosDef) (ht : T.PosDef)
    {x y : V3} (he : capture p a d w S x = capture p a d w' T y) : S = T := by
  exact (world_from_rays p a hd hw hs x).symm.trans
    ((congrArg (fun r => carry p.axes (fromRays a d r)) he).trans
      (world_from_rays p a hd hw' ht y))

/-- The centred sampling convention discards absolute position. -/
theorem centre_invisible (p : Pose) (a : Tilt) (d w : ℝ) {S : Cov3} (hs : S.PosDef)
    (x y : V3) : capture p a d w S x = capture p a d w S y := by
  simp only [capture, sample_ideal _ d w hs]

end DARC.Optics.Signed
