import DARCOptics.Tangent

/-!
# Parallel rays in a posed camera

A pose carries an orthonormal camera frame in world coordinates. Detector
positions are in length units. This also covers a normal-tracking camera
attached to the moving tangent frame of one isolated splat.
-/

noncomputable section
open Matrix Real MeasureTheory
namespace DARC.Optics

structure Pose where
  axes : VolumeGradient
  origin : V3
  ortho : axesᵀ * axes = 1
  oriented : axes.det = 1

namespace Pose

variable (c : Pose)

def coords (x : V3) := c.axesᵀ *ᵥ (x - c.origin)
def screen (x : V3) := camera 0 *ᵥ c.coords x
def footprint (S : VolumeGradient) := views (c.axesᵀ * S * c.axes) 0
def line (p : Vec 2) (t : ℝ) := c.origin + c.axes *ᵥ ray 0 p t
def alpha (w : ℝ) (S : VolumeGradient) (y : V3) (p : Vec 2) :=
  opacity (∫ t : ℝ, volumeDensity w S (c.line p t - y))

theorem rotated_pd {S : VolumeGradient} (hs : S.PosDef) : (c.axesᵀ * S * c.axes).PosDef := by
  have hu : IsUnit c.axesᵀ := by
    rw [isUnit_iff_isUnit_det, det_transpose, c.oriented]
    exact isUnit_one
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
    hs.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit hu)

theorem footprint_pd {S : VolumeGradient} (hs : S.PosDef) : (c.footprint S).PosDef :=
  view_pd (c.rotated_pd hs) 0

theorem line_offset (p : Vec 2) (t : ℝ) (y : V3) :
    c.axesᵀ *ᵥ (c.line p t - y) =
      ray 0 (p - c.screen y) (t - c.coords y (omitted 0)) := by
  have he : c.axesᵀ *ᵥ (c.line p t - y) = ray 0 p t - c.coords y := by
    rw [line, mulVec_sub, mulVec_add, mulVec_mulVec, c.ortho, one_mulVec, coords, mulVec_sub]
    abel
  rw [he, screen]
  have e := ray_rebuild 0 (c.coords y)
  rw [ray] at e
  rw [ray, ray, mulVec_sub, sub_smul]
  nth_rw 1 [← e]
  abel

theorem alpha_eq (w : ℝ) {S : VolumeGradient} (hs : S.PosDef) (y : V3) (p : Vec 2) :
    c.alpha w S y p = opacity (depth w (c.footprint S) (p - c.screen y)) := by
  have hr : 0 < c.axesᵀ.det := by rw [det_transpose, c.oriented]; norm_num
  have e (t : ℝ) : volumeDensity w S (c.line p t - y) =
      volumeDensity w (c.axesᵀ * S * c.axes)
        (ray 0 (p - c.screen y) (t - c.coords y (omitted 0))) := by
    rw [← advected w hs hr (c.line p t - y), c.line_offset, det_transpose,
      c.oriented, mul_one, transpose_transpose]
  simp only [alpha, e]
  rw [integral_sub_right_eq_self
    (fun t : ℝ => volumeDensity w (c.axesᵀ * S * c.axes) (ray 0 (p - c.screen y) t))
    (c.coords y (omitted 0)), integrate_ray w (c.rotated_pd hs)]
  rfl

theorem peak_eq (w : ℝ) {S : VolumeGradient} (hs : S.PosDef) (y : V3) :
    c.alpha w S y (c.screen y) = opacity (peakDepth w (c.footprint S)) := by
  simp [c.alpha_eq w hs, depth]

end Pose

/-- One tagged old alpha and the two footprints suffice for arbitrary
old and new detector positions. No estimate of the extinction weight. -/
def transfer (a : ℝ) (C D : Cov2) (u v : Vec 2) :=
  1 - (1 - a) ^ (depth 1 D v / depth 1 C u)

theorem camera_transfer (c d : Pose) (w : ℝ) {S T : VolumeGradient}
    (hs : S.PosDef) (ht : T.PosDef) (x y : V3) (p q : Vec 2) :
    d.alpha w T y q = transfer (c.alpha w S x p) (c.footprint S) (d.footprint T)
      (p - c.screen x) (q - d.screen y) := by
  have hπ := Real.pi_pos
  have he := (c.footprint_pd hs).det_pos
  have hd := (d.footprint_pd ht).det_pos
  rw [transfer, c.alpha_eq w hs, d.alpha_eq w ht, opacity, opacity, sub_sub_cancel,
    Real.rpow_def_of_pos (exp_pos _) _, Real.log_exp]
  congr 2
  unfold depth peakDepth
  field_simp

def facing {F : ShellGradient} (hf : Regular F) (y : V3) : Pose :=
  ⟨basis F, y, basis_ortho hf, basis_det hf⟩

theorem face_view (B : Cov2) (v : ℝ) : views (block B v) 0 = B := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The normal-tracking ray through the centre of a material splat. -/
def facePeak (q : Splat) (w : ℝ) (F : ShellGradient) (s : ℝ) :=
  peak w ((basis F)ᵀ * q.target F s * basis F) 0

theorem face_peak_ray (q : Splat) (w : ℝ) {F : ShellGradient} (hf : Regular F)
    {s : ℝ} (hs : 0 < s) (y o : V3) :
    facePeak q w F s =
      (facing hf o).alpha w (q.target F s) y ((facing hf o).screen y) := by
  have hp : ((basis F)ᵀ * q.target F s * basis F).PosDef :=
    (facing hf o).rotated_pd (q.target_pd hf hs)
  rw [facePeak, peak_formula w hp,
    Pose.peak_eq _ _ (q.target_pd hf hs)]
  rfl

theorem face_peak_eq (q : Splat) (w : ℝ) {F : ShellGradient} (hf : Regular F)
    {s : ℝ} (hs : 0 < s) :
    facePeak q w F s =
      opacity (peakDepth w (planar F * q.tangent * (planar F)ᵀ)) := by
  have hp : ((basis F)ᵀ * q.target F s * basis F).PosDef :=
    (facing hf 0).rotated_pd (q.target_pd hf hs)
  rw [facePeak, peak_formula w hp, facing_covariance q hf, face_view]

end DARC.Optics
