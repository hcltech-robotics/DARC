import DARCOptics.Camera
import DARCOptics.Specular

/-!
# Joint transport of a spatial and a specular Gaussian

The two covariances describe different quantities. They are carried by the
same patch but act on steps and slopes respectively. The height stretch of
the microrelief is h. Interpreting det M times h as the physical volume
ratio requires the additional assumption that relief follows shell thickness.
-/

noncomputable section
open Matrix Real
namespace DARC.Optics

def attenuation (α : ℝ) := -log (1 - α)
def opticalArea (a b : ℝ) := attenuation a / attenuation b

theorem attenuation_eq (τ : ℝ) : attenuation (opacity τ) = τ := by
  rw [attenuation, log_transmission, neg_neg]

theorem peak_pos {w : ℝ} (hw : 0 < w) {C : Cov2} (hc : C.PosDef) :
    0 < peakDepth w C := by
  have hd := hc.det_pos
  unfold peakDepth
  positivity

theorem depth_area {M C : Cov2} (hm : 0 < M.det) (hc : C.PosDef) (w : ℝ) :
    peakDepth w (spread M C) * M.det = peakDepth w C := by
  simpa [depth] using spread_density hm hc w 0

theorem area_of_peaks {M C : Cov2} (hm : 0 < M.det) (hc : C.PosDef) {w : ℝ} (hw : 0 < w) :
    opticalArea (opacity (peakDepth w C)) (opacity (peakDepth w (spread M C))) = M.det := by
  rw [opticalArea, attenuation_eq, attenuation_eq, ← depth_area hm hc w,
    mul_div_cancel_left₀ _ (peak_pos hw (spread_pd hm hc)).ne']

/-- The product of covariances changes by similarity and the squared
height scale. This holds for independently calibrated anisotropies. -/
theorem dual_covariance {M : Cov2} (hm : 0 < M.det) (h : ℝ) (C P : Cov2) :
    spread M C * roughness M h P = h^2 • (M * (C * P) * M⁻¹) := by
  rw [roughness, spread, spread, slopeMap, transpose_smul, transpose_transpose,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul, ← sq,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (M * C), ← transpose_mul,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hm.ne'), transpose_one, Matrix.mul_one,
    Matrix.mul_assoc M C]

/-- At normal incidence, the cube of peak optical depth times the specular
BRDF times the squared volume ratio is invariant for attached microrelief.
The extinction budget w, baseline roughness P and Fresnel value f cancel. -/
theorem cubic_invariant {M C P : Cov2} (hm : 0 < M.det) (hc : C.PosDef)
    (hp : P.PosDef) {h : ℝ} (hh : 0 < h) (w f : ℝ) :
    let a := opacity (peakDepth w C)
    let b := opacity (peakDepth w (spread M C))
    normalReturn (roughness M h P) f * attenuation b ^ 3 * (M.det * h)^2 =
      normalReturn P f * attenuation a ^ 3 := by
  dsimp only
  rw [attenuation_eq, attenuation_eq, normal_change hm hh hp, ← depth_area hm hc w]
  field_simp

theorem normal_from_opacity {M C P : Cov2} (hm : 0 < M.det) (hc : C.PosDef)
    (hp : P.PosDef) {h w : ℝ} (hh : 0 < h) (hw : 0 < w) (f : ℝ) :
    normalReturn (roughness M h P) f =
      normalReturn P f *
        opticalArea (opacity (peakDepth w C)) (opacity (peakDepth w (spread M C))) ^ 3 /
        (M.det * h)^2 := by
  rw [normal_change hm hh hp, area_of_peaks hm hc hw]
  field_simp

/-- The optical and specular measurements also determine how much the
microrelief scaled, even if it did not follow the bulk shell thickness. -/
theorem height_from_signals {M C P : Cov2} (hm : 0 < M.det) (hc : C.PosDef)
    (hp : P.PosDef) {h w f : ℝ} (hh : 0 < h) (hw : 0 < w) (hf : 0 < f) :
    opticalArea (opacity (peakDepth w C)) (opacity (peakDepth w (spread M C))) *
      normalReturn P f / normalReturn (roughness M h P) f = h^2 := by
  have hn := normal_pos hp hf
  rw [normal_change hm hh hp, area_of_peaks hm hc hw]
  field_simp

theorem area_from_rays (q : Splat) {w s : ℝ} (hw : 0 < w) {F : ShellGradient}
    (hf : Regular F) (hs : 0 < s) :
    opticalArea (opacity (peakDepth w q.tangent)) (facePeak q w F s) = area F := by
  rw [face_peak_eq q w hf hs]
  have hm : 0 < (planar F).det := (planar_det hf).symm ▸ area_pos hf
  exact (area_of_peaks hm q.tangent_pd hw).trans (planar_det hf)

/-- A material counterexample. Even at identical motion, initial optics and
final extinction, two height laws can predict opposite changes in gloss. -/
theorem height_matters {M P : Cov2} (hm : M.det = 2) (hp : P.PosDef)
    {f : ℝ} (hf : 0 < f) :
    normalReturn (roughness M 2 P) f < normalReturn P f ∧
    normalReturn P f < normalReturn (roughness M (1/2) P) f := by
  have hn := normal_pos hp hf
  rw [double_area_gloss hm hp, normal_change (by linarith : 0 < M.det) (by norm_num) hp, hm]
  constructor <;> linarith

end DARC.Optics
