import DARCOptics.Angular

/-!
# Metric and membrane cost from one spatial and angular splat

One observation has four isolated opacity samples, the single-scattering
normal-incidence BRDF and three angular pairs. The measurement frame is
orthonormal, oriented and shared across the spatial and angular channels.
The step sizes for positions and slopes are positive and independent.
-/

noncomputable section
open Matrix Real
namespace DARC.Optics

theorem precision_change {M : Cov2} (hm : 0 < M.det) {h : ℝ} (hh : 0 < h) (P : Cov2) :
    h^2 • (roughness M h P)⁻¹ = spread M P⁻¹ := by
  have he : (slopeMap M h)⁻¹ = h⁻¹ • Mᵀ := by
    apply Matrix.inv_eq_right_inv
    rw [slopeMap, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hh.ne',
      one_smul, ← transpose_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm.ne'), transpose_one]
  rw [roughness, spread, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← transpose_nonsing_inv,
    he, transpose_smul, transpose_transpose, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    smul_smul, smul_smul, show h^2 * h⁻¹ * h⁻¹ = 1 by field_simp, one_smul, spread,
    Matrix.mul_assoc]

structure Snapshot where
  centre : ℝ
  offsets : V3
  gloss : ℝ
  pairs : Fin 3 → Pair

def recordAt (d r w f : ℝ) (C P : Cov2) (e : Fin 3 → Exposure) : Snapshot :=
  ⟨opacity (peakDepth w C), fun i => opacity (depth w C (tilts d i)),
    normalReturn P f, measurePairs r P e⟩

/-- Actual parallel rays through the moving splat, tracking its normal.
s is the bulk normal stretch and h is the microscopic height scale. -/
def observeAt (q : Splat) (d r w f : ℝ) (P : Cov2) (e : Fin 3 → Exposure)
    (F : ShellGradient) (s h : ℝ) : Snapshot :=
  let S := (basis F)ᵀ * q.target F s * basis F
  let Q := roughness (planar F) h P
  ⟨facePeak q w F s, fun i => pixel w S 0 (tilts d i), normalReturn Q f, measurePairs r Q e⟩

theorem observeAt_eq (q : Splat) (d r w f : ℝ) (P : Cov2) (e : Fin 3 → Exposure)
    {F : ShellGradient} (hf : Regular F) {s : ℝ} (hs : 0 < s) (h : ℝ) :
    observeAt q d r w f P e F s h =
      recordAt d r w f (spread (planar F) q.tangent) (roughness (planar F) h P) e := by
  have hp : ((basis F)ᵀ * q.target F s * basis F).PosDef :=
    (facing hf 0).rotated_pd (q.target_pd hf hs)
  simp only [observeAt, recordAt, face_peak_eq q w hf hs, pixel_formula w hp]
  simp only [facing_covariance q hf, face_view, spread]

def readSpatial (d : ℝ) (x : Snapshot) : Cov2 :=
  (angularForm d (fun i => -2 * log (attenuation (x.offsets i) / attenuation x.centre)))⁻¹

theorem spatial_eq {d w : ℝ} (hd : 0 < d) (hw : 0 < w) (r f : ℝ) {C : Cov2}
    (hc : C.PosDef) (P : Cov2) (e : Fin 3 → Exposure) :
    readSpatial d (recordAt d r w f C P e) = C := by
  have he (p : Vec 2) : -2 * log (depth w C p / peakDepth w C) = p ⬝ᵥ C⁻¹ *ᵥ p := by
    rw [depth, mul_div_cancel_left₀ _ (peak_pos hw hc).ne', Real.log_exp]
    ring
  simp only [readSpatial, recordAt, attenuation_eq, he, angularForm_eq hd (symmetric₂ hc.inv),
    nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hc.det_pos.ne')]

def heightSq (x y : Snapshot) := opticalArea x.centre y.centre * x.gloss / y.gloss

/-- Given baseline slope precision, use changes in ratios to remove the
unknown Fresnel and masking factors. -/
def recoverJoint (d r : ℝ) (K : Cov2) (x y : Snapshot) : Cov2 :=
  let L := heightSq x y • updatePrecision r K x.pairs y.pairs
  metricOfPair (readSpatial d x) K (readSpatial d y) L (opticalArea x.centre y.centre)

def metricCost (G : Cov2) := (G.trace - 1)^2 + 1 - 2 * G.det

theorem joint_recovery {d r w f : ℝ} (hd : 0 < d) (hr : 0 < r) (hw : 0 < w)
    (hf : 0 < f) {C P M : Cov2} (hc : C.PosDef) (hp : P.PosDef) (hm : 0 < M.det)
    (hi : (instrument C P⁻¹).det ≠ 0) {h : ℝ} (hh : 0 < h) (e b : Fin 3 → Exposure)
    (hfr : ∀ i, (b i).normal / (b i).oblique = (e i).normal / (e i).oblique) :
    let x := recordAt d r w f C P e
    let y := recordAt d r w f (spread M C) (roughness M h P) b
    opticalArea x.centre y.centre = M.det ∧ heightSq x y = h^2 ∧
      recoverJoint d r P⁻¹ x y = Mᵀ * M := by
  have ha := area_of_peaks hm hc hw
  have hs := height_from_signals hm hc hp hh hw hf
  refine ⟨ha,hs,?_⟩
  simp only [recoverJoint, spatial_eq hd hw r f hc, spatial_eq hd hw r f (spread_pd hm hc)]
  simp only [heightSq, recordAt, update_eq hr hp (roughness_pd hm hh hp) e b hfr]
  rw [hs, precision_change hm hh, ha, metric_of_pair hm hc hp.inv hi]

/-- With the reference pair ratios calibrated, even the baseline slope
precision is read from the BRDF. Neither stretch is an input to the inverse. -/
theorem single_splat (q : Splat) {d r w f : ℝ} (hd : 0 < d) (hr : 0 < r)
    (hw : 0 < w) (hf : 0 < f) {P : Cov2} (hp : P.PosDef)
    (hi : (instrument q.tangent P⁻¹).det ≠ 0) {F : ShellGradient} (hg : Regular F)
    {s h : ℝ} (hs : 0 < s) (hh : 0 < h) (e b : Fin 3 → Exposure)
    (hfr : ∀ i, (b i).normal / (b i).oblique = (e i).normal / (e i).oblique) :
    let x := recordAt d r w f q.tangent P e
    let y := observeAt q d r w f P b F s h
    let K := readPrecision r x.pairs (fun i => (e i).oblique / (e i).normal)
    let G := recoverJoint d r K x y
    opticalArea x.centre y.centre = area F ∧ heightSq x y = h^2 ∧
      G = gram F ∧ metricCost G = elastic 1 F := by
  have hm : 0 < (planar F).det := (planar_det hg).symm ▸ area_pos hg
  obtain ⟨ha,hz,he⟩ := joint_recovery hd hr hw hf q.tangent_pd hp hm hi hh e b hfr
  dsimp only
  rw [observeAt_eq q d r w f P b hg hs h]
  have hk : readPrecision r (recordAt d r w f q.tangent P e).pairs
      (fun i => (e i).oblique / (e i).normal) = P⁻¹ := precision_eq hr hp e
  rw [hk, he, planar_metric hg]
  exact ⟨ha.trans (planar_det hg), hz, rfl, (strain_identity F).symm⟩

end DARC.Optics
