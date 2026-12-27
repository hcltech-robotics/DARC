import DARCOptics.Rays

/-!
# Opacity changes and observation of the metric

Beer–Lambert opacity is computed from the integral, with the total extinction
of one material splat held fixed. The intensity of the source drops out of
the ratio of log transmittances. The observation is per splat, before mixing
the responses of unrelated splats.
-/

noncomputable section
open Matrix Real MeasureTheory
namespace DARC.Optics

def opacity (τ : ℝ) := 1 - exp (-τ)

def pixel (w : ℝ) (S : VolumeGradient) (i : Fin 3) (u : Vec 2) :=
  opacity (∫ t : ℝ, volumeDensity w S (ray i u t))

def peak (w : ℝ) (S : VolumeGradient) : Fin 3 → ℝ := fun i => pixel w S i 0

theorem pixel_formula (w : ℝ) {S : VolumeGradient} (h : S.PosDef) (i : Fin 3) (u : Vec 2) :
    pixel w S i u = opacity (depth w (views S i) u) := by
  rw [pixel, integrate_ray w h]

theorem peak_formula (w : ℝ) {S : VolumeGradient} (h : S.PosDef) (i : Fin 3) :
    peak w S i = opacity (peakDepth w (views S i)) := by
  simp [peak, pixel_formula w h, depth]

theorem opacity_range {τ : ℝ} (h : 0 < τ) : 0 < opacity τ ∧ opacity τ < 1 := by
  rw [opacity]
  exact ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos h)),
    sub_lt_self _ (Real.exp_pos _)⟩

theorem peak_range {w : ℝ} (hw : 0 < w) {S : VolumeGradient} (h : S.PosDef) (i : Fin 3) :
    0 < peak w S i ∧ peak w S i < 1 := by
  rw [peak_formula w h]
  apply opacity_range
  have hd := (view_pd h i).det_pos
  unfold peakDepth
  positivity

theorem log_transmission (τ : ℝ) : log (1 - opacity τ) = -τ := by
  rw [opacity, sub_sub_cancel, Real.log_exp]

/-- A single reference alpha suffices for predicting the next one. -/
theorem peak_change (w : ℝ) {S T : VolumeGradient} (hs : S.PosDef) (ht : T.PosDef)
    (i : Fin 3) :
    peak w T i = 1 - (1 - peak w S i) ^ (√(views S i).det / √(views T i).det) := by
  have hd := (view_pd hs i).det_pos
  have he := (view_pd ht i).det_pos
  rw [peak_formula w hs, peak_formula w ht, opacity, opacity, sub_sub_cancel,
    Real.rpow_def_of_pos (Real.exp_pos _) _, Real.log_exp]
  congr 2
  unfold peakDepth
  have hπ := Real.pi_pos
  field_simp

/-- Recover a deformed determinant with no estimate of the conserved weight. -/
def updatedDet (d a b : ℝ) := d * (log (1 - a) / log (1 - b))^2

theorem updatedDet_eq {w : ℝ} (hw : 0 < w) {S T : VolumeGradient} (hs : S.PosDef)
    (ht : T.PosDef) (i : Fin 3) :
    updatedDet (views S i).det (peak w S i) (peak w T i) = (views T i).det := by
  have hd := (view_pd hs i).det_pos
  have he := (view_pd ht i).det_pos
  have hπ := Real.pi_pos
  rw [updatedDet, peak_formula w hs, peak_formula w ht, log_transmission,
    log_transmission, neg_div_neg_eq, peakDepth, peakDepth, div_pow, div_pow, div_pow,
    mul_pow (2 * π), mul_pow (2 * π), Real.sq_sqrt hd.le, Real.sq_sqrt he.le]
  field_simp

/-- Optical inputs after calibration. Only the sum of the three updated traces
is needed alongside the changes in peak opacity. -/
def fromPeaks (source : Views) (a b : Fin 3 → ℝ) (traceSum v s : ℝ) : Reading :=
  let t := traceSum / 2 - v * s^2
  ⟨readout source v, ⟨t, (∑ i, updatedDet (source i).det (a i) (b i)) - v * s^2 * t⟩⟩

def Splat.measure (q : Splat) (w : ℝ) (F : ShellGradient) (s : ℝ) : Reading :=
  fromPeaks (views q.source) (peak w q.source) (peak w (q.target F s))
    (∑ i, (views (q.target F s) i).trace) q.normalVar s

theorem Splat.measure_eq (q : Splat) {w : ℝ} (hw : 0 < w) {F : ShellGradient}
    (hf : Regular F) {s : ℝ} (hs : 0 < s) : q.measure w F s = q.read F s := by
  unfold measure fromPeaks
  simp only [updatedDet_eq hw q.source_pd (q.target_pd hf hs)]
  rfl

theorem Splat.measure_matches (q : Splat) {w : ℝ} (hw : 0 < w) {F : ShellGradient}
    (hf : Regular F) {s : ℝ} (hs : 0 < s) : (q.measure w F s).matches F := by
  rw [q.measure_eq hw hf hs]
  exact q.read_matches hf s

/-- The mechanical Jacobian, all pixels, and the measured area and cost
come from the same mesh-free fit. -/
theorem splat_to_splat {N : Type} [Fintype N] (μ : DARC.Measure N)
    (X : Cloud 2 N) (Y : Cloud 3 N) (inv : InverseAt μ X) (q : Splat)
    {w s : ℝ} (hw : 0 < w) (hs : 0 < s) (hf : Regular (fit μ X Y inv.B)) :
    let F := fit μ X Y inv.B
    let A := map3 q.chart F s
    let r := q.measure w F s
    (∀ x, volumeDensity w (q.target F s) (A *ᵥ x) * A.det = volumeDensity w q.source x) ∧
    (∀ i u, pixel w (q.target F s) i u = opacity (depth w (views (q.target F s) i) u)) ∧
    areaRatioSq r.rest r.now = (gram F).det ∧ r.lo ≤ elastic 1 F ∧ elastic 1 F ≤ r.hi := by
  have h := q.measure_matches hw hf hs
  exact ⟨advected w q.source_pd (completion_positive q.chart hf hs),
    pixel_formula w (q.target_pd hf hs), Reading.area h, Reading.encloses h⟩

variable {N K : Type} [Fintype K]

/-- Tied copies must share optical depth. The product of their
transmittances is invariant at every detector position. -/
theorem split_transmission (f : Shares N K) (n : N) (w : ℝ) {S : VolumeGradient}
    (hs : S.PosDef) (i : Fin 3) (u : Vec 2) :
    ∏ k, (1 - pixel (w * f.frac n k) S i u) = 1 - pixel w S i u := by
  simp only [pixel_formula _ hs, opacity, sub_sub_cancel, ← Real.exp_sum]
  congr 1
  unfold depth peakDepth
  rw [Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum,
    f.normalized, mul_one]

theorem split_pixels [Fintype N] (μ : DARC.Measure N) (f : Shares N K)
    (X : Cloud 2 N) (Y : Cloud 3 N) (inv : InverseAt μ X) (q : Splat)
    (n : N) (w : ℝ) {s : ℝ} (hs : 0 < s) (hf : Regular (fit μ X Y inv.B))
    (i : Fin 3) (u : Vec 2) :
    let F' := fit (refineMeasure μ f) (copies K X) (copies K Y) inv.B
    ∏ k, (1 - pixel (w * f.frac n k) (q.target F' s) i u) =
      1 - pixel w (q.target (fit μ X Y inv.B) s) i u := by
  dsimp only
  rw [split_fit]
  exact split_transmission f n w (q.target_pd hf hs) i u


/-- A doubled projected area halves the log attenuation. -/
theorem double_area (w : ℝ) {S T : VolumeGradient} (hs : S.PosDef) (ht : T.PosDef)
    (i : Fin 3) (ha : √(views T i).det = 2 * √(views S i).det)
    (hp : peak w S i = 3 / 4) : peak w T i = 1 / 2 := by
  have he : peakDepth w (views S i) = 2 * peakDepth w (views T i) := by
    rw [peakDepth, peakDepth, ha]
    ring
  rw [peak_formula w hs, opacity, he, ← mul_neg, two_mul,
    Real.exp_add] at hp
  rw [peak_formula w ht, opacity]
  have h := Real.exp_pos (-peakDepth w (views T i))
  nlinarith

end DARC.Optics
