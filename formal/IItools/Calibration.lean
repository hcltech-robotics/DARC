import DARCII

/-!
# DARC II regression lemmas for the calibrated measurements

These are clients of the public interface. The instrument parameters stay fixed.
A single detector gain error is inconsistent. A label swap can be perfectly
consistent, including the absolute angular readings.
-/

noncomputable section
open Matrix Real
namespace DARC.Optics.Signed.CalibrationChecks
open DARC.Optics.Symmetry

def swap (r : Reading) : Reading :=
  ⟨⟨r.rays.centre, r.rays.minus, r.rays.plus⟩, r.glints⟩

private theorem projected (a : Tilt) (M : Cov2) (s : ℝ) (S : Cov3) :
    tilted a (advanceCov M s S) =
      let B := camera 0 * a.axesᵀ * block M s
      B * S * Bᵀ := by
  dsimp only [tilted, front, advanceCov, carry]
  rw [← project]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]

private theorem tilt_flip (a : Tilt) (M : Cov2) (s : ℝ) (S : Cov3) :
    tilted a (advanceCov (-M) s S) = tilted a.opposite (advanceCov M s S) := by
  have rows : camera 0 * a.axesᵀ * block (-M) s =
      -(camera 0 * a.opposite.axesᵀ * block M s) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [camera, axes, Tilt.axes, Tilt.opposite, block, mul_apply,
        Matrix.one_apply, Fin.sum_univ_succ]
  simp only [projected, rows, transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

private theorem neg_det (M : Cov2) : (-M).det = M.det := by
  simp [det_fin_two]

/-- The equality includes both complete oblique scans, the front scan and all glints. -/
theorem swap_target (p q : Pose) (j : Rig) (k : SpecMeter) (y : V3) (w : ℝ)
    {S : Cov3} (hs : S.PosDef) (P : Cov2) {M : Cov2} (hm : 0 < M.det)
    {s : ℝ} (ht : 0 < s) (h : ℝ) :
    swap (currentReading p q j k y w S P M s h) =
      currentReading p q j k y w S P (-M) s h := by
  have hn : 0 < (-M).det := (neg_det M).symm ▸ hm
  have back : j.tilt.opposite.opposite = j.tilt := by simp [Tilt.opposite]
  have same : front (advanceCov (-M) s (localCov p S)) =
      front (advanceCov M s (localCov p S)) := by
    simp only [front_advance, spread, transpose_neg, neg_mul, mul_neg, neg_neg]
  have hp := carry_pd hs (world_positive p q hm ht)
  have hp' := carry_pd hs (world_positive p q hn ht)
  simp only [swap, currentReading, j.measure_eq q w hp, j.measure_eq q w hp',
    world_components, Rig.project, Triple.map, projections,
    same, tilt_flip, back, roughness_reversal hm]

/-- For a nonzero reference column the relabelled records have a unique motion.
The relabelling is on the target only. Both calibration objects stay fixed. -/
theorem swap_unique (p q : Pose) (i j : Rig) (k : SpecMeter) (x y : V3)
    {S : Cov3} (hs : S.PosDef) (hb : mixedColumn (localCov p S) ≠ 0)
    {P M : Cov2} (hp : P.PosDef) (hm : 0 < M.det)
    {w s h : ℝ} (hw : 0 < w) (ht : 0 < s) (hh : 0 < h) :
    let r := referenceReading p i k x w S P
    let t := swap (currentReading p q j k y w S P M s h)
    (∃! g : Motion, FitsReading p q i j k x y r t g) ∧
      readMotion i j r.rays t.rays = -M ∧ -M ≠ M := by
  dsimp only
  rw [swap_target p q j k y w hs P hm ht h]
  have hn : 0 < (-M).det := (neg_det M).symm ▸ hm
  have key := signed_observability p q i j k x y hs hp hn hw ht hh
  refine ⟨key.1.mpr hb, (key.2 hb).1, ?_⟩
  intro he
  exact hb ((reversal_iff (p.rotated_pd hs) hm ht).mp (by rw [he]))

def amplified (t : Reading) : Reading :=
  ⟨t.rays, ⟨t.glints.peak, fun n =>
    let z := t.glints.pairs n
    if n = 0 then ⟨2*z.coaxial, 2*z.mirror⟩ else z⟩⟩

theorem invariant_precision (k : SpecMeter) (t : Reading) :
    finalK k (amplified t) = finalK k t := by
  unfold finalK readPrecision
  apply congrArg (angularForm k.step)
  funext n
  by_cases h : n = 0
  · simp only [amplified, h, if_true, corrected, Pair.ratio,
      mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  · simp only [amplified, if_neg h]

private theorem mirror_ne {P : Cov2} (hp : P.PosDef) (x : Vec 2) (e : Exposure) :
    (pairAt P x e).mirror ≠ 0 := by
  intro hz
  have falseEq := corrected_eq hp x e
  simp only [corrected, Pair.ratio, hz, div_zero, zero_mul, zero_div] at falseEq
  exact (Real.exp_pos _).ne' falseEq.symm

/-- Doubling the first angular pair preserves precision but fails the absolute test. -/
theorem reject_gain {i j : Rig} {k : SpecMeter} {r t : Reading}
    (v : Validated i j k r t) : ¬ Validated i j k r (amplified t) := by
  intro bad
  have e := bad.after
  rw [invariant_precision, ← v.after] at e
  have h := congrArg (fun g : Glints => (g.pairs 0).mirror) e
  change 2 * (t.glints.pairs 0).mirror = (t.glints.pairs 0).mirror at h
  have hz : (t.glints.pairs 0).mirror = 0 := by linarith
  rw [v.after] at hz
  exact mirror_ne v.last.inv (tilts k.step 0) (k.after 0) hz

def twiceDepth (x : ℝ) : ℝ := opacity (2 * attenuation x)

def twicePlus (t : Scan) : Scan :=
  ⟨t.centre, ⟨twiceDepth t.plus.centre, fun n => twiceDepth (t.plus.offsets n)⟩, t.minus⟩

theorem invariant_covariance (j : Rig) (t : Scan) :
    j.covariance (twicePlus t) = j.covariance t := by
  simp only [Rig.covariance, fromRays, twicePlus, Triple.map, readFootprint,
    twiceDepth, attenuation_eq, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

private theorem tilted_pd (a : Tilt) {S : Cov3} (hs : S.PosDef) : (tilted a S).PosDef := by
  have ha : 0 < a.axesᵀ.det := by rw [det_transpose, axes_det]; norm_num
  apply front_pd
  simpa only [carry, transpose_transpose] using carry_pd hs ha

/-- Doubling all four optical depths in one oblique detector fails reprojection. -/
theorem reject_detector {j : Rig} {t : Scan} (v : j.Valid t) :
    ¬ j.Valid (twicePlus t) := by
  intro bad
  have e := bad.2.2
  have w : j.weight (twicePlus t) = j.weight t := by
    rw [Rig.weight, invariant_covariance]
    rfl
  rw [w, invariant_covariance, v.2.2] at e
  have h := congrArg (fun g : Scan => attenuation g.plus.centre) e
  change attenuation t.plus.centre = attenuation (twiceDepth t.plus.centre) at h
  rw [twiceDepth, attenuation_eq] at h
  have pos : 0 < attenuation t.plus.centre := by
    rw [← v.2.2]
    change 0 < attenuation (opacity (peakDepth (j.weight t) (tilted j.tilt (j.covariance t))))
    rw [attenuation_eq]
    exact peak_pos v.2.1 (tilted_pd j.tilt v.1)
  linarith

/-- Neither of the two gain changes has any joint explanation. -/
theorem reject_both (p q : Pose) (x y : V3) {i j : Rig} {k : SpecMeter} {r t : Reading}
    (v : Validated i j k r t) (g : Motion) :
    ¬ FitsReading p q i j k x y r (amplified t) g ∧
    ¬ FitsReading p q i j k x y r ⟨twicePlus t.rays,t.glints⟩ g := by
  constructor
  · rintro ⟨_,_,_,e⟩
    exact reject_gain v (validated_of_coupled e)
  · rintro ⟨_,_,_,e⟩
    exact reject_detector v.spatial.2.1 (validated_of_coupled e).spatial.2.1

#print axioms swap_unique
#print axioms reject_both
end DARC.Optics.Signed.CalibrationChecks
