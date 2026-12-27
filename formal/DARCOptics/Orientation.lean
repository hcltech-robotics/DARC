import DARCOptics.Joint
import DARCOptics.Fibre

/-!
# Which part of motion is identified?

The spatial and angular measurements must share one oriented tangent basis.
It can be chosen by the observer. It need not track a particular material
fibre. In a non-degenerate calibration, two positive-determinant maps that
agree on both channels differ at most by simultaneous reversal of the two
tangents. One signed material direction resolves that ambiguity.
-/

noncomputable section
open Matrix Real
namespace DARC.Optics

def stretchAxis : Cov2 := !![2,0;0,1]

theorem stretchAxis_det : stretchAxis.det = 2 := by norm_num [stretchAxis, det_fin_two]

private theorem metric_stabiliser (R : Cov2) (hd : R.det = 1)
    (h : ∀ A : Cov2, 0 < A.det → (A * R)ᵀ * (A * R) = Aᵀ * A) :
    R = 1 ∨ R = -1 := by
  have hi := h 1 (by simp)
  rw [Matrix.one_mul, transpose_one, Matrix.one_mul] at hi
  have hs := h stretchAxis (by rw [stretchAxis_det]; norm_num)
  have diag0 := congrArg (fun m : Cov2 => m 0 0) hi
  have diag1 := congrArg (fun m : Cov2 => m 1 1) hi
  have x := congrArg (fun m : Cov2 => m 0 0) hs
  have y := congrArg (fun m : Cov2 => m 1 1) hs
  norm_num [stretchAxis, mul_apply, vecMul, dotProduct, Fin.sum_univ_two] at diag0 diag1 x y
  have ha : R 0 0 ^ 2 = 1 := by linarith
  have hb : R 0 1 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hc : R 1 0 = 0 := sq_eq_zero_iff.mp (by linarith)
  rw [det_fin_two, hb, zero_mul, sub_zero] at hd
  rcases sq_eq_one_iff.mp ha with h0|h0
  · have h1 : R 1 1 = 1 := by rwa [h0, one_mul] at hd
    left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h0,h1,hb,hc]
  · have h1 : R 1 1 = -1 := by rw [h0] at hd; linarith
    right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h0,h1,hb,hc]

/-- Relative rotation is determined modulo a half turn. The argument
applies the metric decoder after arbitrary changes of detector coordinates. -/
theorem two_signs {C K M N : Cov2} (hc : C.PosDef) (hk : K.PosDef)
    (hi : (instrument C K).det ≠ 0) (hm : 0 < M.det) (hn : 0 < N.det)
    (hd : N.det = M.det) (hx : spread N C = spread M C) (hy : spread N K = spread M K) :
    N = M ∨ N = -M := by
  have hu := isUnit_iff_ne_zero.mpr hm.ne'
  let R := N * M⁻¹
  have hr : R.det = 1 := by
    rw [show R = _ from rfl, det_mul, hd, det_nonsing_inv, Ring.inverse_eq_inv,
      mul_inv_cancel₀ hm.ne']
  have he (A : Cov2) (ha : 0 < A.det) : (A * R)ᵀ * (A * R) = Aᵀ * A := by
    have hn' : 0 < (A * N).det := by rw [det_mul]; positivity
    have hm' : 0 < (A * M).det := by rw [det_mul]; positivity
    have eq : (A * N)ᵀ * (A * N) = (A * M)ᵀ * (A * M) := by
      rw [← metric_of_pair hn' hc hk hi, ← metric_of_pair hm' hc hk hi,
        ← spread_compose A N, ← spread_compose A N, hx, hy, det_mul, hd, det_mul,
        spread_compose, spread_compose]
    dsimp only [R]
    rw [← Matrix.mul_assoc A N, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (A * N)ᵀ,
      eq, Matrix.mul_assoc (A * M)ᵀ, ← Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc A M,
      mul_nonsing_inv M hu, Matrix.mul_one]
  have hh : R * M = N := by
    dsimp only [R]
    rw [Matrix.mul_assoc, nonsing_inv_mul M hu, Matrix.mul_one]
  rcases metric_stabiliser R hr he with h|h
  · left
    rw [← hh,h,Matrix.one_mul]
  · right
    rw [← hh,h,neg_mul,Matrix.one_mul]

/-- One labelled nonzero tangent displacement suffices to choose the sign. -/
theorem signed_tag {M N : Cov2} (hm : 0 < M.det) (h : N = M ∨ N = -M)
    {v : Vec 2} (hv : v ≠ 0) (he : N *ᵥ v = M *ᵥ v) : N = M := by
  rcases h with h|h
  · exact h
  rw [h, neg_mulVec] at he
  have hz : M *ᵥ v = 0 := by
    ext i
    have e := congrFun he i
    simp only [Pi.neg_apply] at e
    change (M *ᵥ v) i = 0
    linarith
  have hu := (isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hm.ne')
  exact (hv (mulVec_injective_of_isUnit hu (hz.trans (mulVec_zero _).symm))).elim

def captureOne (d r w f : ℝ) (C P : Cov2) (e : Fin 3 → Exposure) (M : Cov2) (h : ℝ) :=
  recordAt d r w f (spread M C) (roughness M h P) e

theorem same_observation {d r w f : ℝ} (hd : 0 < d) (hr : 0 < r) (hw : 0 < w)
    (hf : 0 < f) {C P M N : Cov2} (hc : C.PosDef) (hp : P.PosDef)
    (hi : (instrument C P⁻¹).det ≠ 0) (hm : 0 < M.det) (hn : 0 < N.det)
    {h k : ℝ} (hh : 0 < h) (hk : 0 < k) {e b : Fin 3 → Exposure}
    (hfr : ∀ i, (b i).normal / (b i).oblique = (e i).normal / (e i).oblique)
    (hx : captureOne d r w f C P b N k = captureOne d r w f C P e M h) :
    k = h ∧ (N = M ∨ N = -M) := by
  let x := recordAt d r w f C P e
  have h1 := joint_recovery hd hr hw hf hc hp hm hi hh e e (fun _ => rfl)
  have h2 := joint_recovery hd hr hw hf hc hp hn hi hk e b hfr
  unfold captureOne at hx
  rw [hx] at h2
  have ha := h2.1.symm.trans h1.1
  have hs := h2.2.1.symm.trans h1.2.1
  have he := congrArg (readSpatial d) hx
  rw [spatial_eq hd hw _ _ (spread_pd hn hc), spatial_eq hd hw _ _ (spread_pd hm hc)] at he
  have he' := congrArg (fun y => updatePrecision r P⁻¹ x.pairs y.pairs) hx
  change updatePrecision r P⁻¹ (measurePairs r P e)
    (measurePairs r (roughness N k P) b) = updatePrecision r P⁻¹ (measurePairs r P e)
      (measurePairs r (roughness M h P) e) at he'
  rw [update_eq hr hp (roughness_pd hn hk hp) e b hfr,
    update_eq hr hp (roughness_pd hm hh hp) e e (fun _ => rfl)] at he'
  have hy : spread N P⁻¹ = spread M P⁻¹ := by
    rw [← precision_change hn hk, ← precision_change hm hh, hs, he']
  exact ⟨by nlinarith, two_signs hc hp.inv hi hm hn ha he hy⟩

theorem half_turn_invisible (d r w f : ℝ) (C P : Cov2) (e : Fin 3 → Exposure)
    {M : Cov2} (hm : 0 < M.det) (h : ℝ) :
    captureOne d r w f C P e (-M) h = captureOne d r w f C P e M h := by
  have hi : (-M)⁻¹ = -M⁻¹ := Matrix.inv_eq_right_inv (by
    rw [neg_mul_neg, mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hm.ne')])
  simp [captureOne, spread, roughness, slopeMap, hi]

/-- If the two reference forms are proportional, each material change
preserving C also preserves the slope channel, for any height scale. -/
theorem redundant {C P M N : Cov2} (hp : P.PosDef) {t : ℝ} (ht : P⁻¹ = t • C)
    (hm : 0 < M.det) (hn : 0 < N.det) {h : ℝ} (hh : 0 < h)
    (he : spread N C = spread M C) :
    roughness N h P = roughness M h P := by
  have e : (roughness N h P)⁻¹ = (roughness M h P)⁻¹ := by
    have hh' := pow_ne_zero 2 hh.ne'
    apply smul_right_injective _ hh'
    dsimp only
    rw [precision_change hn hh, precision_change hm hh, ht]
    have es (A : Cov2) : spread A (t • C) = t • spread A C := by
      rw [spread, Matrix.mul_smul, Matrix.smul_mul, spread]
    rw [es, es, he]
  have h1 := isUnit_iff_ne_zero.mpr (roughness_pd hn hh hp).det_pos.ne'
  have h2 := isUnit_iff_ne_zero.mpr (roughness_pd hm hh hp).det_pos.ne'
  exact (nonsing_inv_nonsing_inv _ h1).symm.trans
    ((congrArg Inv.inv e).trans (nonsing_inv_nonsing_inv _ h2))

/-- A sharp *uniform* criterion. At a particular motion a singular
instrument may still determine the scalar cost. -/
def identifiesMetric (d r w f : ℝ) (C P : Cov2) (e : Fin 3 → Exposure) : Prop :=
  ∀ (M N : Cov2) (h k : ℝ), 0 < M.det → 0 < N.det → 0 < h → 0 < k →
    captureOne d r w f C P e N k = captureOne d r w f C P e M h → Nᵀ * N = Mᵀ * M

theorem identifies_iff {d r w f : ℝ} (hd : 0 < d) (hr : 0 < r) (hw : 0 < w)
    (hf : 0 < f) {C P : Cov2} (hc : C.PosDef) (hp : P.PosDef) (e : Fin 3 → Exposure) :
    identifiesMetric d r w f C P e ↔ ¬ ∃ t : ℝ, 0 < t ∧ P⁻¹ = t • C := by
  constructor
  · rintro h ⟨t,_,ht⟩
    have he := hc.det_pos
    let y := (√C.det)⁻¹
    have hu : (0:ℝ)^2 + C.det * y^2 = 1 := by
      rw [zero_pow (by decide : 2 ≠ 0), zero_add]
      dsimp only [y]
      rw [inv_pow, Real.sq_sqrt he.le, mul_inv_cancel₀ he.ne']
    let R := turn C 0 y
    have hdR : R.det = 1 := (turn_det hc 0 y).trans hu
    have hs : spread R C = C := turn_preserves hc hu
    have hR : R 0 1 ≠ 0 := by
      change y * C 0 0 ≠ 0
      have h0 : 0 < C 0 0 := by
        simpa [dotProduct, mulVec, Fin.sum_univ_two] using hc.2 ![1,0] (by simp)
      dsimp [y]
      positivity
    apply hR
    have hstab (A : Cov2) (ha : 0 < A.det) : (A * R)ᵀ * (A * R) = Aᵀ * A := by
      have har : 0 < (A * R).det := by rw [det_mul, hdR, mul_one]; exact ha
      have eq : spread (A * R) C = spread A C := by rw [← spread_compose, hs]
      apply h A (A * R) 1 1 ha har zero_lt_one zero_lt_one
      rw [captureOne, captureOne, eq, redundant hp ht ha har zero_lt_one eq]
    rcases metric_stabiliser R hdR hstab with h1|h1 <;> simp [h1]
  · intro hi M N h k hm hn hh hk hobs
    have hdet := mt (singular_iff hc hp.inv).mp hi
    rcases (same_observation hd hr hw hf hc hp hdet hm hn hh hk
      (fun _ => rfl) hobs).2 with hx|hx <;> simp [hx]

end DARC.Optics
