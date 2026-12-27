import DARCOptics.Coupling

/-!
# One anisotropic splat can determine the full metric

C is the spatial covariance in the tangent plane. K is the precision of
the projected microscopic slopes, measured in that same oriented frame.
After correcting the height scale, they transform by the same congruence.
A third symmetric form constructed from the pair supplies the missing
linear measurement. Its sign uses the orientation of the tangent plane.
-/

noncomputable section
open Matrix Real
namespace DARC.Optics

def quarter : Cov2 := !![0,1;-1,0]

def mixed (C K : Cov2) := C * quarter * K - K * quarter * C

theorem signed_area (M : Cov2) : Mᵀ * quarter * M = M.det • quarter := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quarter, mul_apply, det_fin_two, Fin.sum_univ_two] <;> ring

theorem mixed_change (M C K : Cov2) :
    mixed (spread M C) (spread M K) = M.det • spread M (mixed C K) := by
  have e (A B : Cov2) :
      spread M A * quarter * spread M B = M.det • spread M (A * quarter * B) := by
    rw [spread, spread, spread, Matrix.mul_assoc (M * A), Matrix.mul_assoc,
      ← Matrix.mul_assoc (Mᵀ * quarter), ← Matrix.mul_assoc (Mᵀ * quarter), signed_area]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  rw [mixed, e, e, mixed]
  simp only [spread, Matrix.mul_sub, Matrix.sub_mul, smul_sub]

def rowForm (C : Cov2) : V3 := ![C 0 0, 2 * C 0 1, C 1 1]
def packing (G : Cov2) : V3 := ![G 0 0, G 0 1, G 1 1]
def unpack (x : V3) : Cov2 := !![x 0,x 1;x 1,x 2]

def instrument (C K : Cov2) : VolumeGradient :=
  Matrix.of ![rowForm C, rowForm K, rowForm (mixed C K)]

def rightSide (D L : Cov2) (a : ℝ) : V3 :=
  ![D.trace, L.trace, (mixed D L).trace / a]

def metricOfPair (C K D L : Cov2) (a : ℝ) :=
  unpack ((instrument C K)⁻¹ *ᵥ rightSide D L a)

theorem trace_form (M : Cov2) {C : Cov2} (hc : C 1 0 = C 0 1) :
    rowForm C ⬝ᵥ packing (Mᵀ * M) = (spread M C).trace := by
  rw [spread, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  simp [packing, rowForm, dotProduct, Fin.sum_univ_succ, trace_fin_two,
    mul_apply, hc]
  ring

theorem mixed_symm {C K : Cov2} (hc : C 1 0 = C 0 1) (hk : K 1 0 = K 0 1) :
    mixed C K 1 0 = mixed C K 0 1 := by
  simp [mixed, quarter, mul_apply, Fin.sum_univ_two, hc, hk]
  ring

theorem pair_system {M C K : Cov2} (hm : 0 < M.det) (hc : C.PosDef) (hk : K.PosDef) :
    instrument C K *ᵥ packing (Mᵀ * M) = rightSide (spread M C) (spread M K) M.det := by
  have h1 := symmetric₂ hc
  have h2 := symmetric₂ hk
  ext i
  fin_cases i
  · exact trace_form M h1
  · exact trace_form M h2
  · change rowForm (mixed C K) ⬝ᵥ _ = (mixed _ _).trace / _
    rw [trace_form M (mixed_symm h1 h2), mixed_change, trace_smul, smul_eq_mul,
      mul_div_cancel_left₀ _ hm.ne']

theorem metric_of_pair {M C K : Cov2} (hm : 0 < M.det) (hc : C.PosDef) (hk : K.PosDef)
    (hi : (instrument C K).det ≠ 0) :
    metricOfPair C K (spread M C) (spread M K) M.det = Mᵀ * M := by
  rw [metricOfPair, ← pair_system hm hc hk, mulVec_mulVec,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hi), one_mulVec]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unpack, packing, mul_apply, Fin.sum_univ_two, mul_comm]

/-- The determinant has a signed sum-of-squares certificate. The two
brackets vanish precisely for proportional forms when C is positive. -/
theorem instrument_det {C K : Cov2} (hc : C 1 0 = C 0 1) (hk : K 1 0 = K 0 1) :
    -(C 0 0)^2 * (instrument C K).det = 2 *
      (((C 0 0)^2 * K 1 1 - 2 * C 0 0 * C 0 1 * K 0 1 +
        (2 * (C 0 1)^2 - C 0 0 * C 1 1) * K 0 0)^2 +
        4 * C.det * (C 0 0 * K 0 1 - C 0 1 * K 0 0)^2) := by
  simp [instrument, rowForm, mixed, quarter, mul_apply, Fin.sum_univ_two,
    det_fin_three, det_fin_two, hc, hk]
  ring

theorem singular_iff {C K : Cov2} (hc : C.PosDef) (hk : K.PosDef) :
    (instrument C K).det = 0 ↔ ∃ t : ℝ, 0 < t ∧ K = t • C := by
  have hp {B : Cov2} (hb : B.PosDef) : 0 < B 0 0 := by
    simpa [dotProduct, mulVec, Fin.sum_univ_two] using hb.2 ![1,0] (by simp)
  have ha := hp hc
  have he := hp hk
  have hd := hc.det_pos
  have e := instrument_det (symmetric₂ hc) (symmetric₂ hk)
  constructor
  · intro hz
    rw [hz, mul_zero, eq_comm, mul_eq_zero, or_iff_right (by norm_num : (2:ℝ) ≠ 0)] at e
    obtain ⟨hx, hy⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (by positivity)).mp e
    have h0 := sq_eq_zero_iff.mp hx
    have h1 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hy).resolve_left (by positivity))
    have h2 : C 0 0 * K 1 1 - C 1 1 * K 0 0 = 0 := by
      apply mul_left_cancel₀ ha.ne'
      linear_combination h0 + 2 * C 0 1 * h1
    refine ⟨K 0 0 / C 0 0, div_pos he ha, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [symmetric₂ hc, symmetric₂ hk] <;>
      field_simp <;> linarith
  · rintro ⟨t,_,rfl⟩
    apply mul_left_cancel₀ (neg_ne_zero.mpr (pow_ne_zero 2 ha.ne'))
    rw [e]
    simp only [smul_apply, smul_eq_mul]
    ring

end DARC.Optics
