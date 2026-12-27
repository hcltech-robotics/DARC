import DARCOptics.Orientation

/-!
# When can one motion explain both observed forms?

Two changes can each give the right area factor and still be mutually
inconsistent. An additional mixed determinant checks the remaining
condition. Sufficiency follows by whitening the spatial form and matching
the two traceless parts by an oriented rotation.
-/

noncomputable section
open Matrix Real
namespace DARC.Optics.Joint

def fits (C K D L : Cov2) (a : ℝ) (M : Cov2) : Prop :=
  M.det = a ∧ spread M C = D ∧ spread M K = L

def checks (C K D L : Cov2) (a : ℝ) : Prop :=
  D.det = a^2*C.det ∧ L.det = a^2*K.det ∧ (D+L).det = a^2*(C+K).det

theorem determinant (M C : Cov2) : (spread M C).det = M.det^2 * C.det := by
  rw [spread, det_mul, det_mul, det_transpose]
  ring

private theorem together (M C K : Cov2) :
    spread M (C+K) = spread M C + spread M K := by
  simp only [spread, Matrix.mul_add, Matrix.add_mul]

theorem checks_of_fit {C K D L M : Cov2} {a : ℝ} (h : fits C K D L a M) :
    checks C K D L a := by
  obtain ⟨rfl,rfl,rfl⟩ := h
  exact ⟨determinant M C,determinant M K,by rw [← together, determinant]⟩

private theorem cholesky {C : Cov2} (hc : C.PosDef) :
    ∃ A : Cov2, 0 < A.det ∧ spread A 1 = C := by
  have h0 : 0 < C 0 0 := by
    simpa [dotProduct, mulVec, Fin.sum_univ_two] using hc.2 ![1,0] (by simp)
  have h1 := hc.det_pos
  let x := √(C 0 0)
  let y := C 0 1 / x
  let z := √(C.det / C 0 0)
  have hx : 0 < x := Real.sqrt_pos.mpr h0
  have hz : 0 < z := Real.sqrt_pos.mpr (div_pos h1 h0)
  have hx' : x*x = C 0 0 := Real.mul_self_sqrt h0.le
  have hy : x*y = C 0 1 := mul_div_cancel₀ _ hx.ne'
  have hxy : y*x = C 0 1 := (mul_comm _ _).trans hy
  have h2 : y*y + z*z = C 1 1 := by
    have hz' : z*z = C.det / C 0 0 := Real.mul_self_sqrt (by positivity)
    rw [hz', ← sq, show y = _ from rfl, div_pow, sq x, hx', det_fin_two, symmetric₂ hc]
    field_simp
    ring
  refine ⟨!![x,0;y,z], by simpa [det_fin_two] using mul_pos hx hz, ?_⟩
  rw [spread, Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mul_apply, Fin.sum_univ_two, hx', hy, hxy, h2, symmetric₂ hc]

private theorem unit_rotation {p q r s : ℝ} (he : p^2+q^2 = r^2+s^2) :
    ∃ x y : ℝ, x^2+y^2 = 1 ∧ (x^2-y^2)*p + 2*x*y*q = r ∧
      (x^2-y^2)*q - 2*x*y*p = s := by
  by_cases h : p^2+q^2 = 0
  · have hp : p = 0 := by nlinarith [sq_nonneg q]
    have hq : q = 0 := by nlinarith [sq_nonneg p]
    have hr : r = 0 := by nlinarith [sq_nonneg s]
    have hs : s = 0 := by nlinarith [sq_nonneg r]
    exact ⟨1,0,by norm_num,by simp [hp,hr],by simp [hq,hs]⟩
  let X := (p*r+q*s)/(p^2+q^2)
  let Y := (q*r-p*s)/(p^2+q^2)
  have hu : X^2+1*Y^2 = 1 := by
    dsimp only [X,Y]
    field_simp
    linear_combination -(p^2+q^2)*he
  obtain ⟨x,y,ha,hb,hc⟩ := half_turn one_pos hu
  rw [one_mul] at ha hb
  refine ⟨x,y,ha,?_,?_⟩
  · rw [hb,hc]
    dsimp only [X,Y]
    field_simp
    ring
  · rw [hb,hc]
    dsimp only [X,Y]
    field_simp
    ring

private theorem rotated {U V : Cov2} (hu : U.PosDef) (hv : V.PosDef)
    (he : U.det = V.det) (ht : U.trace = V.trace) :
    ∃ R : Cov2, R.det = 1 ∧ spread R 1 = 1 ∧ spread R U = V := by
  have hg : (U 0 0 - U 1 1)^2 + (2*U 0 1)^2 = (V 0 0 - V 1 1)^2 + (2*V 0 1)^2 := by
    simp only [det_fin_two, symmetric₂ hu, symmetric₂ hv] at he
    rw [trace_fin_two, trace_fin_two] at ht
    linear_combination (U 0 0+U 1 1+V 0 0+V 1 1)*ht - 4*he
  obtain ⟨x,y,h0,h1,h2⟩ := unit_rotation hg
  refine ⟨!![x,y;-y,x], by simp [det_fin_two]; linarith, ?_, ?_⟩
  · rw [spread, Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two] <;> linarith
  · rw [trace_fin_two, trace_fin_two] at ht
    have hm : (x^2+y^2)*(U 0 0+U 1 1) = V 0 0 + V 1 1 := by rw [h0,one_mul,ht]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [spread, mul_apply, vecMul, dotProduct, Fin.sum_univ_two, symmetric₂ hu, symmetric₂ hv]
      <;> linarith

private theorem whiten {A K : Cov2} (ha : 0 < A.det) (hk : K.PosDef) :
    ∃ U : Cov2, U.PosDef ∧ spread A U = K := by
  refine ⟨spread A⁻¹ K, spread_pd (by rw [det_nonsing_inv, Ring.inverse_eq_inv]; positivity) hk, ?_⟩
  rw [spread_compose, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha.ne')]
  simp [spread]

private theorem plus_one (U : Cov2) : (1+U).det = 1+U.trace+U.det := by
  simp [det_fin_two, trace_fin_two]
  ring

/-- All three tests together are necessary and sufficient for the
calibrated forms to have a common orientation-preserving explanation. -/
theorem compatible_iff {C K D L : Cov2} (hc : C.PosDef) (hk : K.PosDef)
    (hd : D.PosDef) (hl : L.PosDef) {a : ℝ} (ha : 0 < a) :
    (∃ M, fits C K D L a M) ↔ checks C K D L a := by
  refine ⟨fun ⟨_,h⟩ => checks_of_fit h, ?_⟩
  obtain ⟨A,hA,rfl⟩ := cholesky hc
  obtain ⟨B,hB,rfl⟩ := cholesky hd
  obtain ⟨U,hU,rfl⟩ := whiten hA hk
  obtain ⟨V,hV,rfl⟩ := whiten hB hl
  rintro ⟨h1,h2,h3⟩
  simp only [← together, determinant, det_one, mul_one, plus_one] at h1 h2 h3
  have he : B.det = a*A.det := by
    apply (sq_eq_sq₀ hB.le (by positivity : 0 ≤ a*A.det)).mp
    rw [mul_pow,h1]
  have hdet : U.det = V.det := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hB.ne')
    rw [h2,h1,mul_assoc]
  have htr : U.trace = V.trace := by
    rw [hdet, ← mul_assoc, ← h1] at h3
    exact add_left_cancel (add_right_cancel (mul_left_cancel₀ (pow_ne_zero 2 hB.ne') h3.symm))
  obtain ⟨R,hr,ho,hv⟩ := rotated hU hV hdet htr
  have hM : (B*R*A⁻¹)*A = B*R := by
    rw [mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA.ne'), mul_one]
  refine ⟨B*R*A⁻¹,?_,?_,?_⟩
  · rw [det_mul, det_mul, det_nonsing_inv, Ring.inverse_eq_inv, he, hr, mul_one,
      mul_assoc, mul_inv_cancel₀ hA.ne', mul_one]
  · rw [spread_compose,hM,← spread_compose,ho]
  · rw [spread_compose,hM,← spread_compose,hv]

/-- A compatible independent pair has exactly two solutions. -/
theorem two_maps {C K D L : Cov2} (hc : C.PosDef) (hk : K.PosDef)
    (hd : D.PosDef) (hl : L.PosDef) {a : ℝ} (ha : 0 < a)
    (hi : (instrument C K).det ≠ 0) (h : checks C K D L a) :
    ∃ M, M ≠ -M ∧ ∀ N, fits C K D L a N ↔ N = M ∨ N = -M := by
  obtain ⟨M, m, cx, kx⟩ := (compatible_iff hc hk hd hl ha).mpr h
  have hm : 0 < M.det := m.symm ▸ ha
  refine ⟨M, ?_, fun N => ⟨?_,?_⟩⟩
  · intro he
    have hz : M = 0 := by
      ext i j
      have he' := congrArg (fun X : Cov2 => X i j) he
      simp only [neg_apply] at he'
      rw [Matrix.zero_apply]
      linarith
    simp [hz] at hm
  · rintro ⟨n,cy,ky⟩
    exact two_signs hc hk hi hm (n.symm ▸ ha) (n.trans m.symm)
      (cy.trans cx.symm) (ky.trans kx.symm)
  · rintro (rfl|rfl)
    · exact ⟨m,cx,kx⟩
    · exact ⟨by simpa [det_fin_two] using m, by simpa [spread] using cx,
        by simpa [spread] using kx⟩

/-- With proportional channels, a whole interval of distinct relative
rotation traces occurs for the very same data. -/
theorem continuum {C K D L M : Cov2} (hc : C.PosDef) {a : ℝ} (ha : 0 < a)
    (hm : fits C K D L a M) {b : ℝ} (hb : K = b • C) {x : ℝ} (hx : |x| ≤ 1) :
    ∃ N, fits C K D L a N ∧ (M⁻¹*N).trace = 2*x := by
  let y := √((1-x^2)/C.det)
  have hy : x^2 + C.det*y^2 = 1 := by
    have hs : x^2 ≤ 1 := by simpa using sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
    rw [show y = _ from rfl, Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hs) hc.det_pos.le),
      mul_div_cancel₀ _ hc.det_pos.ne']
    ring
  let R := turn C x y
  have hr : R.det = 1 := (turn_det hc x y).trans hy
  have ht : spread R C = C := turn_preserves hc hy
  have hk : spread R K = K := by
    rw [hb, spread, Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg (b • ·) ht
  have h0 : 0 < M.det := hm.1.symm ▸ ha
  refine ⟨M*R, ⟨by rw [det_mul,hr,mul_one,hm.1], ?_, ?_⟩,?_⟩
  · rw [← spread_compose,ht,hm.2.1]
  · rw [← spread_compose,hk,hm.2.2]
  · rw [← mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h0.ne'), Matrix.one_mul]
    simp [R, turn, trace_fin_two]
    ring

/-- Both marginal determinants agree with area doubling. The direction
of peak sharpening is incompatible with the direction of stretching. -/
theorem wrong_axis :
    let C : Cov2 := !![1,0;0,1/4]
    let K : Cov2 := !![16,0;0,16]
    let D : Cov2 := !![4,0;0,1/4]
    let L : Cov2 := !![16,0;0,64]
    D.det = 2^2*C.det ∧ L.det = 2^2*K.det ∧ ¬∃ M, fits C K D L 2 M := by
  dsimp only
  refine ⟨by norm_num [det_fin_two],by norm_num [det_fin_two],?_⟩
  rintro ⟨M,hm⟩
  have hh := (checks_of_fit hm).2.2
  norm_num [det_fin_two] at hh

end DARC.Optics.Joint
