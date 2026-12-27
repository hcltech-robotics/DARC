import DARCOptics.Bounds

/-!
# Which strains produce exactly the same 3D Gaussian?

A determinant-one change of material coordinates preserving B leaves the
entire transported covariance unchanged. We construct the full interval of
traces on this orbit. Neither an eigensolver nor a genericity hypothesis on
the two principal variances is needed.
-/

noncomputable section
open Matrix
namespace DARC.Optics

/-- A rotation in coordinates adapted to B. The unit condition is
`x² + det B · y² = 1`. -/
def turn (B : Cov2) (x y : ℝ) : Cov2 :=
  !![x - y * B 0 1, y * B 0 0; -y * B 1 1, x + y * B 0 1]

theorem turn_det {B : Cov2} (hb : B.PosDef) (x y : ℝ) :
    (turn B x y).det = x^2 + B.det * y^2 := by
  simp [det_fin_two, turn, symmetric₂ hb]
  ring

theorem turn_preserves {B : Cov2} (hb : B.PosDef) {x y : ℝ} (hu : x^2 + B.det * y^2 = 1) :
    turn B x y * B * (turn B x y)ᵀ = B := by
  have h : turn B x y * B * (turn B x y)ᵀ = (x^2 + B.det * y^2) • B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [turn, mul_apply, vecMul, dotProduct, Fin.sum_univ_two, det_fin_two, symmetric₂ hb] <;> ring
  rw [h, hu, one_smul]

theorem same_cross (F : ShellGradient) {R : Cov2} (h : R.det = 1) :
    (F * R).col 0 ⨯₃ (F * R).col 1 = F.col 0 ⨯₃ F.col 1 := by
  have he : (F * R).col 0 ⨯₃ (F * R).col 1 = R.det • (F.col 0 ⨯₃ F.col 1) := by
    ext i
    fin_cases i <;>
      simp [cross_apply, col, mul_apply, Fin.sum_univ_two, det_fin_two] <;> ring
  rw [he, h, one_smul]

theorem turn_regular {F : ShellGradient} (hf : Regular F) {R : Cov2} (h : R.det = 1) :
    Regular (F * R) := by
  apply crossProduct_ne_zero_iff_linearIndependent.mp
  rw [same_cross F h]
  exact crossProduct_ne_zero_iff_linearIndependent.mpr hf

theorem frame_turn (F : ShellGradient) (s : ℝ) {R : Cov2} (h : R.det = 1) :
    frame (F * R) s = frame F s * block R 1 := by
  have he : director ((F * R).col 0) ((F * R).col 1) = director (F.col 0) (F.col 1) := by
    rw [director, same_cross F h, director]
  ext i j
  fin_cases j <;> simp [frame, he, triad, block, mul_apply, Fin.sum_univ_succ, Matrix.col_apply]

theorem same_target (T : Chart) (B : Cov2) (v : ℝ) (F : ShellGradient) (s : ℝ)
    {R : Cov2} (hd : R.det = 1) (hp : R * B * Rᵀ = B) :
    transported T B v (F * R) s = transported T B v F s := by
  have ht : (block R 1)ᵀ = block Rᵀ 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [transported_frame, transported_frame, frame_turn F s hd,
    transpose_mul, ht, Matrix.mul_assoc (frame F s), ← Matrix.mul_assoc,
    Matrix.mul_assoc (frame F s), block_mul, block_mul, hp, one_mul, mul_one]

def skew (B G : Cov2) := (B * G - G * B) 0 1

theorem turn_trace {B : Cov2} (hb : B.PosDef) {G : Cov2} (hg : G 1 0 = G 0 1)
    (x y : ℝ) :
    ((turn B x y)ᵀ * G * turn B x y).trace =
      G.trace * (x^2 - B.det * y^2) + 2*x*y * skew B G + B.trace * (B * G).trace * y^2 := by
  simp [turn, skew, trace_fin_two, det_fin_two, mul_apply, Fin.sum_univ_two, symmetric₂ hb, hg]
  ring

theorem radius_identity {B : Cov2} (hb : B.PosDef) {G : Cov2} (hg : G 1 0 = G 0 1) :
    (G.trace - midpoint (stats B) (stats (B * G)))^2 + (skew B G)^2 / B.det =
      (radius (stats B) (stats (B * G)))^2 := by
  have hd := hb.det_pos
  have he := gap_identity (symmetric₂ hb) hg
  have hpos : 0 ≤ (stats B).disc * (stats (B * G)).disc := by
    rw [sub_eq_iff_eq_add.mp he]
    positivity
  unfold midpoint radius skew
  simp only [div_pow, Real.sq_sqrt hpos]
  rw [sub_eq_iff_eq_add.mp he]
  dsimp only [stats]
  field_simp
  ring


/-- A prescribed linear reading of a point on an ellipse. -/
private theorem ellipse {a b d r z : ℝ} (hd : 0 < d) (h : a^2 + b^2 / d = r^2)
    (hz : |z| ≤ r) : ∃ X Y : ℝ, X^2 + d * Y^2 = 1 ∧ a*X + b*Y = z := by
  by_cases hr : r = 0
  · rw [hr] at hz h
    have hz' := abs_nonpos_iff.mp hz
    have ha : a = 0 := by nlinarith [div_nonneg (sq_nonneg b) hd.le]
    exact ⟨1,0,by ring, by simp [ha, hz']⟩
  let t := Real.sqrt ((r^2 - z^2) / d)
  have ht : d * t^2 = r^2 - z^2 := by
    have hp := sub_nonneg.mpr (sq_le_sq' (abs_le.mp hz).1 (abs_le.mp hz).2)
    rw [show t = _ from rfl, Real.sq_sqrt (div_nonneg hp hd.le), mul_div_cancel₀ _ hd.ne']
  refine ⟨(a*z - b*t)/r^2, (b*z/d + a*t)/r^2, ?_, ?_⟩
  · calc
      _ = (a^2 + b^2/d) * (z^2 + d*t^2) / (r^2)^2 := by field_simp; ring
      _ = 1 := by rw [h, ht, add_sub_cancel, ← sq, div_self (by positivity)]
  · calc
      _ = (a^2 + b^2/d) * z / r^2 := by ring
      _ = z := by rw [h, mul_div_cancel_left₀ _ (by positivity)]

/-- Lift a rotation on the ellipse of traceless symmetric forms to its half angle. -/
theorem half_turn {X Y d : ℝ} (hd : 0 < d) (hu : X^2 + d * Y^2 = 1) :
    ∃ x y : ℝ, x^2 + d*y^2 = 1 ∧ x^2 - d*y^2 = X ∧ 2*x*y = Y := by
  have hn : -1 ≤ X := by nlinarith [mul_nonneg hd.le (sq_nonneg Y)]
  rcases hn.eq_or_lt with h | h
  · have hy : Y = 0 := by
      rw [← h] at hu
      by_contra hne
      nlinarith [mul_pos hd (sq_pos_of_ne_zero hne)]
    have he : d * (Real.sqrt (1 / d))^2 = 1 := by
      rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hd.ne']
    exact ⟨0, Real.sqrt (1 / d), by rw [he]; norm_num, by rw [he, ← h]; norm_num, by simp [hy]⟩
  let x := Real.sqrt ((1 + X) / 2)
  have hx : 0 < x := Real.sqrt_pos.mpr (by linarith)
  have hs : x^2 = (1+X)/2 := Real.sq_sqrt (by linarith)
  have hy : d * (Y / (2*x))^2 = (1-X)/2 := by
    rw [div_pow, mul_pow, hs]
    have hx' : 0 < 1 + X := by linarith
    field_simp
    nlinarith
  refine ⟨x, Y / (2*x), ?_, ?_, ?_⟩
  · linarith
  · linarith
  · rw [mul_div_cancel₀ _ (by positivity)]

/-- Every admissible trace can be realised without changing the transported
splat, even if the full 3D covariance is known. -/
theorem realise_trace {B : Cov2} (hb : B.PosDef) {F : ShellGradient} (hf : Regular F)
    {t : ℝ} (ht : |t - midpoint (stats B) (stats (B * gram F))| ≤
      radius (stats B) (stats (B * gram F))) :
    ∃ H : ShellGradient, Regular H ∧ (gram H).trace = t ∧
      ∀ T v s, transported T B v H s = transported T B v F s := by
  let m := midpoint (stats B) (stats (B * gram F))
  obtain ⟨X,Y,hu,he⟩ := ellipse hb.det_pos (radius_identity hb (gram_symm F)) ht
  obtain ⟨x,y,hxy,hx,hy⟩ := half_turn hb.det_pos hu
  have hd : (turn B x y).det = 1 := (turn_det hb x y).trans hxy
  refine ⟨F * turn B x y, turn_regular hf hd, ?_,
    fun T v s => same_target T B v F s hd (turn_preserves hb hxy)⟩
  change ((F * turn B x y)ᵀ * (F * turn B x y)).trace = t
  rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ Fᵀ F,
    show Fᵀ * F = gram F from rfl, turn_trace hb (gram_symm F)]
  have hm : B.trace * (B * gram F).trace = 2 * B.det * m := by
    exact (mul_div_cancel₀ _ (mul_pos (by norm_num) hb.det_pos).ne').symm
  rw [hm, hx, hy]
  change ((gram F).trace - m) * X + skew B (gram F) * Y = t - m at he
  have hX : X + 2 * B.det * y^2 = 1 := by linarith
  linear_combination he + m * hX


private theorem realise_square {m r a e : ℝ} (hr : 0 ≤ r)
    (hl : (max 0 (|m-1|-r))^2 + 1 - 2*a ≤ e)
    (hu : e ≤ (|m-1|+r)^2 + 1 - 2*a) :
    ∃ t, |t-m| ≤ r ∧ (t-1)^2 + 1 - 2*a = e := by
  have he : 0 ≤ e - 1 + 2*a := by linarith [sq_nonneg (max 0 (|m-1|-r))]
  let d := Real.sqrt (e - 1 + 2*a)
  have hd : d^2 = e - 1 + 2*a := Real.sq_sqrt he
  have hn : 0 ≤ d := Real.sqrt_nonneg _
  have h₁ : |m-1| - r ≤ d :=
    (le_max_right _ _).trans ((sq_le_sq₀ (le_max_left _ _) hn).mp (by linarith))
  have h₂ : d ≤ |m-1| + r := (sq_le_sq₀ hn (add_nonneg (abs_nonneg _) hr)).mp (by linarith)
  rcases le_total 1 m with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at h₁ h₂
    exact ⟨1+d, abs_le.mpr ⟨by linarith, by linarith⟩, by nlinarith⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at h₁ h₂
    exact ⟨1-d, abs_le.mpr ⟨by linarith, by linarith⟩, by nlinarith⟩

theorem same_stats (T : Chart) (B : Cov2) (v s : ℝ) {F H : ShellGradient}
    (hf : Regular F) (hh : Regular H)
    (he : transported T B v H s = transported T B v F s) :
    stats (B * gram H) = stats (B * gram F) := by
  rw [← read_transport T B v hh s, ← read_transport T B v hf s, he]

/-- Exact identification set for a single splat. Holding the full 3D
covariance fixed, *every* cost in the interval is possible. -/
theorem sharp_interval (T : Chart) {B : Cov2} (hb : B.PosDef) (v s : ℝ)
    {F : ShellGradient} (hf : Regular F) (e : ℝ) :
    (∃ H : ShellGradient, Regular H ∧ transported T B v H s = transported T B v F s ∧
      elastic 1 H = e) ↔
    lower (stats B) (stats (B * gram F)) ≤ e ∧ e ≤ upper (stats B) (stats (B * gram F)) := by
  constructor
  · rintro ⟨H,hh,he,rfl⟩
    rw [← same_stats T B v s hf hh he]
    exact energy_interval hb H
  · rintro ⟨hl,hu⟩
    have hr : 0 ≤ radius (stats B) (stats (B * gram F)) :=
      div_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) hb.det_pos.le)
    obtain ⟨t,ht,he⟩ := realise_square hr (le_of_max_le_right hl) hu
    obtain ⟨H,hh,htr,htarget⟩ := realise_trace hb hf ht
    refine ⟨H,hh,htarget T v s,?_⟩
    rw [strain_identity, htr, ← ratio_exact hb, same_stats T B v s hf hh (htarget T v s)]
    exact he

/-- The energy is identifiable from the transported covariance exactly when
at least one of the reference or current tangent spectra is repeated. -/
theorem identifiable_iff (T : Chart) {B : Cov2} (hb : B.PosDef) (v s : ℝ)
    {F : ShellGradient} (hf : Regular F) :
    (∀ H : ShellGradient, Regular H → transported T B v H s = transported T B v F s →
      elastic 1 H = elastic 1 F) ↔
    (stats B).disc = 0 ∨ (stats (B * gram F)).disc = 0 := by
  constructor
  · intro h
    let m := midpoint (stats B) (stats (B * gram F))
    let r := radius (stats B) (stats (B * gram F))
    have hr : 0 ≤ r := div_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) hb.det_pos.le)
    have hu : ∀ t, |t-m| ≤ r → (t-1)^2 = ((gram F).trace - 1)^2 := by
      intro t ht
      obtain ⟨H,hh,htr,htarget⟩ := realise_trace hb hf ht
      have he := h H hh (htarget T v s)
      rw [strain_identity, strain_identity, htr, ← ratio_exact hb,
        same_stats T B v s hf hh (htarget T v s), ratio_exact hb] at he
      linarith
    have h₁ := hu m (by simpa using hr)
    have h₂ := hu (m + r) (by simp [abs_of_nonneg hr])
    have h₃ := hu (m - r) (by simp [abs_of_nonneg hr])
    have hz : r = 0 := by nlinarith
    have hd : 0 < 2 * (stats B).det := mul_pos (by norm_num) hb.det_pos
    have he := gap_identity (symmetric₂ hb) (gram_symm F)
    have hp : 0 ≤ (stats B).disc * (stats (B * gram F)).disc := by
      rw [sub_eq_iff_eq_add.mp he]
      have := hb.det_pos
      positivity
    apply mul_eq_zero.mp
    rw [← Real.sq_sqrt hp, (div_eq_zero_iff.mp hz).resolve_right hd.ne']
    norm_num
  · intro h H hh he
    have hstat := same_stats T B v s hf hh he
    rw [← (exact_of_round hb F h).1, ← hstat]
    apply Eq.symm
    exact (exact_of_round hb H (by rwa [hstat])).1

end DARC.Optics
