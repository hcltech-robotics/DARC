import DARC.Mechanics

/-!
# Reading deformation from three Gaussian footprints

Each measurement is the covariance of a single splat under a calibrated
orthographic projection. The camera axes are in common length units.
The reference covariance has an arbitrary positive definite tangent block
and an independent normal coordinate. Normal stretch is supplied by the model.
-/

noncomputable section
open Matrix
namespace DARC.Optics

abbrev Cov2 := Matrix (Fin 2) (Fin 2) ℝ
abbrev Views := Fin 3 → Cov2

/-- The xy, yz and zx cameras. -/
def axes : Fin 3 → Fin 2 → Fin 3 := ![![0,1], ![1,2], ![2,0]]

def camera (i : Fin 3) : Matrix (Fin 2) (Fin 3) ℝ :=
  (1 : VolumeGradient).submatrix (axes i) id

def views (S : VolumeGradient) : Views := fun i => S.submatrix (axes i) (axes i)

theorem project (S : VolumeGradient) (i : Fin 3) :
    camera i * S * (camera i)ᵀ = views S i := by
  ext a b
  simp [camera, views, mul_apply, Matrix.one_apply]

theorem camera_rows (i : Fin 3) : camera i * (camera i)ᵀ = 1 := by
  have hinj : Function.Injective (axes i) := by
    intro a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;> decide
  simpa [views, Matrix.submatrix_id_id, Matrix.submatrix_one _ hinj] using project 1 i

theorem view_pd {S : VolumeGradient} (h : S.PosDef) (i : Fin 3) :
    (views S i).PosDef := by
  have hinj : Function.Injective (fun v => v ᵥ* camera i) := by
    intro x y he
    have e := congrArg (fun v => v ᵥ* (camera i)ᵀ) he
    simpa only [vecMul_vecMul, camera_rows, vecMul_one] using e
  rw [← project, ← conjTranspose_eq_transpose_of_trivial (camera i)]
  exact h.mul_mul_conjTranspose_same hinj

/-- Two scalars suffice. `tr` sums the tangent variances and `det` is their product
in the principal frame. -/
@[ext] structure Stats where
  tr : ℝ
  det : ℝ

def stats (B : Cov2) : Stats := ⟨B.trace, B.det⟩

def readout (C : Views) (v : ℝ) : Stats :=
  let t := (∑ i, (C i).trace) / 2 - v
  ⟨t, (∑ i, (C i).det) - v * t⟩

theorem traces (S : VolumeGradient) : (∑ i, (views S i).trace) = 2 * S.trace := by
  simp [Fin.sum_univ_succ, views, axes, trace_fin_two, trace_fin_three]
  ring

theorem areas (S : VolumeGradient) :
    2 * (∑ i, (views S i).det) = S.trace^2 - (S * S).trace := by
  simp [Fin.sum_univ_succ, views, axes, det_fin_two, trace_fin_three, mul_apply]
  ring

private theorem cycle (A B : VolumeGradient) (v : ℝ) :
    readout (views (A * B)) v = readout (views (B * A)) v := by
  have hsq : (A * B * (A * B)).trace = (B * A * (B * A)).trace := by
    rw [Matrix.mul_assoc A B (A * B), trace_mul_comm A]
    simp only [Matrix.mul_assoc]
  have he : (∑ i, (views (A * B) i).det) = ∑ i, (views (B * A) i).det := by
    apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
    rw [areas, areas, hsq, trace_mul_comm A]
  simp only [readout, traces, he, trace_mul_comm A]

def block (B : Cov2) (v : ℝ) : VolumeGradient :=
  !![B 0 0, B 0 1, 0; B 1 0, B 1 1, 0; 0, 0, v]

theorem read_block (B : Cov2) (v : ℝ) : readout (views (block B v)) v = stats B := by
  ext <;> simp [stats, readout, Fin.sum_univ_succ, views, axes, trace_fin_two, det_fin_two,
    block] <;> ring

theorem block_mul (B G : Cov2) (v w : ℝ) :
    block B v * block G w = block (B * G) (v * w) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block, mul_apply, Fin.sum_univ_succ]

def gram (F : ShellGradient) : Cov2 := Fᵀ * F

def frame (F : ShellGradient) (s : ℝ) : VolumeGradient :=
  triad (F.col 0) (F.col 1) (s • director (F.col 0) (F.col 1))

def Regular (F : ShellGradient) : Prop := LinearIndependent ℝ ![F.col 0, F.col 1]

theorem frame_gram {F : ShellGradient} (h : Regular F) (s : ℝ) :
    (frame F s)ᵀ * frame F s = block (gram F) (s^2) := by
  obtain ⟨h₁,h₂,hn⟩ := director_properties h
  have h₃ := (dotProduct_comm _ _).trans h₁
  have h₄ := (dotProduct_comm _ _).trans h₂
  ext i j
  have e : ((frame F s)ᵀ * frame F s) i j = (frame F s).col i ⬝ᵥ (frame F s).col j := rfl
  rw [e]
  have f0 : (frame F s).col 0 = F.col 0 := rfl
  have f1 : (frame F s).col 1 = F.col 1 := rfl
  have f2 : (frame F s).col 2 = s • director (F.col 0) (F.col 1) := rfl
  fin_cases i <;> fin_cases j <;>
    simp [block, f0, f1, f2, dotProduct_smul, smul_dotProduct, h₁, h₂, h₃, h₄, hn,
      pow_two] <;> rfl

/-- Reference covariance in world coordinates. -/
def reference (T : Chart) (B : Cov2) (v : ℝ) :=
  T.basis * block B v * T.basisᵀ

def map3 (T : Chart) (F : ShellGradient) (s : ℝ) :=
  completeShell T (F.col 0) (F.col 1) s

def transported (T : Chart) (B : Cov2) (v : ℝ) (F : ShellGradient) (s : ℝ) :=
  map3 T F s * reference T B v * (map3 T F s)ᵀ

theorem read_reference (T : Chart) (B : Cov2) (v : ℝ) :
    readout (views (reference T B v)) v = stats B := by
  rw [reference, Matrix.mul_assoc, cycle, Matrix.mul_assoc, show T.basisᵀ * T.basis = 1 from
    T.ortho, Matrix.mul_one, read_block]

theorem transported_frame (T : Chart) (B : Cov2) (v : ℝ) (F : ShellGradient) (s : ℝ) :
    transported T B v F s = frame F s * block B v * (frame F s)ᵀ := by
  have e : map3 T F s * T.basis = frame F s := completion_columns T _ _ _
  rw [transported, reference, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e,
    Matrix.mul_assoc _ T.basisᵀ, ← transpose_mul, e]

/-- Recover both invariants of the weighted tangent metric from the three ellipses. -/
theorem read_transport (T : Chart) (B : Cov2) (v : ℝ) {F : ShellGradient}
    (h : Regular F) (s : ℝ) :
    readout (views (transported T B v F s)) (v * s^2) = stats (B * gram F) := by
  rw [transported_frame, Matrix.mul_assoc, cycle, Matrix.mul_assoc, frame_gram h,
    block_mul, read_block]

theorem symmetric₂ {B : Cov2} (h : B.PosDef) : B 1 0 = B 0 1 := by
  simpa only [star_trivial] using h.isHermitian.apply 0 1

theorem block_pd {B : Cov2} (hb : B.PosDef) {v : ℝ} (hv : 0 < v) : (block B v).PosDef := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [block, symmetric₂ hb]
  · intro x hx
    let y : Fin 2 → ℝ := ![x 0, x 1]
    have hq : star x ⬝ᵥ block B v *ᵥ x = star y ⬝ᵥ B *ᵥ y + v * x 2 ^ 2 := by
      simp [y, block, dotProduct, mulVec, Fin.sum_univ_succ]
      ring
    rw [hq]
    by_cases hy : y = 0
    · have hx₂ : x 2 ≠ 0 := by
        intro hz
        apply hx
        ext i
        fin_cases i
        · exact congrFun hy 0
        · exact congrFun hy 1
        · exact hz
      exact add_pos_of_nonneg_of_pos (hb.posSemidef.2 y) (mul_pos hv (sq_pos_of_ne_zero hx₂))
    · exact add_pos_of_pos_of_nonneg (hb.2 y hy) (mul_nonneg hv.le (sq_nonneg _))

theorem reference_pd (T : Chart) {B : Cov2} (hb : B.PosDef) {v : ℝ} (hv : 0 < v) :
    (reference T B v).PosDef := by
  have hu : IsUnit T.basis := by
    rw [Matrix.isUnit_iff_isUnit_det, show T.basis.det = 1 from T.oriented]
    exact isUnit_one
  simpa only [reference, conjTranspose_eq_transpose_of_trivial] using
    (block_pd hb hv).mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hu)

theorem transported_pd (T : Chart) {B : Cov2} (hb : B.PosDef) {v : ℝ} (hv : 0 < v)
    {F : ShellGradient} (h : Regular F) {s : ℝ} (hs : 0 < s) :
    (transported T B v F s).PosDef :=
  shell_covariance_pd T h hs _ (reference_pd T hb hv)

end DARC.Optics
