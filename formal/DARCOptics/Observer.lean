import DARCOptics.Orientation

/-!
# An observer-chosen frame and the inverse in world coordinates

Only the oriented normal must match the patch. The in-plane axes need no
material registration. This rules out supplying a hidden fibre direction
through the camera calibration.
-/

noncomputable section
open Matrix
namespace DARC.Optics

namespace Pose
variable (c : Pose)

def tracks (F : ShellGradient) : Prop :=
  c.axes.col 2 = director (F.col 0) (F.col 1)

def inPlane (F : ShellGradient) : Cov2 := camera 0 * (c.axesᵀ * F)

theorem split_frame {F : ShellGradient} (hf : Regular F) (ht : c.tracks F) (s : ℝ) :
    c.axesᵀ * frame F s = block (c.inPlane F) s := by
  have e (i j : Fin 3) : (c.axesᵀ * frame F s) i j =
      c.axes.col i ⬝ᵥ (frame F s).col j := rfl
  have hu (i : Fin 3) : c.axes.col i ⬝ᵥ c.axes.col 2 = (1 : VolumeGradient) i 2 :=
    congrArg (fun m : VolumeGradient => m i 2) c.ortho
  have h₀ : (frame F s).col 0 = F.col 0 := rfl
  have h₁ : (frame F s).col 1 = F.col 1 := rfl
  have h₂ : (frame F s).col 2 = s • c.axes.col 2 := by
    rw [show c.axes.col 2 = _ from ht]
    rfl
  obtain ⟨hx,hy,_⟩ := director_properties hf
  ext i j
  rw [e]
  fin_cases j <;> norm_num
  · rw [h₀]
    fin_cases i <;> norm_num
    · simp [inPlane, block, camera, mul_apply, Matrix.one_apply]; rfl
    · simp [inPlane, block, camera, mul_apply, Matrix.one_apply]; rfl
    · change c.axes.col 2 ⬝ᵥ F.col 0 = 0
      rw [show c.axes.col 2 = _ from ht, dotProduct_comm, hx]
  · rw [h₁]
    fin_cases i <;> norm_num
    · simp [inPlane, block, camera, mul_apply, Matrix.one_apply]; rfl
    · simp [inPlane, block, camera, mul_apply, Matrix.one_apply]; rfl
    · change c.axes.col 2 ⬝ᵥ F.col 1 = 0
      rw [show c.axes.col 2 = _ from ht, dotProduct_comm, hy]
  · change c.axes.col i ⬝ᵥ (frame F s).col 2 = block (c.inPlane F) s i 2
    rw [h₂, dotProduct_smul, hu]
    fin_cases i <;> simp [block, Matrix.one_apply]

theorem local_metric {F : ShellGradient} (hf : Regular F) (ht : c.tracks F) :
    (c.inPlane F)ᵀ * c.inPlane F = gram F ∧ (c.inPlane F).det = area F := by
  have eq : (c.axesᵀ * frame F 1)ᵀ * (c.axesᵀ * frame F 1) = block (gram F) (1^2) := by
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc c.axes,
      Matrix.mul_eq_one_comm.mp c.ortho, Matrix.one_mul, frame_gram hf]
  rw [c.split_frame hf ht, block_transpose, block_mul] at eq
  have he := congrArg (fun x => views x 0) eq
  simp only [face_view] at he
  have hd := congrArg Matrix.det (c.split_frame hf ht 1)
  rw [det_mul, det_transpose, c.oriented, one_mul, frame_det hf, one_mul, block_det,
    mul_one] at hd
  exact ⟨he,hd.symm⟩

theorem local_covariance (q : Splat) {F : ShellGradient} (hf : Regular F)
    (ht : c.tracks F) (s : ℝ) :
    c.footprint (q.target F s) = spread (c.inPlane F) q.tangent := by
  rw [footprint, Splat.target, transported_frame, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (frame F s)ᵀ, ← transpose_transpose c.axes, ← transpose_mul]
  simp only [transpose_transpose, c.split_frame hf ht, block_transpose, block_mul, face_view,
    spread]

def sample (q : Splat) (d r w f : ℝ) (P : Cov2) (e : Fin 3 → Exposure)
    (F : ShellGradient) (s h : ℝ) (y : V3) : Snapshot :=
  let S := q.target F s
  let Q := roughness (c.inPlane F) h P
  ⟨c.alpha w S y (c.screen y),
    fun i => c.alpha w S y (tilts d i + c.screen y),
    normalReturn Q f, measurePairs r Q e⟩

theorem sample_eq (q : Splat) (d r w f : ℝ) (P : Cov2) (e : Fin 3 → Exposure)
    {F : ShellGradient} (hf : Regular F) (ht : c.tracks F)
    {s : ℝ} (hs : 0 < s) (h : ℝ) (y : V3) :
    c.sample q d r w f P e F s h y = captureOne d r w f q.tangent P e (c.inPlane F) h := by
  simp only [sample, captureOne, recordAt, c.alpha_eq w (q.target_pd hf hs), sub_self,
    add_sub_cancel_right, c.local_covariance q hf ht]
  simp [depth]

theorem observe_metric (q : Splat) {d r w f : ℝ} (hd : 0 < d) (hr : 0 < r)
    (hw : 0 < w) (hf : 0 < f) {P : Cov2} (hp : P.PosDef)
    (hi : (instrument q.tangent P⁻¹).det ≠ 0) {F : ShellGradient} (hg : Regular F)
    (ht : c.tracks F) {s h : ℝ} (hs : 0 < s) (hh : 0 < h) (e b : Fin 3 → Exposure)
    (hfr : ∀ i, (b i).normal / (b i).oblique = (e i).normal / (e i).oblique) (y : V3) :
    let x := recordAt d r w f q.tangent P e
    let z := c.sample q d r w f P b F s h y
    recoverJoint d r P⁻¹ x z = gram F := by
  have ⟨hG,ha⟩ := c.local_metric hg ht
  have hm : 0 < (c.inPlane F).det := ha.symm ▸ area_pos hg
  dsimp only
  rw [c.sample_eq q d r w f P b hg ht hs]
  exact (joint_recovery hd hr hw hf q.tangent_pd hp hm hi hh e b hfr).2.2.trans hG

/-- Observing a signed nonzero tangent tag recovers the ambient gradient,
including its orientation. No location of the centre can be inferred from
centre-relative data alone. -/
theorem tagged_motion (q : Splat) {d r w f : ℝ} (hd : 0 < d) (hr : 0 < r)
    (hw : 0 < w) (hf : 0 < f) {P : Cov2} (hp : P.PosDef)
    (hi : (instrument q.tangent P⁻¹).det ≠ 0) {F H : ShellGradient}
    (hg : Regular F) (hj : Regular H) (ht : c.tracks F) (hu : c.tracks H)
    {s t h k : ℝ} (hs : 0 < s) (hT : 0 < t) (hh : 0 < h) (hk : 0 < k)
    (e b : Fin 3 → Exposure)
    (hfr : ∀ i, (b i).normal / (b i).oblique = (e i).normal / (e i).oblique)
    (y z : V3) (hx : c.sample q d r w f P b H t k z = c.sample q d r w f P e F s h y)
    {v : Vec 2} (hv : v ≠ 0) (htag : H *ᵥ v = F *ᵥ v) :
    H = F ∧ k = h := by
  rw [c.sample_eq q d r w f P b hj hu hT, c.sample_eq q d r w f P e hg ht hs] at hx
  have ha : 0 < (c.inPlane F).det := (c.local_metric hg ht).2.symm ▸ area_pos hg
  have hb : 0 < (c.inPlane H).det := (c.local_metric hj hu).2.symm ▸ area_pos hj
  obtain ⟨h1,h2⟩ := same_observation hd hr hw hf q.tangent_pd hp hi ha hb hh hk hfr hx
  have he : c.inPlane H = c.inPlane F := by
    apply signed_tag ha h2 hv
    simp only [inPlane, ← mulVec_mulVec, htag]
  have he' : c.axesᵀ * frame H 1 = c.axesᵀ * frame F 1 := by
    rw [c.split_frame hj hu, c.split_frame hg ht, he]
  have eq := congrArg (fun x => c.axes * x) he'
  simp only [← Matrix.mul_assoc, Matrix.mul_eq_one_comm.mp c.ortho, Matrix.one_mul] at eq
  refine ⟨?_,h1⟩
  ext i j
  fin_cases j
  · exact congrArg (fun x : VolumeGradient => x i 0) eq
  · exact congrArg (fun x : VolumeGradient => x i 1) eq

end Pose
end DARC.Optics
