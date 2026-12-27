import DARCOptics.Coupling

/-!
# Direct transport between two already deformed splats

The input ν is the ratio of material volumes, new over old. Use ν = 1 for
an incompressible step. A shear-free thickness director then has a unique
positive stretch. The old spatial covariance may be tilted with respect
to the shell. Its world centre is updated by the physical displacement.
-/

noncomputable section
open Matrix
namespace DARC.Optics

def tangentStep (F H : ShellGradient) := planar H * (planar F)⁻¹
def heightStep (F H : ShellGradient) (ν : ℝ) := ν / (tangentStep F H).det
def shellMap (F H : ShellGradient) (ν : ℝ) :=
  basis H * block (tangentStep F H) (heightStep F H ν) * (basis F)ᵀ
def carry (A S : VolumeGradient) := A * S * Aᵀ

theorem tangent_step_det {F H : ShellGradient} (hf : Regular F) (hg : Regular H) :
    (tangentStep F H).det = area H / area F := by
  rw [tangentStep, det_mul, det_nonsing_inv, Ring.inverse_eq_inv,
    planar_det hf, planar_det hg, div_eq_mul_inv]

theorem tangent_step_pos {F H : ShellGradient} (hf : Regular F) (hg : Regular H) :
    0 < (tangentStep F H).det := by
  rw [tangent_step_det hf hg]
  exact div_pos (area_pos hg) (area_pos hf)

theorem shell_det {F H : ShellGradient} (hf : Regular F) (hg : Regular H) (ν : ℝ) :
    (shellMap F H ν).det = ν := by
  rw [shellMap, det_mul, det_mul, det_transpose, basis_det hf, basis_det hg, one_mul,
    mul_one, block_det, heightStep, mul_div_cancel₀ _ (tangent_step_pos hf hg).ne']

theorem shell_on_frame {F H : ShellGradient} (hf : Regular F) (hg : Regular H) (ν s : ℝ) :
    shellMap F H ν * frame F s = frame H (heightStep F H ν * s) := by
  have hu : IsUnit (planar F).det := by
    rw [planar_det hf]
    exact isUnit_iff_ne_zero.mpr (area_pos hf).ne'
  have h1 : tangentStep F H * planar F = planar H := by
    rw [tangentStep, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
  rw [shellMap, ← basis_frame hf, Matrix.mul_assoc, ← Matrix.mul_assoc (basis F)ᵀ,
    basis_ortho hf, Matrix.one_mul, Matrix.mul_assoc, block_mul, h1, basis_frame hg]

/-- Exact agreement with direct transport from the material reference. -/
theorem shell_carry (q : Splat) {F H : ShellGradient} (hf : Regular F) (hg : Regular H)
    (ν s : ℝ) : carry (shellMap F H ν) (q.target F s) = q.target H (heightStep F H ν * s) := by
  rw [carry, Splat.target, Splat.target, transported_frame, transported_frame,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, shell_on_frame hf hg, Matrix.mul_assoc _ (frame F s)ᵀ,
    ← transpose_mul, shell_on_frame hf hg]

theorem carry_pd {S A : VolumeGradient} (hs : S.PosDef) (ha : 0 < A.det) :
    (carry A S).PosDef := by
  have hu := (isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr ha.ne')
  simpa only [carry, conjTranspose_eq_transpose_of_trivial] using
    hs.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit hu)

theorem tangent_chain (F K : ShellGradient) {H : ShellGradient} (hg : Regular H) :
    tangentStep H K * tangentStep F H = tangentStep F K := by
  have hu : IsUnit (planar H).det := by
    rw [planar_det hg]
    exact isUnit_iff_ne_zero.mpr (area_pos hg).ne'
  unfold tangentStep
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (planar H)⁻¹, nonsing_inv_mul _ hu, Matrix.one_mul]

theorem height_chain (F K : ShellGradient) {H : ShellGradient} (hg : Regular H) (ν ξ : ℝ) :
    heightStep H K ξ * heightStep F H ν = heightStep F K (ξ * ν) := by
  rw [heightStep, heightStep, heightStep, div_mul_div_comm, ← det_mul, tangent_chain F K hg]

/-- Grouping successive changes gives the same world and slope covariances. -/
theorem transport_chain (F K : ShellGradient) {H : ShellGradient} (hg : Regular H)
    (ν ξ : ℝ) (S : VolumeGradient) (P : Cov2) :
    carry (shellMap H K ξ) (carry (shellMap F H ν) S) = carry (shellMap F K (ξ * ν)) S ∧
    roughness (tangentStep H K) (heightStep H K ξ)
      (roughness (tangentStep F H) (heightStep F H ν) P) =
        roughness (tangentStep F K) (heightStep F K (ξ * ν)) P := by
  have he : shellMap H K ξ * shellMap F H ν = shellMap F K (ξ * ν) := by
    unfold shellMap
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (basis H)ᵀ, ← Matrix.mul_assoc (basis H)ᵀ,
      basis_ortho hg, Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (basis K),
      block_mul, tangent_chain F K hg, height_chain F K hg]
  constructor
  · rw [← he]
    simp only [carry, transpose_mul, Matrix.mul_assoc]
  · rw [roughness_compose, tangent_chain F K hg, height_chain F K hg]

/-- A normal-tracking detector sees exactly the tangent congruence, even
if the incoming spatial Gaussian has tangent-normal correlations. -/
theorem tracked_footprint {F H : ShellGradient} (hf : Regular F) (hg : Regular H)
    (ν : ℝ) (S : VolumeGradient) (o p : V3) :
    (facing hg p).footprint (carry (shellMap F H ν) S) =
      spread (tangentStep F H) ((facing hf o).footprint S) := by
  let B := block (tangentStep F H) (heightStep F H ν)
  have e : (basis H)ᵀ * shellMap F H ν = B * (basis F)ᵀ := by
    rw [shellMap, ← Matrix.mul_assoc, ← Matrix.mul_assoc, basis_ortho hg, Matrix.one_mul]
  have e' : (shellMap F H ν)ᵀ * basis H = basis F * Bᵀ := by
    simpa only [transpose_mul, transpose_transpose] using congrArg Matrix.transpose e
  change views ((basis H)ᵀ * (shellMap F H ν * S * (shellMap F H ν)ᵀ) * basis H) 0 =
    spread _ (views ((basis F)ᵀ * S * basis F) 0)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e, Matrix.mul_assoc _ (shellMap F H ν)ᵀ, e',
    Matrix.mul_assoc B, ← Matrix.mul_assoc _ (basis F), Matrix.mul_assoc B]
  generalize (basis F)ᵀ * S * basis F = D
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [B, spread, views, axes, block, mul_apply, Fin.sum_univ_succ, vecMul, dotProduct] <;> ring

/-- Predict the new specular return from a previous one, two isolated
centre rays and the physical volume ratio. Relief is attached to thickness. -/
theorem gloss_from_rays {F H : ShellGradient} (hf : Regular F) (hg : Regular H)
    {S : VolumeGradient} (hs : S.PosDef) {P : Cov2} (hp : P.PosDef)
    {ν w : ℝ} (hv : 0 < ν) (hw : 0 < w) (f : ℝ) (x y : V3) :
    let c := facing hf x
    let d := facing hg y
    let T := carry (shellMap F H ν) S
    let Q := roughness (tangentStep F H) (heightStep F H ν) P
    let a := c.alpha w S x (c.screen x)
    let b := d.alpha w T y (d.screen y)
    normalReturn Q f = normalReturn P f * opticalArea a b ^ 3 / ν^2 := by
  have hm := tangent_step_pos hf hg
  have hh : 0 < heightStep F H ν := div_pos hv hm
  have ht := carry_pd hs (show 0 < (shellMap F H ν).det by rw [shell_det hf hg]; exact hv)
  dsimp only
  rw [Pose.peak_eq _ _ hs, Pose.peak_eq _ _ ht, tracked_footprint hf hg,
    normal_from_opacity hm ((facing hf x).footprint_pd hs) hp hh hw,
    heightStep, mul_div_cancel₀ _ hm.ne']

/-- The complete forward model for a finite neighbour increment. The weight,
position and reference slope covariance are physical or optical inputs.
Choosing ν = 1 enforces volume preservation. The two pushforwards, all
camera samples and the single-scattering normal term share the same update. -/
theorem mesh_free_optics {N : Type} [Fintype N] (μ : DARC.Measure N)
    (X : Cloud 2 N) (Y dY : Cloud 3 N) (inv : InverseAt μ X)
    (hf : Regular (fit μ X Y inv.B)) (hg : Regular (fit μ X (Y + dY) inv.B))
    {S : VolumeGradient} (hs : S.PosDef) {P : Cov2} (hp : P.PosDef)
    {ν w : ℝ} (hv : 0 < ν) (hw : 0 < w) (f : ℝ) (x dx : V3) (c : Pose) (p : Vec 2) :
    let F := fit μ X Y inv.B
    let H := fit μ X (Y + dY) inv.B
    let A := shellMap F H ν
    let M := tangentStep F H
    let h := heightStep F H ν
    let T := carry A S
    let Q := roughness M h P
    H = F + fit μ X dY inv.B ∧
    (∀ B : ShellGradient, residualSq μ (H * X - (Y + dY)) ≤ residualSq μ (B * X - (Y + dY))) ∧
    A.det = ν ∧ A * frame F 1 = frame H h ∧ T.PosDef ∧ Q.PosDef ∧
    Law.push (centred S) A 0 = centred T ∧
    Law.push (slopeLaw P) (slopeMap M h) 0 = slopeLaw Q ∧
    (∀ z, volumeDensity w T (A *ᵥ z) * ν = volumeDensity w S z) ∧
    (0 < c.alpha w S x p ∧ c.alpha w S x p < 1) ∧
    (∀ d : Pose, ∀ u, d.alpha w T (x + dx) u =
      transfer (c.alpha w S x p) (c.footprint S) (d.footprint T)
        (p - c.screen x) (u - d.screen (x + dx))) ∧
    normalReturn Q f = normalReturn P f * (area H / area F)^3 / ν^2 := by
  let F := fit μ X Y inv.B
  let H := fit μ X (Y + dY) inv.B
  have hm := tangent_step_pos hf hg
  have ha : 0 < (shellMap F H ν).det := (shell_det hf hg ν).symm ▸ hv
  have hh : 0 < heightStep F H ν := div_pos hv hm
  have ht := carry_pd hs ha
  refine ⟨fit_delta μ X Y dY inv, least_squares μ X (Y + dY) inv, shell_det hf hg ν,
    ?_, ht, roughness_pd hm hh hp, centred_map ha hs, slope_push hm hh hp, ?_, ?_,
    fun d u => camera_transfer c d w hs ht x (x + dx) p u, ?_⟩
  · rw [shell_on_frame hf hg, mul_one]
  · intro z
    have he := advected w hs ha z
    rw [shell_det hf hg] at he
    exact he
  · rw [c.alpha_eq w hs]
    exact opacity_range (mul_pos (peak_pos hw (c.footprint_pd hs)) (Real.exp_pos _))
  · rw [normal_change hm hh hp, ← tangent_step_det hf hg, heightStep]
    field_simp
    rfl

end DARC.Optics
