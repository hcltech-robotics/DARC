import DARCOptics.Microfacet

/-!
# Directional specular change from shell deformation

Use a single-scattering microfacet BRDF with Gaussian projected slopes
(an anisotropic Beckmann normal distribution). Directions point away from
the patch. Its Fresnel and masking-shadowing terms are separate inputs.
No diffuse term, incident radiance or image compositing enters this BRDF.
-/

noncomputable section
open Matrix Real
namespace DARC.Optics

/-- Slope of a microfacet whose normal is parallel to the sum of the unit
light and view directions in the moving frame. Both directions are above
the surface. The unit normalisation of their sum cancels. -/
def halfSlope (l v : V3) : Vec 2 :=
  fun i => -(l i.castSucc + v i.castSucc) / (l 2 + v 2)

def localDir (F : ShellGradient) (v : V3) := (basis F)ᵀ *ᵥ v

theorem facing_cosine {F : ShellGradient} (hf : Regular F) (v : V3) :
    localDir F v 2 = director (F.col 0) (F.col 1) ⬝ᵥ v := by
  rw [← basis_normal hf]
  rfl

/-- Normal distribution function at a half-vector of slope p.
The slope-to-normal Jacobian and projected area give the cos⁻⁴ factor. -/
def ndf (P : Cov2) (p : Vec 2) := slopePDF P p * (1 + p ⬝ᵥ p)^2

/-- The factor multiplying the slope density. -/
def throughput (fr mask nl nv : ℝ) (p : Vec 2) :=
  fr * mask * (1 + p ⬝ᵥ p)^2 / (4 * nl * nv)

def specular (P : Cov2) (fr mask nl nv : ℝ) (p : Vec 2) :=
  fr * mask * ndf P p / (4 * nl * nv)

/-- The directional BRDF for world light and view vectors, evaluated on the
visible, illuminated side. Fr and mask must be evaluated for this geometry. -/
def directed (F : ShellGradient) (P : Cov2) (fr mask : ℝ) (l v : V3) :=
  let u := localDir F l
  let w := localDir F v
  if 0 < u 2 ∧ 0 < w 2 then specular P fr mask (u 2) (w 2) (halfSlope u w) else 0

def normalReturn (P : Cov2) (f : ℝ) := specular P f 1 1 1 0

theorem specular_factor (P : Cov2) (fr mask nl nv : ℝ) (p : Vec 2) :
    specular P fr mask nl nv p = throughput fr mask nl nv p * slopePDF P p := by
  unfold specular ndf throughput
  ring

theorem normal_eq (P : Cov2) (f : ℝ) : normalReturn P f = f / 4 * slopePDF P 0 := by
  simp only [normalReturn, specular_factor, throughput, zero_dotProduct, add_zero,
    one_pow, mul_one]

theorem normal_pos {P : Cov2} (hp : P.PosDef) {f : ℝ} (hf : 0 < f) :
    0 < normalReturn P f := by
  rw [normal_eq]
  exact mul_pos (by positivity) (slope_pos hp 0)

theorem normal_direction {F : ShellGradient} (hf : Regular F) (P : Cov2) (f : ℝ) :
    let n := director (F.col 0) (F.col 1)
    directed F P f 1 n n = normalReturn P f := by
  have he : localDir F (director (F.col 0) (F.col 1)) = ![0,0,1] := by
    rw [← basis_normal hf, localDir, ← mulVec_single_one, mulVec_mulVec,
      basis_ortho hf, one_mulVec]
    ext i
    fin_cases i <;> simp
  have h0 : halfSlope ![0,0,1] ![0,0,1] = 0 := by
    ext i
    fin_cases i <;> norm_num [halfSlope]
  dsimp only
  simp [directed, he, h0, normalReturn]

def quad (P : Cov2) (p : Vec 2) := p ⬝ᵥ P⁻¹ *ᵥ p

/-- Change in a specular sample. The gain contains no new slope covariance.
The two factors k₀ and k₁ are the direction-dependent throughputs. -/
def specularGain (M : Cov2) (h : ℝ) (P : Cov2) (p₀ p₁ : Vec 2) (k₀ k₁ : ℝ) :=
  (k₁ / k₀ * (M.det / h^2)) * exp ((quad P p₀ - quad P (pullSlope M h p₁)) / 2)

theorem specular_change {M P : Cov2} (hm : 0 < M.det) {h : ℝ} (hh : 0 < h)
    (hp : P.PosDef) (p₀ p₁ : Vec 2) (f₀ g₀ l₀ v₀ f₁ g₁ l₁ v₁ : ℝ)
    (hk : 0 < throughput f₀ g₀ l₀ v₀ p₀) :
    specular (roughness M h P) f₁ g₁ l₁ v₁ p₁ =
      specular P f₀ g₀ l₀ v₀ p₀ * specularGain M h P p₀ p₁
        (throughput f₀ g₀ l₀ v₀ p₀) (throughput f₁ g₁ l₁ v₁ p₁) := by
  rw [specular_factor, specular_factor, slope_transfer hm hh hp, specularGain]
  have he : slopePDF P p₀ * exp ((quad P p₀ - quad P (pullSlope M h p₁)) / 2) =
      slopePDF P (pullSlope M h p₁) := by
    rw [slopePDF, depth, mul_assoc, ← Real.exp_add, slopePDF, depth]
    unfold quad
    congr 2
    ring
  rw [← he]
  field_simp

/-- A brighter highlight requires that the change in angular mismatch
be smaller than the log gain from area, height and directional terms. -/
theorem brighter_iff {M P : Cov2} (hm : 0 < M.det) {h : ℝ} (hh : 0 < h)
    (p₀ p₁ : Vec 2) {k₀ k₁ : ℝ} (ha : 0 < k₀) (hb : 0 < k₁) :
    1 < specularGain M h P p₀ p₁ k₀ k₁ ↔
    quad P (pullSlope M h p₁) - quad P p₀ < 2 * log (k₁ / k₀ * (M.det / h^2)) := by
  have hpos : 0 < k₁ / k₀ * (M.det / h^2) := by positivity
  rw [specularGain, ← Real.log_pos_iff (mul_pos hpos (exp_pos _)).le,
    Real.log_mul hpos.ne' (exp_pos _).ne', Real.log_exp]
  constructor <;> intro he <;> linarith

/-- The directional Fresnel factor stays fixed at normal incidence, where
the single-scattering masking term is one. Initial roughness cancels. -/
theorem normal_change {M P : Cov2} (hm : 0 < M.det) {h : ℝ} (hh : 0 < h)
    (hp : P.PosDef) (f : ℝ) :
    normalReturn (roughness M h P) f = normalReturn P f * (M.det / h^2) := by
  rw [normal_eq, normal_eq, slope_transfer hm hh hp]
  simp only [pullSlope, mulVec_zero, smul_zero]
  ring

/-- Under volume conservation, doubling the area multiplies the normal
BRDF by eight for every positive definite reference slope covariance. -/
theorem double_area_gloss {M P : Cov2} (hm : M.det = 2) (hp : P.PosDef) (f : ℝ) :
    normalReturn (roughness M (1/2) P) f = 8 * normalReturn P f := by
  rw [normal_change (hm.symm ▸ (by norm_num : (0:ℝ) < 2)) (by norm_num) hp, hm]
  ring

end DARC.Optics
