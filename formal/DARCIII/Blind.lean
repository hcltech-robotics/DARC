import DARCIII.Evidence
import DARCIII.Path
import DARCOptics.Ambiguity

/-!
# A time-resolved ambiguity in the direction of elastic descent

Two straight paths through the same known reference have opposite
energy derivatives. The entire spatial covariance and slope law agree
at every time. Both instruments may be sampled arbitrarily often.
-/

noncomputable section
open Matrix Filter
namespace DARC.Optimisation.Blind
open Optics Optics.Signed Optics.Symmetry

/-- The Part I anisotropic form C = diag(4,1) is also the slope precision. -/
def spatial := block anisotropic 1
def slopes := anisotropic⁻¹
def cameraPose : Pose := ⟨1,0,by simp,by simp⟩

def source : Cov2 := !![1,1;0,1]
def A : Motion := liftMap source (by norm_num [source,det_fin_two])
def M (t : ℝ) := turn anisotropic 1 t
def velocity : Cov2 := !![0,4;-1,0]

theorem determinant (t : ℝ) : (M t).det = 1 + 4 * t^2 := by
  norm_num [M,turn,anisotropic,det_fin_two]
  ring

theorem oriented (t : ℝ) : 0 < (M t).det := by
  rw [determinant]
  positivity

def motion (t : ℝ) := liftMap (M t) (oriented t)

theorem straight (t : ℝ) :
    mat (motion t * A) = source + t • (velocity * source) := by
  change M t * source = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [M,turn,anisotropic,source,velocity,mul_apply,Fin.sum_univ_two]
  all_goals ring

theorem common_start : motion 0 = 1 := by
  apply mat_injective
  rw [motion,mat_lift,mat_one]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [M,turn,anisotropic,Matrix.one_apply]

private theorem same_form (t : ℝ) :
    spread (M (-t)) anisotropic = spread (M t) anisotropic := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [spread,M,turn,anisotropic,mul_apply,Fin.sum_univ_two]
  all_goals ring

private theorem bulk (t : ℝ) :
    carry (worldStep cameraPose cameraPose (M t) 1) spatial =
      block (spread (M t) anisotropic) 1 := by
  simp only [cameraPose,worldStep,spatial,carry,transpose_one,
    Matrix.mul_one,block_transpose,block_mul,one_mul,spread]

private theorem micro (t : ℝ) : (roughness (M t) 1 slopes)⁻¹ = spread (M t) anisotropic := by
  have he := precision_change (oriented t) one_pos slopes
  rw [one_pow,one_smul,slopes,nonsing_inv_nonsing_inv _
    (isUnit_iff_ne_zero.mpr anisotropic_pd.det_pos.ne')] at he
  exact he

/-- The equality holds already at the level of the two transported
distributions, before any choice of sample offsets or exposure. -/
theorem identical_laws (t : ℝ) :
    carry (worldStep cameraPose cameraPose (M (-t)) 1) spatial =
      carry (worldStep cameraPose cameraPose (M t) 1) spatial ∧
    roughness (M (-t)) 1 slopes = roughness (M t) 1 slopes := by
  refine ⟨by rw [bulk,bulk,same_form],?_⟩
  have eq := congrArg (fun X : Cov2 => X⁻¹)
    ((micro (-t)).trans ((same_form t).trans (micro t).symm))
  have hp (s : ℝ) : 0 < (roughness (M s) 1 slopes).det := (roughness_pd (oriented s) one_pos anisotropic_pd.inv).det_pos
  change (roughness (M (-t)) 1 slopes)⁻¹⁻¹ = (roughness (M t) 1 slopes)⁻¹⁻¹ at eq
  rw [nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hp (-t)).ne'),
    nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hp t).ne')] at eq
  exact eq

variable (i j : Rig) (k : SpecMeter)

def record (t : ℝ) : Evidence :=
  ⟨cameraPose,cameraPose,i,j,k,0,0,
    referenceReading cameraPose i k 0 1 spatial slopes,
    currentReading cameraPose cameraPose j k 0 1 spatial slopes (M t) 1 1⟩

theorem identical_records (t : ℝ) : record i j k (-t) = record i j k t := by
  obtain ⟨hs,hp⟩ := identical_laws t
  rw [record,record,currentReading,currentReading,hs,hp]

theorem genuine (t : ℝ) : (record i j k t).fits (motion t) := by
  exact ⟨1,1,slopes,⟨one_pos,spatial,1,block_pd anisotropic_pd one_pos,one_pos,rfl,rfl⟩,
    anisotropic_pd.inv,one_pos,rfl,rfl⟩

def energy (t : ℝ) := work A (motion t)

theorem formula (t : ℝ) :
    energy t = (2 + 6*t + 18*t^2)^2 + 1 - 2*(1 + 4*t^2)^2 := by
  change cost (M t * source) = _
  have hd : source.det = 1 := by norm_num [source,det_fin_two]
  rw [cost,density,det_mul,det_transpose,det_mul,determinant,hd]
  norm_num [trace_fin_two,M,turn,anisotropic,source,mul_apply,Fin.sum_univ_two]
  ring

theorem opposite_slopes : HasDerivAt energy 24 0 ∧
    HasDerivAt (fun t => energy (-t)) (-24) 0 := by
  have h := hasDerivAt_id' (0 : ℝ)
  have hd := (((((h.const_mul 6).const_add 2).add ((h.pow 2).const_mul 18)).pow 2).add_const 1).sub
    (((((h.pow 2).const_mul 4).const_add 1).pow 2).const_mul 2)
  have he : HasDerivAt energy 24 0 := by
    rw [show energy = _ from funext formula]
    convert hd using 1
    norm_num
  refine ⟨he,?_⟩
  have hs : HasDerivAt energy 24 (-(0:ℝ)) := by simpa using he
  simpa [Function.comp_def] using hs.comp 0 h.neg

/-- No function of this raw time series can distinguish the two slopes. -/
theorem no_slope_reader :
    ¬ ∃ read : (ℝ → Evidence) → ℝ,
      read (fun t => record i j k t) = 24 ∧ read (fun t => record i j k (-t)) = -24 := by
  rintro ⟨read,h₁,h₂⟩
  simp_rw [identical_records] at h₂
  linarith

/-- Actual Armijo descent at the negative branch, but mandatory refusal by
any test requiring agreement over the raw fibre. This is a membrane-only
example at fixed unit stiffness and fixed mechanical remainder. -/
theorem persistent_ambiguity {β : ℝ} (hb : 0 < β) (hb₁ : β < 1) :
    ∀ᶠ n : ℕ in atTop,
      let t := β^n
      let d := record i j k t
      d.fits (motion (-t)) ∧ d.fits (motion t) ∧
      energy (-t) ≤ energy 0 + t * ((1/4) * (-24)) ∧
      energy 0 + t * ((1/4) * (-24)) < energy 0 ∧
      energy 0 < energy t ∧ energy t ≤ (d.bounds A).hi := by
  have h₁ := armijo (fun t => energy (-t)) (-24) (1/4) β 1 opposite_slopes.2
    (by norm_num) (by norm_num) (by norm_num) hb hb₁ one_pos
  have h₂ := eventual_shortfall (σ := 0) (κ := 0) opposite_slopes.1 hb hb₁ (by norm_num)
  filter_upwards [h₁,h₂] with n hn hh
  have hp := genuine i j k (β^n)
  refine ⟨?_,hp,?_,?_,?_,(Evidence.contains_cost hp A).2⟩
  · rw [← identical_records i j k (β^n)]
    exact genuine i j k _
  · simpa only [neg_zero] using hn.2.2.1
  · exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hn.1 (by norm_num))
  · simpa using hh

end DARC.Optimisation.Blind
