import DARCIV.Foundation

/-! Equal optical histories for the entire class of cameras, with a fixed
material reference and a strict separation of membrane energies. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
namespace DARCIV

namespace Blind

def base : Cov3 := block 1 1
def reference : Cov2 := !![1/2,0;0,1]
def along (t : ℝ) : Cov2 := !![1+t^2,0;0,1]
def spin (a : ℝ) : Cov2 := !![cos a,-sin a;sin a,cos a]
def across (t : ℝ) := along t * spin (t*(π/2))

/-- The full spatial and slope covariances, stronger data than any samples.
Both world centres, extinction weights, settings and oriented frames are fixed. -/
def signal (M : Cov2) : Cov3 × Cov2 :=
  (advanceCov M 1 base, roughness M 1 1)

theorem reference_valid :
    base.PosDef ∧ mixedColumn base = 0 ∧ front base = 1 ∧ 0 < reference.det := by
  refine ⟨block_pd PosDef.one one_pos, ?_, face_view _ _, ?_⟩
  · ext i
    fin_cases i <;> rfl
  · norm_num [reference,det_fin_two]

theorem spin_det (a : ℝ) : (spin a).det = 1 := by
  simp [spin,det_fin_two]
  nlinarith [sin_sq_add_cos_sq a]

theorem spin_round (a : ℝ) : spread (spin a) 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spread,spin,mul_apply,Fin.sum_univ_two] <;> nlinarith [sin_sq_add_cos_sq a]

theorem paths_regular (t : ℝ) : 0 < (along t).det ∧ 0 < (across t).det := by
  have h : 0 < (along t).det := by
    simp [along,det_fin_two]
    positivity
  exact ⟨h,by rw [across,det_mul,spin_det,mul_one]; exact h⟩

theorem common_start : along 0 = 1 ∧ across 0 = 1 := by
  have h : along 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [along]
  refine ⟨h, ?_⟩
  rw [across,h,Matrix.one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [spin]

theorem continuous_paths (i j : Fin 2) :
    Continuous (fun t => along t i j) ∧ Continuous (fun t => across t i j) := by
  fin_cases i <;> fin_cases j <;> constructor <;>
    simp [across,along,spin,mul_apply,Fin.sum_univ_two] <;> fun_prop

theorem slope_identity {M : Cov2} (hm : 0 < M.det) :
    (roughness M 1 1)⁻¹ = spread M 1 := by
  simpa using precision_change hm one_pos 1

theorem indistinct {M N : Cov2} (hm : 0 < M.det) (hn : 0 < N.det)
    (h : spread M 1 = spread N 1) : signal M = signal N := by
  apply Prod.ext
  · change advanceCov M 1 base = advanceCov N 1 base
    unfold advanceCov carry base
    simp only [block_transpose,block_mul,mul_one]
    simp only [spread,Matrix.mul_one] at h
    rw [h]
  · change roughness M 1 1 = roughness N 1 1
    have e := (slope_identity hm).trans (h.trans (slope_identity hn).symm)
    have hM := (roughness_pd hm one_pos (PosDef.one : (1 : Cov2).PosDef)).det_pos
    have hN := (roughness_pd hn one_pos (PosDef.one : (1 : Cov2).PosDef)).det_pos
    rw [← nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM.ne'),e,
      nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hN.ne')]

theorem histories_equal : signal ∘ along = signal ∘ across := by
  funext t
  apply indistinct (paths_regular t).1 (paths_regular t).2
  rw [across,← spread_compose,spin_round]

/-- The response can be queried adaptively at arbitrary poses and offsets.
Equality is of the complete response, even with positive normal glints. -/
theorem all_queries (t : ℝ) (d : Pose) (u : Vec 2) (y : V3) (w : ℝ)
    (k : SpecMeter) :
    d.alpha w (signal (along t)).1 y u = d.alpha w (signal (across t)).1 y u ∧
    reflectAt k k.after (signal (along t)).2 = reflectAt k k.after (signal (across t)).2 ∧
    0 < normalReturn (signal (along t)).2 k.fresnel := by
  have e : signal (along t) = signal (across t) := congrFun histories_equal t
  exact ⟨by rw [e], by rw [e],
    normal_pos (roughness_pd (paths_regular t).1 one_pos PosDef.one) k.fresnel_pos⟩

theorem endpoint_costs :
    cost (along 1 * reference) = 0 ∧ cost (across 1 * reference) = 153/16 := by
  constructor <;>
    norm_num [cost,density,along,across,reference,spin,trace_fin_two,det_fin_two,
      mul_apply,Fin.sum_univ_two]

/-- This holds for any algorithm on the entire optical history, hence also
for any finite adaptive postprocessing of those readings. -/
theorem no_threshold_rule {τ : ℝ} (lo : 0 ≤ τ) (hi : τ < 153/16) :
    ¬ ∃ rule : (ℝ → Cov3 × Cov2) → Prop,
      (rule (signal ∘ along) ↔ cost (along 1 * reference) ≤ τ) ∧
      (rule (signal ∘ across) ↔ cost (across 1 * reference) ≤ τ) := by
  rintro ⟨rule,h,k⟩
  rw [histories_equal,endpoint_costs.1] at h
  rw [endpoint_costs.2] at k
  exact (not_le.mpr hi) (k.mp (h.mpr lo))

end Blind
end DARCIV
