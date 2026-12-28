import DARCOptics.Fibre
import DARCOptics.Compatibility
import DARCOptics.Tangent
import DARCOptics.Minimal

/-!
# Tangential energy at a fixed, oriented footprint

Part I attains a full interval on the fibre of a spatial covariance. Here the
target is prescribed in *specific planar axes*. A second rotation aligns the
realising planar covariance with these axes without changing its Gram matrix.
-/

noncomputable section
open Matrix
namespace DARC.Optimisation
open Optics

/-- The Part I unit-stiffness membrane law, as a function of the metric. -/
def density (G : Cov2) : ℝ := (G.trace - 1)^2 + 1 - 2 * G.det

/-- Unit cost of a material-to-current tangent map. -/
def cost (N : Cov2) : ℝ := density (Nᵀ * N)

theorem cost_eq {N : Cov2} {F : ShellGradient} (h : Nᵀ * N = gram F) :
    cost N = elastic 1 F := by
  rw [strain_identity, cost, h, density]

private def auxiliary : Chart where
  a := flat.col 0
  b := flat.col 1
  ortho := by
    have h := frame_gram flat_regular 1
    rw [flat_gram, one_pow, block_one, frame, one_smul] at h
    exact h
  oriented := by
    have h := frame_det flat_regular 1
    rw [area, flat_gram, det_one, Real.sqrt_one, one_mul, frame, one_smul] at h
    exact h

private theorem flat_mul (N : Cov2) : gram (flat * N) = Nᵀ * N := by
  have h : flatᵀ * flat = 1 := flat_gram
  rw [gram, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc flatᵀ, h, Matrix.one_mul]

private theorem flat_good {N : Cov2} (hn : 0 < N.det) : Regular (flat * N) := by
  apply regular_of_gram_pos
  rw [flat_mul, det_mul, det_transpose]
  exact mul_pos hn hn

theorem cost_nonneg (N : Cov2) : 0 ≤ cost N := by
  rw [cost_eq (flat_mul N).symm]
  exact elastic_nonneg _ zero_le_one _

/-- Positive maps alone impose no finite upper limit on this cost. -/
theorem cost_range (e : ℝ) : (∃ N : Cov2, 0 < N.det ∧ cost N = e) ↔ 0 ≤ e := by
  constructor
  · rintro ⟨N,_,rfl⟩
    exact cost_nonneg N
  · intro he
    let x := Real.sqrt (1 + Real.sqrt e)
    have hx : 0 < x := Real.sqrt_pos.mpr (by positivity)
    have hx₂ : x^2 = 1 + Real.sqrt e := Real.sq_sqrt (by positivity)
    refine ⟨!![x,0;0,1],by simpa [det_fin_two] using hx,?_⟩
    have h : cost !![x,0;0,1] = (x^2-1)^2 := by
      norm_num [cost,density,trace_fin_two,det_fin_two,mul_apply,Fin.sum_univ_two]
      ring
    rw [h,hx₂,add_sub_cancel_left,Real.sq_sqrt he]

theorem spectrum (N B : Cov2) : stats (spread N B) = stats (B * (Nᵀ * N)) := by
  apply Stats.ext
  · change (spread N B).trace = _
    rw [spread, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
    rfl
  · change (spread N B).det = (B * (Nᵀ * N)).det
    simp only [spread, det_mul, det_transpose]
    ring

private theorem shifted (B : Cov2) : (1 + B).det = 1 + B.trace + B.det := by
  simp [det_fin_two, trace_fin_two]
  ring

private theorem align {U V : Cov2} (hu : U.PosDef) (hv : V.PosDef) (h : stats U = stats V) :
    ∃ Q : Cov2, Q.det = 1 ∧ Qᵀ * Q = 1 ∧ spread Q U = V := by
  have ht : U.trace = V.trace := congrArg Stats.tr h
  have hd : U.det = V.det := congrArg Stats.det h
  have hc : Joint.checks 1 U 1 V 1 := by
    simp [Joint.checks, shifted, hd, ht]
  obtain ⟨Q,hq,ho,he⟩ := (Joint.compatible_iff PosDef.one hu PosDef.one hv one_pos).mpr hc
  rw [spread, Matrix.mul_one] at ho
  exact ⟨Q,hq,Matrix.mul_eq_one_comm.mp ho,he⟩

/-- No loss from requiring a positive determinant and a specified target
basis. In particular both extrema are achieved, not merely approached. -/
theorem oriented_range {B D N : Cov2} (hb : B.PosDef) (hn : 0 < N.det)
    (hd : spread N B = D) (e : ℝ) :
    (∃ M : Cov2, 0 < M.det ∧ spread M B = D ∧ cost M = e) ↔
      lower (stats B) (stats D) ≤ e ∧ e ≤ upper (stats B) (stats D) := by
  constructor
  · rintro ⟨M,_,hm,rfl⟩
    have h := energy_interval hb (flat * M)
    rw [flat_mul, ← spectrum, hm, ← cost_eq (flat_mul M).symm] at h
    exact h
  · intro he
    have hs : stats (B * gram (flat * N)) = stats D := by rw [flat_mul, ← spectrum, hd]
    obtain ⟨F,hf,hcov,hcost⟩ := (sharp_interval auxiliary hb 1 1 (flat_good hn) e).mpr
      (by rwa [hs])
    have hp : 0 < (planar F).det := by rw [planar_det hf]; exact area_pos hf
    have hh : stats (spread (planar F) B) = stats D := by
      rw [spectrum, planar_metric hf, same_stats auxiliary B 1 1 (flat_good hn) hf hcov, hs]
    obtain ⟨Q,hq,ho,hD⟩ := align (spread_pd hp hb) (hd ▸ spread_pd hn hb) hh
    refine ⟨Q * planar F, by rwa [det_mul, hq, one_mul], by rwa [← spread_compose], ?_⟩
    refine (cost_eq ?_).trans hcost
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, ho, Matrix.one_mul,
      planar_metric hf]

/-- Exact criterion for collapse of the interval left by one form. -/
theorem endpoints_eq_iff {B D N : Cov2} (hb : B.PosDef) (hn : 0 < N.det)
    (hd : spread N B = D) :
    lower (stats B) (stats D) = upper (stats B) (stats D) ↔
      (stats B).disc = 0 ∨ (stats D).disc = 0 := by
  have hs : stats (B * gram (flat * N)) = stats D := by rw [flat_mul, ← spectrum, hd]
  rw [← hs]
  constructor
  · intro h
    apply (identifiable_iff auxiliary hb 1 1 (flat_good hn)).mp
    intro F hf he
    have ha := energy_interval hb F
    rw [same_stats auxiliary B 1 1 (flat_good hn) hf he] at ha
    have hz := energy_interval hb (flat * N)
    exact le_antisymm (ha.2.trans (h.ge.trans hz.1)) (hz.2.trans (h.ge.trans ha.1))
  · intro h
    obtain ⟨h₁,h₂⟩ := exact_of_round hb (flat * N) h
    exact h₁.trans h₂.symm

end DARC.Optimisation
