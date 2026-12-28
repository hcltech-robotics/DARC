import DARCIVContinuum.Boundary

/-! A continuous example with a one-view interval certificate. The binary
rule at the end uses an explicit promise on the admissible trials. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
open scoped Classical
namespace DARCIV
namespace Continuum

namespace Guard
open Boundary

def response (x : ℝ) : ℝ := (1 + 8 * x^2)^2 - 1

theorem increasing {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : response a ≤ response b := by
  have h := pow_le_pow_left₀ ha hab 2
  exact sub_le_sub_right (pow_le_pow_left₀ (by positivity : 0 ≤ (1:ℝ) + 8 * a^2)
    (show 1 + 8 * a^2 ≤ 1 + 8 * b^2 by linarith) 2) 1

theorem calibrated {v : Trial} (hv : Example.forms.supports v) (hs : v.s = 1) :
    energy v = response |plate v 0 1| := by
  have h : plate v 1 1 = 1 := by
    unfold plate
    rw [(Side.entries _ _).2,Trial.image,normal_advance,hs,
      show normalVar Example.src.S = 1 by rfl]
    norm_num
  rw [plate_energy hv,h,div_one,response,sq_abs]

def lower (z ε : ℝ) := response (max 0 (|z| - ε))
def upper (z ε : ℝ) := response (|z| + ε)

theorem bracket {v : Trial} (hv : Example.forms.supports v) (hs : v.s = 1)
    {z ε : ℝ} (obs : |plate v 0 1 - z| ≤ ε) :
    lower z ε ≤ energy v ∧ energy v ≤ upper z ε := by
  have e := abs_le.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans obs)
  rw [calibrated hv hs]
  exact ⟨increasing (le_max_left _ _) (max_le (abs_nonneg _) (by linarith)),
    increasing (abs_nonneg _) (by linarith)⟩

def decideAt (τ z ε : ℝ) : Option Bool :=
  if upper z ε ≤ τ then some true else if τ < lower z ε then some false else none

theorem safe {v : Trial} (hv : Example.forms.supports v) (hs : v.s = 1)
    {z ε τ : ℝ} (obs : |plate v 0 1 - z| ≤ ε) {b : Bool}
    (done : decideAt τ z ε = some b) : b = true ↔ energy v ≤ τ := by
  obtain ⟨l,u⟩ := bracket hv hs obs
  unfold decideAt at done
  split at done
  · rename_i h
    simp only [Option.some.injEq] at done
    exact ⟨fun _ => u.trans h,fun _ => done.symm⟩
  · split at done
    · rename_i h
      simp only [Option.some.injEq] at done
      rw [← done]
      simp [not_le.mpr (h.trans_le l)]
    · contradiction

/-- This comparison is total under the stated exclusion of the open
energy band (3,5). Outside that domain use the conservative interval. -/
theorem promised {v : Trial} (hv : Example.forms.supports v) (hs : v.s = 1)
    (promise : energy v ≤ 3 ∨ 5 ≤ energy v)
    {z : ℝ} (obs : |plate v 0 1 - z| ≤ 3/100) :
    |z| ≤ 39/100 ↔ energy v ≤ 4 := by
  have eq := calibrated hv hs
  have e := abs_le.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans obs)
  rcases promise with lo|hi
  · have small : |plate v 0 1| < 9/25 := by
      by_contra! h
      have b := increasing (by norm_num) h
      have l : (3:ℝ) < response (9/25) := by norm_num [response]
      linarith
    exact iff_of_true (by linarith) (by linarith)
  · have big : 21/50 < |plate v 0 1| := by
      by_contra! h
      have b := increasing (abs_nonneg _) h
      have u : response (21/50) < 5 := by norm_num [response]
      linarith
    exact iff_of_false (by linarith) (by linarith)

def guarded : Set Trial :=
  {v | Example.forms.supports v ∧ v.s = 1 ∧ (energy v ≤ 3 ∨ 5 ≤ energy v)}

def obliqueSide := side (3 / 100) (by norm_num)

theorem one_setting : covers (rig 4) guarded {obliqueSide} := by
  rw [← singleton]
  refine ⟨fun F => some (|F 0 1| ≤ 39/100),?_⟩
  rintro v ⟨hv,hs,p⟩ F ok
  have err := ok 0 1
  rw [obliqueSide, side_prediction] at err
  exact congrArg some (propext (promised hv hs p err))

theorem zero_impossible : ¬ consensus (rig 4) guarded := by
  intro c
  have l : energy (arc 0) = 0 := by norm_num [energy_arc]
  have h : energy (arc (π/2)) = 153/16 := by norm_num [energy_arc,Real.sin_pi_div_two]
  have eq := c (arc 0) ⟨eligible _,rfl,.inl (by linarith)⟩ (arc (π/2))
    ⟨eligible _,rfl,.inr (by linarith)⟩
  change (energy (arc 0) ≤ 4) = (energy (arc (π/2)) ≤ 4) at eq
  norm_num [l,h] at eq

end Guard

end Continuum
end DARCIV
