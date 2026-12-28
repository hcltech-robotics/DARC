import DARCIVContinuum.Guard
import DARCIVContinuum.Refinement

/-! With the threshold itself excluded and no lower bound on stretch,
a sequence of successively finer side measurements can succeed although
no fixed finite menu of positive-error measurements suffices. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
open scoped Classical
namespace DARCIV
namespace Continuum

open Set Protocol Boundary Filter Topology
namespace Precision

def extract (v : Trial) : ℝ × ℝ := (plate v 0 1, plate v 1 1)
def readout (x : ℝ × ℝ) := (1 + 8 * x.1 ^ 2 / x.2)^2 - 1
def away (τ : ℝ) := {v | Example.forms.supports v ∧ energy v ≠ τ}

theorem readout_eq {v : Trial} (hv : Example.forms.supports v) :
    readout (extract v) = energy v := (plate_energy hv).symm

theorem readout_cont {v : Trial} (hv : Example.forms.supports v) :
    ContinuousAt readout (extract v) := by
  have t : (extract v).2 ≠ 0 := by
    change (Side.lateral Example.diagonal).footprint (v.image Example.src) 1 1 ≠ 0
    rw [(Side.entries _ _).2,Trial.image,normal_advance,
      show normalVar Example.src.S = 1 by rfl,mul_one]
    exact pow_ne_zero 2 hv.1.2.ne'
  exact ((continuousAt_const.add ((continuousAt_const.mul
    (continuous_fst.continuousAt.pow 2)).div continuous_snd.continuousAt t)).pow 2).sub
      continuousAt_const

theorem away_stable (τ : ℝ) : Refinement.stable (rig τ) (away τ) plate := by
  rintro v ⟨hv,ne⟩
  obtain ⟨δ,d,near⟩ := Metric.continuousAt_iff.mp (readout_cont hv) |energy v - τ|
    (abs_pos.mpr (sub_ne_zero.mpr ne))
  refine ⟨δ / 2,by positivity,?_⟩
  rintro w ⟨hw,_⟩ gap
  have h : dist (extract w) (extract v) < δ := by
    rw [dist_comm,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact lt_of_le_of_lt (max_le (Menu.gap_iff.mp gap 0 1) (Menu.gap_iff.mp gap 1 1))
      (by linarith)
  have here := near h
  rw [Real.dist_eq,readout_eq hw,readout_eq hv] at here
  change (energy v ≤ τ) = (energy w ≤ τ)
  apply propext
  rcases lt_or_gt_of_ne ne with lo|hi
  · rw [abs_of_neg (sub_neg.mpr lo)] at here
    exact iff_of_true lo.le (by linarith [(abs_lt.mp here).2])
  · rw [abs_of_pos (sub_pos.mpr hi)] at here
    exact iff_of_false (not_le.mpr hi) (by linarith [(abs_lt.mp here).1])

def sequence (n : ℕ) := side (1 / (n+1:ℝ)) (by positivity)

theorem finite_at_each_input (τ : ℝ) : attainable (rig τ) (away τ) (range sequence) := by
  apply (Refinement.refine_iff (rig τ) (p := plate) _ _ _).mpr
  · exact away_stable τ
  · intro n v _
    exact side_prediction τ v _ _
  · exact fun n => (sequence n).pos
  · intro δ h
    obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds (show 0 < δ/2 by positivity))).exists
    refine ⟨n,?_⟩
    change 2 * (1 / (n+1:ℝ)) ≤ δ
    change 1 / (n+1:ℝ) < δ/2 at hn
    linarith

theorem no_finite_menu {τ : ℝ} (lo : 0 < τ) (hi : τ < 153/16)
    (r : Menu.Rig Prop) (src : r.src = Example.src) (task : r.task = answer τ)
    {ds : List Detector} (no : noisy r (menu ds)) :
    ¬ attainable r (away τ) (menu ds) := by
  have reg : regular (away τ) := fun _ h => h.1.1
  have fr : sameFront r (away τ) := fun v hv w hw =>
    support_same r Example.forms (by rw [src,Example.initial]; rfl) v hv.1 w hw.1
  have free : freeStretch (away τ) :=
    fun v h s hs => ⟨front_free Example.forms v h.1 s hs,h.2⟩
  rw [collapse_iff r reg fr free no]
  intro c
  have l : energy (arc 0) = 0 := by norm_num [energy_arc]
  have h : energy (arc (π/2)) = 153/16 := by norm_num [energy_arc,Real.sin_pi_div_two]
  have eq := c (arc 0) ⟨eligible _,by linarith⟩ (arc (π/2)) ⟨eligible _,by linarith⟩
  rw [task, answer, answer,l,h] at eq
  exact (not_le.mpr hi) (eq.mp lo.le)

theorem pointwise_only {τ : ℝ} (lo : 0 < τ) (hi : τ < 153/16) :
    attainable (rig τ) (away τ) (range sequence) ∧
    ¬ ∃ n, basis (rig τ) (away τ) (range sequence) n := by
  refine ⟨finite_at_each_input τ,?_⟩
  rintro ⟨_,ds,_,_,cv⟩
  exact no_finite_menu lo hi (rig τ) rfl rfl (ds := ds) (fun d _ => d.pos)
    ((finite_strategy_iff _ _ _).mpr cv)

end Precision

end Continuum
end DARCIV
