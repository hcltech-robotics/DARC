import DARCIVContinuum.Collapse
import DARCIV.Worked

/-! An angular family on which using the entire table is strictly stronger
than any adaptive strategy required to stop after finitely many requests. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
open scoped Classical
namespace DARCIV
namespace Continuum

namespace Boundary
open Protocol Set

def arc (θ : ℝ) : Trial := ⟨Example.family (cos θ) (sin θ), 1⟩

theorem eligible (θ : ℝ) : Example.forms.supports (arc θ) := by
  have h := Example.all_angles θ
  exact ⟨⟨h.1.symm ▸ (show 0 < Example.forms.area from by change 0 < (2:ℝ); norm_num),
    one_pos⟩, h⟩

theorem family_continuous (p : Reference) :
    Continuous (fun θ => (arc θ).image p) := by
  apply trial_continuous (f := arc) _ continuous_const
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [arc, Example.family]
  · exact continuous_const.mul Real.continuous_cos
  · exact (continuous_const.mul Real.continuous_sin).neg
  · exact Real.continuous_sin
  · exact Real.continuous_cos

def energy := Front.price Example.material

def answer (τ : ℝ) (v : Trial) := energy v ≤ τ

theorem energy_arc (θ : ℝ) :
    energy (arc θ) = (1 + (9/4) * sin θ ^ 2)^2 - 1 :=
  Example.curve (by linarith [Real.sin_sq_add_cos_sq θ])

theorem cannot_stop (r : Menu.Rig Prop) {τ : ℝ} (task : r.task = answer τ)
    (lo : 0 ≤ τ) (hi : τ < 153/16) {V : Set Detector} (no : noisy r V)
    {X : Set Trial} (inside : range arc ⊆ X) : ¬ attainable r X V := by
  intro ok
  have eq := connected_obstruction r no ok arc inside (family_continuous r.src) 0 (π/2)
  rw [task, answer, answer, energy_arc, energy_arc] at eq
  norm_num [Real.sin_pi_div_two] at eq
  exact (not_le.mpr hi) (eq.mp lo)

def plate (v : Trial) :=
  (Side.lateral Example.diagonal).footprint (v.image Example.src)

theorem plate_energy {v : Trial} (hv : Example.forms.supports v) :
    energy v = (1 + 8 * plate v 0 1 ^ 2 / plate v 1 1)^2 - 1 :=
  Example.diagonal_energy hv

/-- Ideal dimensionless settings q>0 for a single plane. Set the supplied
error to q, using pitch only to index the settings. This imposes no
physical relation between camera pitch and measurement accuracy. -/
def rig (τ : ℝ) : Menu.Rig Prop :=
  ⟨Example.src, Sharp.straight.pose, answer τ, fun d => d.pitch, fun d => d.pos.le⟩

def settings : Set Detector := {d | d.pose = Side.lateral Example.diagonal}

def side (q : ℝ) (h : 0 < q) : Detector := ⟨Side.lateral Example.diagonal, q, h⟩

theorem side_prediction (τ : ℝ) (v : Trial) (q : ℝ) (h : 0 < q) :
    (rig τ).predicted v (side q h) = plate v := by
  change (Side.lateral Example.diagonal).footprint (carry 1 (v.image Example.src)) = _
  simp [carry, plate]

theorem all_separated (τ : ℝ) : covers (rig τ) (range arc) settings := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ ne
  have g : 0 < Menu.gap (plate (arc a)) (plate (arc b)) := by
    by_contra! neg
    have e := (Menu.zero_iff _ _).mp neg
    apply ne
    change (energy (arc a) ≤ τ) = (energy (arc b) ≤ τ)
    rw [plate_energy (eligible a), plate_energy (eligible b), e]
  let q := Menu.gap (plate (arc a)) (plate (arc b)) / 4
  have pq : 0 < q := by unfold q; positivity
  refine ⟨side q pq, rfl, ?_⟩
  rw [Menu.Rig.margin, side_prediction, side_prediction]
  change 0 < Menu.gap (plate (arc a)) (plate (arc b)) - 2 * q
  unfold q
  linarith

theorem table_only {τ : ℝ} (lo : 0 ≤ τ) (hi : τ < 153/16) :
    covers (rig τ) (range arc) settings ∧ ¬ attainable (rig τ) (range arc) settings :=
  ⟨all_separated τ, cannot_stop _ rfl lo hi (fun d _ => d.pos) Subset.rfl⟩

end Boundary

end Continuum
end DARCIV
