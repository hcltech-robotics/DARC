import DARCIII

/-! Independent clients of the unified public interface. No private lemmas. -/

noncomputable section
open DARC DARC.Optics DARC.Optics.Symmetry DARC.Optics.Signed
open DARC.Optimisation DARC.Optimisation.Blind

namespace CheckIII

def rig : Rig := ⟨fortyFive,1,one_pos⟩
def e : Exposure := ⟨1,1,1,one_pos,one_pos,one_pos⟩
def meter : SpecMeter := ⟨1,1,fun _ => e,fun _ => e,one_pos,one_pos,fun _ => rfl⟩
def readings := record rig rig meter (1/10)

/-- Two actual outputs for identical inputs. Only one meets the
unit-patch Armijo budget 3 + (1/10)(1/4)(−24) = 12/5. -/
theorem split_verdict :
    readings.checks (motion (-(1/10))) readings.readout ∧
    readings.checks (motion (1/10)) readings.readout ∧
    energy (-(1/10)) = 3333/2500 ∧ energy (1/10) = 16413/2500 ∧
    (readings.bounds A).lo ≤ 12/5 ∧ 12/5 < (readings.bounds A).hi := by
  have hp : readings.fits (motion (1/10)) := genuine _ _ _ _
  have hm : readings.fits (motion (-(1/10))) := by
    rw [readings,← identical_records]
    exact genuine _ _ _ _
  have a : energy (-(1/10)) = 3333/2500 := by rw [formula]; norm_num
  have b : energy (1/10) = 16413/2500 := by rw [formula]; norm_num
  refine ⟨(readings.checks_iff _ _).mpr (Evidence.predicts_readout hm),
    (readings.checks_iff _ _).mpr (Evidence.predicts_readout hp),a,b,?_,?_⟩
  · have h : (readings.bounds A).lo ≤ energy (-(1/10)) := (Evidence.contains_cost hm A).1
    linarith
  · have h : energy (1/10) ≤ (readings.bounds A).hi := (Evidence.contains_cost hp A).2
    linarith

theorem tampered_weight (d : Evidence) (g : Motion) :
    ¬ d.Predicts g {d.readout with w := d.readout.w + 1} := by
  intro h
  have he := congrArg Response.w ((d.predicts_iff _ _).mp h).2
  change d.readout.w + 1 = d.readout.w at he
  linarith

theorem invalid_rejected {L N I P : Type} [Fintype L] [Fintype N] [Fintype I]
    (p : Proposal L N I P) (ν : L → ℝ) (t : ℝ) (z : L → Sample)
    (i : L) (h : ¬ (z i).data.valid) :
    (¬ p.certifies t z) ∧ ∀ o, ¬ p.check ν t z o :=
  ⟨fun hc => h (hc.2.2.1 i), fun _ hc => h ((Proposal.registered_of_check hc i).valid)⟩

theorem grazing (x v : Space3) (h : inner ℝ x v = 0) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ t : ℝ, 0 ≤ t → t ≤ cap → ‖x‖ ≤ ‖x + t • v‖ :=
  (admissible_iff_segment x v ‖x‖).mp (Or.inr ⟨rfl,h.ge⟩)

theorem inward (x v : Space3) (h : inner ℝ x v < 0) :
    ¬ ∃ cap : ℝ, 0 < cap ∧ ∀ t : ℝ, 0 ≤ t → t ≤ cap → ‖x‖ ≤ ‖x + t • v‖ := by
  rw [← admissible_iff_segment]
  simpa [Admissible] using h

/-- Evaluate the same half-size sheet for conventional and auxetic materials. -/
theorem sheet_fraction (p : Poisson.Material) :
    Poisson.cost p !![1,0;0,1/2] / Poisson.cost p !![1/2,0;0,1/2] =
      1 / (2 * (1 + p.ν)) := by
  apply Poisson.half_compression_ratio
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]

def plate (ν : ℝ) (hl : -1 < ν) (hu : ν < 1/2) : Poisson.Material :=
  ⟨1,1,ν,one_pos,one_pos,hl,hu⟩

def fraction (p : Poisson.Material) : ℝ :=
  Poisson.cost p !![1,0;0,1/2] / Poisson.cost p !![1/2,0;0,1/2]

theorem three_materials :
    fraction (plate (1/4) (by norm_num) (by norm_num)) = 2/5 ∧
    fraction (plate (-1/2) (by norm_num) (by norm_num)) = 1 ∧
    fraction (plate (-3/4) (by norm_num) (by norm_num)) = 2 := by
  unfold fraction
  rw [sheet_fraction, sheet_fraction, sheet_fraction]
  norm_num [plate]

/-- Both paths fit the same raw record also when the energy law changes. -/
theorem plate_paths (p : Poisson.Material) :
    (readings.poissonBounds p A).contains (Poisson.cost p (mat (motion (1/10) * A))) ∧
    (readings.poissonBounds p A).contains (Poisson.cost p (mat (motion (-(1/10)) * A))) := by
  have hp : readings.fits (motion (1/10)) := genuine _ _ _ _
  have hm : readings.fits (motion (-(1/10))) := by
    rw [readings,← identical_records]
    exact genuine _ _ _ _
  exact ⟨((readings.poisson_costs_iff p A _).mp ⟨_,hp,rfl⟩).2,
         ((readings.poisson_costs_iff p A _).mp ⟨_,hm,rfl⟩).2⟩

end CheckIII
