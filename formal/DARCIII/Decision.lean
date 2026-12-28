import DARCIII.Assembly
import DARCOptics.Certificate

/-!
# A checkable sufficient-decrease rule for a physical proposal

The surrogate test reads a material calibration and raw measurements, uses
the mechanical remainder at both endpoints, and requires a separate swept
test. Its soundness theorem connects it to the unmodified Part I objective.
-/

noncomputable section
namespace DARC.Optimisation
open Optics Optics.Symmetry

/-- A proposed direction and a requested decrease. The sign of g suffices
for soundness of an accepted step. Its derivative interpretation is an
additional hypothesis in the backtracking theorem. -/
structure Proposal (L N I P : Type) [Fintype N] where
  sys : Optics.System L N I
  sep : P → StateVec I → Space3
  radius : P → ℝ
  x : StateVec I
  u : StateVec I
  δ : ℝ
  σ : ℝ
  g : ℝ
  floor_pos : 0 < δ
  fraction_pos : 0 < σ
  fraction_lt : σ < 1
  negative : g < 0

namespace Proposal

variable {L N I P : Type} [Fintype N] [Fintype I] [Fintype L]
variable (p : Proposal L N I P)

def state (t : ℝ) := p.x + t • p.u
def objective (t : ℝ) := p.sys.energy (p.state t)
def swept (t : ℝ) := p.sys.swept p.sep p.radius p.x p.u p.δ t
def accepts (t : ℝ) := p.sys.accepts p.sep p.radius p.x p.u p.δ t p.σ p.g

def batch (z : L → Sample) : Batch L :=
  ⟨⟨fun i => p.sys.area.weight i * (p.sys.patch i).k,
    fun i => mul_nonneg (p.sys.area.nonneg i) (p.sys.patch i).params.1⟩,z⟩

def registered (t : ℝ) (z : L → Sample) : Prop :=
  ∀ i, (z i).Registered ((p.sys.patch i).linearFit p.x)
    ((p.sys.patch i).linearFit (p.state t))

def estimate (t : ℝ) (z : L → Sample) :=
  (p.batch z).band (p.sys.remainder (p.state t))

def budget (t : ℝ) (z : L → Sample) :=
  (p.batch z).base (p.sys.remainder p.x) + t * (p.σ * p.g)

/-- The decision never consults the trial membrane energy. A true claim
about the proposed physical state additionally requires registration. -/
def certifies (t : ℝ) (z : L → Sample) : Prop :=
  0 < t ∧ p.swept t ∧ (p.batch z).valid ∧ (p.estimate t z).hi ≤ p.budget t z

/-- Exact interpretation of the test as a nonempty, universal decision on
the independent optical explanations, with the physical remainder fixed. -/
theorem certifies_iff (t : ℝ) (z : L → Sample) :
    p.certifies t z ↔
      0 < t ∧ p.swept t ∧ (∃ g, (p.batch z).fits g) ∧
        ∀ g, (p.batch z).fits g →
          (p.batch z).value (p.sys.remainder (p.state t)) g ≤ p.budget t z := by
  rw [(p.batch z).robust_iff]
  rfl

theorem initial : p.objective 0 = p.sys.energy p.x := by
  simp [objective,state]

theorem assembled (z : L → Sample) (y : StateVec I) :
    (p.batch z).total (p.sys.remainder y)
      (fun i => elastic 1 ((p.sys.patch i).linearFit y)) = p.sys.energy y := by
  rw [p.sys.decompose]
  simp only [batch,Batch.total,integrate,mul_assoc]

variable {p} {t : ℝ} {z : L → Sample}

omit [Fintype L] in
theorem valid_of_registered (hr : p.registered t z) : (p.batch z).valid :=
  fun i => (hr i).valid

theorem budget_eq (hr : p.registered t z) :
    p.budget t z = p.objective 0 + t * (p.σ * p.g) := by
  rw [budget,p.initial,← p.assembled z p.x]
  unfold Batch.base
  have he : ∀ i, ((p.batch z).z i).base = elastic 1 ((p.sys.patch i).linearFit p.x) :=
    fun i => (hr i).baseline
  simp_rw [he]

theorem realised (hr : p.registered t z) :
    ∃ g, (p.batch z).fits g ∧
      (p.batch z).value (p.sys.remainder (p.state t)) g = p.objective t := by
  choose g hg he using fun i => (hr i).realised
  refine ⟨g,hg,?_⟩
  change (p.batch z).total _ (fun i => (z i).trial (g i)) = _
  simp_rw [he]
  exact p.assembled z (p.state t)

theorem enclosed (hr : p.registered t z) : (p.estimate t z).contains (p.objective t) :=
  (((p.batch z).totals_iff _ _).mp (realised hr)).2

theorem exact_iff (hr : p.registered t z) :
    (p.estimate t z).lo = (p.estimate t z).hi ↔ (p.batch z).precise :=
  (p.batch z).exact_iff (valid_of_registered hr) _

/-- No smoothness, contact-path model or method of proposing the step
is needed once the full sweep and the conservative test have passed. -/
theorem sound (hr : p.registered t z) (hc : p.certifies t z) :
    p.accepts t ∧ p.objective t < p.objective 0 := by
  obtain ⟨ht,hs,_,hb⟩ := hc
  rw [budget_eq hr] at hb
  have he := (enclosed hr).2.trans hb
  refine ⟨⟨ht,?_,hs⟩,he.trans_lt (add_lt_of_neg_right _ ?_)⟩
  · rw [p.initial] at he
    exact he
  · exact mul_neg_of_pos_of_neg ht (mul_neg_of_pos_of_neg p.fraction_pos p.negative)

/-- A failed lower bound rules out the physical step, too. -/
theorem necessary (hr : p.registered t z) (ha : p.accepts t) :
    (p.estimate t z).lo ≤ p.budget t z := by
  rw [budget_eq hr,p.initial]
  exact (enclosed hr).1.trans ha.2.1

/-- On precise data the conservative decision loses no admissible step. -/
theorem exact_decision (hr : p.registered t z) (he : (p.batch z).precise) :
    p.certifies t z ↔ p.accepts t := by
  refine ⟨fun hc => (sound hr hc).1,fun ha => ?_⟩
  exact ⟨ha.1,ha.2.2,valid_of_registered hr,
    ((exact_iff hr).mpr he).ge.trans (necessary hr ha)⟩

/-- Clearance and nondegenerate linear and quadratic tangent fits hold
at every time along a certified segment, including both endpoints. -/
theorem entire_segment (hc : p.certifies t z) {a : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
    p.state a ∈ feasible p.sep p.radius ∧
      ∀ i, Regular ((p.sys.patch i).linearFit (p.state a)) ∧
        LinearIndependent ℝ ![((p.sys.patch i).jet (p.state a)).col 0,
          ((p.sys.patch i).jet (p.state a)).col 1] := by
  obtain ⟨h,hq⟩ := hc.2.1 a ha hat
  exact ⟨h,fun i => (p.sys.patch i).quality_tangents _ (p.floor_pos.trans (hq i))⟩

end Proposal
end DARC.Optimisation
