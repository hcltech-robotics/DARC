import DARCIII.Decision
import DARCIII.Response

/-!
# A contract for a candidate optimiser

The proposer supplies a physical trial, its tangent maps and optical states.
The test is indifferent to how they were chosen. A compatible alternative
map cannot rescue a false prediction about this particular trial.
-/

noncomputable section
open Matrix
namespace DARC.Optimisation
open Optics Optics.Symmetry Optics.Signed

@[ext] structure Output (L : Type) where
  motion : L → Motion
  light : L → Response

namespace Proposal

variable {L N I P : Type} [Fintype N] [Fintype I] [Fintype L]
variable (p : Proposal L N I P)

/-- Compare with the proposed physical state. The constitutive volume
ratios ν must be specified independently of the measured micro-relief. -/
def matchesState (ν : L → ℝ) (t : ℝ) (z : L → Sample) (o : Output L) : Prop :=
  ∀ i, let F := (p.sys.patch i).linearFit p.x
       let H := (p.sys.patch i).linearFit (p.state t)
       let d := (z i).data
       d.p.tracks F ∧ d.q.tracks H ∧ mat (z i).A = d.p.inPlane F ∧
       mat (o.motion i * (z i).A) = d.q.inPlane H ∧ (o.light i).s = heightStep F H (ν i)

/-- A concrete test on the claimed map, the readout, the mechanical
remainder and the swept geometry. It does not require uniqueness from optics. -/
def check (ν : L → ℝ) (t : ℝ) (z : L → Sample) (o : Output L) : Prop :=
  0 < t ∧ p.swept t ∧ p.matchesState ν t z o ∧
  (∀ i, (z i).data.checks (o.motion i) (o.light i)) ∧
  (p.batch z).value (p.sys.remainder (p.state t)) o.motion ≤ p.budget t z

/-- Independent physical specification: true objective and forward readings. -/
def conforms (ν : L → ℝ) (t : ℝ) (z : L → Sample) (o : Output L) : Prop :=
  p.matchesState ν t z o ∧
  (∀ i, (z i).data.Predicts (o.motion i) (o.light i)) ∧ p.accepts t

variable {p} {ν : L → ℝ} {t : ℝ} {z : L → Sample} {o : Output L}

omit [Fintype L] in
private theorem link (ht : 0 < t) (hs : p.swept t) (hm : p.matchesState ν t z o)
    (ho : ∀ i, (z i).data.Predicts (o.motion i) (o.light i)) :
    p.registered t z := by
  intro i
  have hq : p.δ < (p.sys.patch i).quality p.x := by simpa using (hs 0 le_rfl ht.le).2 i
  obtain ⟨hp,hp',ha,hb,_⟩ := hm i
  exact ⟨((p.sys.patch i).quality_tangents _ (p.floor_pos.trans hq)).1,
    ((p.sys.patch i).quality_tangents _ (p.floor_pos.trans ((hs t ht.le le_rfl).2 i))).1,
    hp,hp',ha,o.motion i,(((z i).data.predicts_iff _ _).mp (ho i)).1,hb⟩

private theorem trial_value (hr : p.registered t z) (hm : p.matchesState ν t z o) :
    (p.batch z).value (p.sys.remainder (p.state t)) o.motion = p.objective t := by
  have he (i : L) :
      ((p.batch z).z i).trial (o.motion i) = elastic 1 ((p.sys.patch i).linearFit (p.state t)) := by
    change cost (mat (o.motion i * (z i).A)) = _
    rw [(hm i).2.2.2.1]
    exact cost_eq ((z i).data.q.local_metric (hr i).target (hr i).after).1
  unfold Batch.value
  simp_rw [he]
  exact p.assembled z _

/-- Alice can test any output from Bob. Passing is both necessary and
sufficient for this model-relative, single-step specification. -/
theorem check_iff (p : Proposal L N I P) (ν : L → ℝ) (t : ℝ) (z : L → Sample) (o : Output L) :
    p.check ν t z o ↔ p.conforms ν t z o := by
  simp only [check,Evidence.checks_iff,conforms]
  constructor
  · rintro ⟨ht,hs,hm,ho,he⟩
    have hr := link ht hs hm ho
    rw [trial_value hr hm,budget_eq hr,p.initial] at he
    exact ⟨hm,ho,ht,he,hs⟩
  · rintro ⟨hm,ho,ht,he,hs⟩
    have hr := link ht hs hm ho
    refine ⟨ht,hs,hm,ho,?_⟩
    rw [trial_value hr hm,budget_eq hr,p.initial]
    exact he

theorem registered_of_check (hc : p.check ν t z o) : p.registered t z := by
  obtain ⟨hm,ho,ht,_,hs⟩ := (p.check_iff _ _ _ _).mp hc
  exact link ht hs hm ho

/-- This conclusion uses the actual trial state, in addition to calibrated
readings. The reconstructed 3D step is the same map used by shell mechanics. -/
theorem transfer (hc : p.check ν t z o) (i : L) :
    let d := (z i).data
    let F := (p.sys.patch i).linearFit p.x
    let H := (p.sys.patch i).linearFit (p.state t)
    0 < ν i ∧ worldStep d.p d.q (mat (o.motion i)) (o.light i).s = shellMap F H (ν i) := by
  obtain ⟨hm,ho,_⟩ := (p.check_iff _ _ _ _).mp hc
  have hr := registered_of_check hc i
  obtain ⟨hp,hq,ha,hb,hh⟩ := hm i
  have he := (ho i).bulk
  rw [hh,heightStep] at he
  have hpos := tangent_step_pos hr.source hr.target
  have eq : mat (o.motion i) = relativeTangent (z i).data.p (z i).data.q
      ((p.sys.patch i).linearFit p.x) ((p.sys.patch i).linearFit (p.state t)) := by
    rw [mat_mul,ha] at hb
    rw [relativeTangent,← hb,Matrix.mul_assoc,mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (in_plane_positive hr.source hp).ne'),Matrix.mul_one]
  dsimp only
  refine ⟨?_,by rw [hh,eq,shell_coordinates hr.source hr.target hp hq]⟩
  exact (div_pos_iff_of_pos_right hpos).mp he

theorem decrease (hc : p.check ν t z o) :
    p.objective t ≤ p.objective 0 + t * (p.σ*p.g) ∧ p.objective t < p.objective 0 := by
  have ha := ((p.check_iff _ _ _ _).mp hc).2.2
  rw [p.initial]
  exact ⟨ha.2.1,ha.2.1.trans_lt (add_lt_of_neg_right _
    (mul_neg_of_pos_of_neg ha.1 (mul_neg_of_pos_of_neg p.fraction_pos p.negative)))⟩

/-- Uniqueness *conditional on a specified physical state*. This does
not turn an ambiguous optical explanation into a unique observed motion. -/
theorem output_unique {o' : Output L} (h : p.check ν t z o) (h' : p.check ν t z o') : o = o' := by
  obtain ⟨hm,ho,_⟩ := (p.check_iff _ _ _ _).mp h
  obtain ⟨hm',ho',_⟩ := (p.check_iff _ _ _ _).mp h'
  apply Output.ext
  · funext i
    exact mul_right_cancel (mat_injective ((hm i).2.2.2.1.trans (hm' i).2.2.2.1.symm))
  · funext i
    exact (((z i).data.predicts_iff _ _).mp (ho i)).2.trans
      (((z i).data.predicts_iff _ _).mp (ho' i)).2.symm

/-- Sharp existence condition for a conforming candidate with these physical
inputs. Only the normal stretch still has to match the supplied volume law. -/
theorem output_iff (p : Proposal L N I P) (ν : L → ℝ) (t : ℝ) (z : L → Sample) :
    (∃! o, p.check ν t z o) ↔
      p.registered t z ∧ p.accepts t ∧
        ∀ i, (z i).data.readout.s = heightStep ((p.sys.patch i).linearFit p.x)
          ((p.sys.patch i).linearFit (p.state t)) (ν i) := by
  constructor
  · rintro ⟨o,h,_⟩
    obtain ⟨hm,ho,ha⟩ := (p.check_iff _ _ _ _).mp h
    refine ⟨registered_of_check h,ha,fun i => ?_⟩
    rw [← (((z i).data.predicts_iff _ _).mp (ho i)).2]
    exact (hm i).2.2.2.2
  · rintro ⟨hr,ha,hb⟩
    choose g hg he using fun i => (hr i).motion
    let o : Output L := ⟨g,fun i => (z i).data.readout⟩
    have h : p.check ν t z o := by
      apply (p.check_iff _ _ _ _).mpr
      exact ⟨fun i => ⟨(hr i).before,(hr i).after,(hr i).reference,he i,hb i⟩,
        fun i => Evidence.predicts_readout (hg i),ha⟩
    exact ⟨o,h,fun _ h' => output_unique h' h⟩

/-- A universal certificate suffices for a state-matched, optically honest
output. On cost-precise records it is necessary as well. -/
theorem comparison (hm : p.matchesState ν t z o)
    (ho : ∀ i, (z i).data.Predicts (o.motion i) (o.light i)) :
    (p.certifies t z → p.check ν t z o) ∧
      ((p.batch z).precise → p.check ν t z o → p.certifies t z) := by
  constructor
  · intro hc
    have hr := link hc.1 hc.2.1 hm ho
    exact (p.check_iff _ _ _ _).mpr ⟨hm,ho,(sound hr hc).1⟩
  · intro he hc
    exact (exact_decision (registered_of_check hc) he).mpr (((p.check_iff _ _ _ _).mp hc).2.2)

end Proposal
end DARC.Optimisation
