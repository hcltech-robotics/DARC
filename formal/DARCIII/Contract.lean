import DARCIII.Filter
import DARCIII.Experiment

/-!
# Checking supplied states versus inferring them

A proposal can be checked against its own physical state even on a blind
optical channel. Here no signed cue, nonproportionality or small uncertainty
is assumed. This differs from the all-explanations guarantee.
-/

noncomputable section
open Filter
namespace DARC.Optimisation
open Optics Optics.Signed Optics.Symmetry

theorem Acquisition.bulk_match {a : Acquisition} {F H : ShellGradient} {z : Sample}
    (hf : Regular F) (hh : Regular H) (hp : a.p.tracks F) (hz : a.observed F H z) :
    z.data.readout.s = heightStep F H a.ν := by
  obtain ⟨q,hq,he,_⟩ := hz
  let b : Acquisition := {a with q := q}
  let g := liftMap (relativeTangent a.p q F H) (relative_positive hf hh hp hq)
  have h : Explains a.p q a.i a.j a.x a.y (b.record F H).r.rays (b.record F H).t.rays g
      (heightStep F H a.ν) :=
    ⟨div_pos a.volume_pos (tangent_step_pos hf hh),a.S,a.w,a.spatial,a.weight,rfl,
      congrArg (fun T => a.j.measure q a.w (carry T a.S) a.y)
        (shell_coordinates hf hh hp hq a.ν).symm⟩
  rw [he]
  exact bulk_of_explanation h

namespace Proposal

variable {L N I P : Type} [Fintype N] [Fintype I] [Fintype L]
variable {p : Proposal L N I P} {a : L → Acquisition} {v : P → Space3} {β t : ℝ}

/-- For forward data a matched output exists exactly for physically
accepted trials, even if the optical inverse has continuous ambiguity. -/
theorem candidate_iff (ha : ∀ i, (a i).p.tracks ((p.sys.patch i).linearFit p.x)) :
    p.accepts t ↔ (∃ z, p.observes a t z) ∧
      ∀ z, p.observes a t z → ∃! o, p.check (fun i => (a i).ν) t z o := by
  constructor
  · intro h
    have hf (i : L) : Regular ((p.sys.patch i).linearFit p.x) := by
      have hq : p.δ < (p.sys.patch i).quality p.x :=
        by simpa using (h.2.2 0 le_rfl h.1.le).2 i
      exact ((p.sys.patch i).quality_tangents _ (p.floor_pos.trans hq)).1
    have hh (i : L) : Regular ((p.sys.patch i).linearFit (p.state t)) :=
      ((p.sys.patch i).quality_tangents _ (p.floor_pos.trans ((h.2.2 t h.1.le le_rfl).2 i))).1
    choose z hz using fun i => Acquisition.can_observe (hf i) (hh i) (ha i)
    refine ⟨⟨z,hz⟩,fun y hy => (p.output_iff _ _ _).mpr ⟨?_,h,?_⟩⟩
    · exact fun i => (Acquisition.measured (hf i) (hh i) (ha i) (hy i)).1
    · exact fun i => Acquisition.bulk_match (hf i) (hh i) (ha i) (hy i)
  · rintro ⟨⟨z,hz⟩,he⟩
    exact ((p.output_iff _ _ _).mp (he z hz)).2.1

/-- Complete geometric criterion for the availability of checkable outputs
on exact forward data. This is not a claim that a solver will find them. -/
theorem candidate_backtracking_iff [Finite P] (hp : p.affine v)
    (hf : HasDerivAt p.objective p.g 0) (hb : 0 < β) (hb₁ : β < 1)
    (ha : ∀ i, (a i).p.tracks ((p.sys.patch i).linearFit p.x)) :
    p.admissible v ↔ ∀ᶠ n : ℕ in atTop, (∃ z, p.observes a (β^n) z) ∧
      ∀ z, p.observes a (β^n) z → ∃! o, p.check (fun i => (a i).ν) (β^n) z o := by
  constructor
  · intro hd
    filter_upwards [mechanical_tail hp hd hf hb hb₁] with n hn
    exact (candidate_iff ha).mp hn.1
  · intro h
    obtain ⟨_,hn⟩ := h.exists
    have he := (candidate_iff ha).mpr hn
    exact must_start hp he.1 he.2.2

/-- Any proposer, on any finite run of accepted outputs. Chaining requires
that the next initial objective is the previous terminal one: no reset,
reweighting or unaccounted work is allowed in this estimate. -/
theorem run_bound (q : ℕ → Proposal L N I P) (ν : ℕ → L → ℝ) (s : ℕ → ℝ)
    (z : ℕ → L → Sample) (o : ℕ → Output L) (n : ℕ)
    (ok : ∀ k < n, (q k).check (ν k) (s k) (z k) (o k))
    (chain : ∀ k < n, (q (k+1)).objective 0 = (q k).objective (s k)) :
    (q n).objective 0 + ∑ k ∈ Finset.range n, s k * ((q k).σ * (-(q k).g)) ≤
      (q 0).objective 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi := ih (fun k h => ok k (Nat.lt_succ_of_lt h))
      (fun k h => chain k (Nat.lt_succ_of_lt h))
    have h := (decrease (ok n (Nat.lt_succ_self n))).1
    rw [chain n (Nat.lt_succ_self n),Finset.sum_range_succ]
    linarith only [h,hi]

end Proposal
end DARC.Optimisation
