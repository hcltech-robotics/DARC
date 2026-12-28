import DARCIII.Search

/-!
# Closing the forward experiment

A fixed calibrated reference and a tracked detector at the trial state
produce registered samples. For a suitable design, all such observations
give the exact decision. The existence of a mathematical observer does not
guarantee visibility, access to the specimen, or correct real calibration.
-/

noncomputable section
open Filter
namespace DARC.Optimisation
open Optics Optics.Signed Optics.Symmetry

/-- Either of two sufficient design conditions at the source. -/
def Acquisition.informative (a : Acquisition) : Prop :=
  mixedColumn (localCov a.p a.S) ≠ 0 ∨
  (instrument (front (localCov a.p a.S)) a.P⁻¹).det ≠ 0

/-- A fixed source experiment and a target observer tracking the normal.
The recorded values are generated, not assumed to enclose a cost. -/
def Acquisition.observed (a : Acquisition) (F H : ShellGradient) (z : Sample) : Prop :=
  ∃ q : Pose, q.tracks H ∧ z.data = ({a with q := q}).record F H ∧ mat z.A = a.p.inPlane F

namespace Acquisition

variable {a : Acquisition} {F H : ShellGradient} {z : Sample}

theorem can_observe (hf : Regular F) (hh : Regular H) (hp : a.p.tracks F) :
    ∃ z, a.observed F H z := by
  let q : Pose := ⟨basis H,a.q.origin,basis_ortho hh,basis_det hh⟩
  exact ⟨({a with q := q}).observe H hf hp,q,basis_normal hh,rfl,rfl⟩

theorem measured (hf : Regular F) (hh : Regular H) (hp : a.p.tracks F)
    (hz : a.observed F H z) :
    z.Registered F H ∧ (a.informative → z.precise) := by
  obtain ⟨q,hq,he,hm⟩ := hz
  let b : Acquisition := {a with q := q}
  have eq : z = b.observe H hf hp := by
    obtain ⟨d,A⟩ := z
    change d = b.record F H at he
    have hA : A = liftMap (b.p.inPlane F) (in_plane_positive hf hp) := mat_injective hm
    rw [he,hA]
    rfl
  rw [eq]
  exact ⟨b.registered hf hh hp hq,fun hc => b.precise H hf hp hc⟩

end Acquisition

namespace Proposal

variable {L N I P : Type} [Fintype N] [Fintype I] [Fintype L]
variable (p : Proposal L N I P)

def ready (a : L → Acquisition) : Prop :=
  ∀ i, (a i).p.tracks ((p.sys.patch i).linearFit p.x) ∧
    (0 < p.sys.area.weight i * (p.sys.patch i).k → (a i).informative)

def observes (a : L → Acquisition) (t : ℝ) (z : L → Sample) : Prop :=
  ∀ i, (a i).observed ((p.sys.patch i).linearFit p.x)
    ((p.sys.patch i).linearFit (p.state t)) (z i)

variable {p} {a : L → Acquisition} {v : P → Space3} {β t : ℝ}

omit [Fintype L] in
theorem observations (ha : p.ready a) (ht : 0 < t) (hs : p.swept t) :
    (∃ z, p.observes a t z) ∧
    ∀ z, p.observes a t z → p.registered t z ∧ (p.batch z).precise := by
  have hf (i : L) : Regular ((p.sys.patch i).linearFit p.x) := by
    have h : p.δ < (p.sys.patch i).quality p.x := by simpa using (hs 0 le_rfl ht.le).2 i
    exact ((p.sys.patch i).quality_tangents _ (p.floor_pos.trans h)).1
  have hh (i : L) : Regular ((p.sys.patch i).linearFit (p.state t)) :=
    ((p.sys.patch i).quality_tangents _ (p.floor_pos.trans ((hs t ht.le le_rfl).2 i))).1
  constructor
  · choose z hz using fun i => Acquisition.can_observe (hf i) (hh i) (ha i).1
    exact ⟨z,hz⟩
  · intro z hz
    have he := fun i => Acquisition.measured (hf i) (hh i) (ha i).1 (hz i)
    exact ⟨fun i => (he i).1,fun i hw => (he i).2 ((ha i).2 hw)⟩

/-- End-to-end result. The left side is purely mechanical. The right side
has nonempty observations, and *every* tracked target choice certifies
the step and its strict physical decrease on the entire tail. -/
theorem observed_backtracking_iff [Finite P] (hp : p.affine v)
    (hf : HasDerivAt p.objective p.g 0) (hb : 0 < β) (hb₁ : β < 1) (ha : p.ready a) :
    p.admissible v ↔ ∀ᶠ n : ℕ in atTop, (∃ z, p.observes a (β^n) z) ∧
      ∀ z, p.observes a (β^n) z → p.passes (β^n) z := by
  constructor
  · intro hd
    filter_upwards [mechanical_tail hp hd hf hb hb₁] with n hn
    obtain ⟨hex,h⟩ := observations ha hn.1.1 hn.1.2.2
    refine ⟨hex,fun z hz => ?_⟩
    obtain ⟨hr,he⟩ := h z hz
    exact ⟨(exact_decision hr he).mpr hn.1,hn⟩
  · intro h
    obtain ⟨_,⟨z,hz⟩,he⟩ := h.exists
    exact start_of_pass hp (he z hz).1

end Proposal
end DARC.Optimisation
