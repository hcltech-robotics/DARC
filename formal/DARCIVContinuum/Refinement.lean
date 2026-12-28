import DARCIVContinuum.Enumeration
import DARCIVContinuum.Noise

/-! One projection with arbitrarily small positive error allowances.
No independence, averaging or stochastic improvement is assumed. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
open scoped Classical
namespace DARCIV
namespace Continuum

open Set Protocol
namespace Refinement
variable {α : Type} (r : Menu.Rig α)

def stable (X : Set Trial) (p : Trial → Cov2) :=
  ∀ v ∈ X, ∃ δ : ℝ, 0 < δ ∧
    ∀ w ∈ X, Menu.gap (p v) (p w) ≤ δ → r.task v = r.task w

theorem floor_for_list {ds : List Detector} (no : noisy r (menu ds)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d ∈ menu ds, δ ≤ r.error d := by
  induction ds with
  | nil => exact ⟨1,one_pos,fun _ h => (List.not_mem_nil h).elim⟩
  | cons d ds ih =>
    obtain ⟨a,ha,all⟩ := ih (fun e he => no e (List.mem_cons_of_mem d he))
    refine ⟨min a (r.error d),lt_min ha (no d List.mem_cons_self),?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl|mem
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (all e mem)

/-- If a given setting always measures the same footprint as the other
settings, every finite transcript has a strictly positive resolution floor. -/
theorem stable_of_attainable {X : Set Trial} {V : Set Detector} {p : Trial → Cov2}
    (same : ∀ d ∈ V, ∀ v ∈ X, r.predicted v d = p v)
    (no : noisy r V) (ok : attainable r X V) : stable r X p := by
  intro v hv
  obtain ⟨ds,sub,done⟩ := finite_witness r ok hv
  obtain ⟨a,ha,h⟩ := floor_for_list r (ds := ds) (fun d hd => no d (sub hd))
  refine ⟨a,ha,?_⟩
  intro w hw near
  apply done w hw
  intro d hd i j
  rw [same d (sub hd) w hw,same d (sub hd) v hv,abs_sub_comm]
  exact (Menu.gap_iff.mp near i j).trans (h d hd)

theorem refine_iff {X : Set Trial} {q : ℕ → Detector} {p : Trial → Cov2}
    (same : ∀ n, ∀ v ∈ X, r.predicted v (q n) = p v)
    (pos : ∀ n, 0 < r.error (q n))
    (fine : ∀ δ : ℝ, 0 < δ → ∃ n, 2*r.error (q n) ≤ δ) :
    attainable r X (range q) ↔ stable r X p := by
  constructor
  · apply stable_of_attainable
    · rintro _ ⟨n,rfl⟩; exact same n
    · rintro _ ⟨n,rfl⟩; exact pos n
  rw [enumerate_iff]
  intro h v hv g fit
  obtain ⟨a,ha,sep⟩ := h v hv
  obtain ⟨n,hn⟩ := fine a ha
  refine ⟨[q n],?_,?_⟩
  · intro d hd
    rw [List.mem_singleton.mp hd]
    exact mem_range_self n
  intro w hw hg
  have dist := (Menu.triangle (fit (q n) (mem_range_self n))
    (hg (q n) List.mem_cons_self)).trans hn
  rw [same n v hv,same n w hw] at dist
  exact sep w hw dist

end Refinement

end Continuum
end DARCIV
