import DARCIVContinuum.Protocol

/-! Positive error and continuous families. The policy may adapt to the
entire history and use a different finite number of views at each input. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
open scoped Classical
namespace DARCIV
namespace Continuum

open Set Protocol
variable {α : Type} (r : Menu.Rig α)

def noisy (V : Set Detector) := ∀ d ∈ V, 0 < r.error d

variable {ι : Type*} [TopologicalSpace ι]

theorem measured_continuous {f : ι → Trial}
    (c : Continuous (fun i => (f i).image r.src)) (d : Detector) :
    Continuous fun i => r.predicted (f i) d := by
  simp only [viewed]
  exact projected c _

theorem tubes {f h : ι → Trial}
    (cf : Continuous (fun i => (f i).image r.src))
    (ch : Continuous (fun i => (h i).image r.src)) (ds : List Detector) (k : ℝ) :
    IsOpen {i | ∀ d ∈ menu ds,
      Menu.gap (r.predicted (f i) d) (r.predicted (h i) d) < k * r.error d} := by
  let U := fun d => {i | Menu.gap (r.predicted (f i) d) (r.predicted (h i) d) < k * r.error d}
  have op : IsOpen (⋂ d ∈ menu ds, U d) :=
    ds.finite_toSet.isOpen_biInter (fun d _ => isOpen_lt
      (gap_continuous (measured_continuous r cf d) (measured_continuous r ch d)) continuous_const)
  convert op using 1
  ext i
  simp only [Set.mem_iInter,Set.mem_setOf_eq,U]

/-- At a nominal observation every chosen box has a strict interior.
The finite trace consequently defends the same answer in a neighbourhood.
No positive lower bound shared by all cameras is required. -/
theorem local_constancy {X : Set Trial} {V : Set Detector}
    (hz : noisy r V) (ok : attainable r X V) (f : ι → Trial)
    (sub : range f ⊆ X) (cf : Continuous (fun i => (f i).image r.src)) :
    IsLocallyConstant (fun i => r.task (f i)) := by
  intro s
  rw [isOpen_iff_forall_mem_open]
  intro i hi
  obtain ⟨ds,inc,cert⟩ := finite_witness r ok (sub (mem_range_self i))
  have c : Continuous (fun _ : ι => (f i).image r.src) := continuous_const
  refine ⟨_,?_,tubes r cf (h := fun _ => f i) c ds 1,?_⟩
  · intro j hj
    have fit : fits r (menu ds) (f j) (r.predicted (f i)) := by
      intro d hd
      apply Menu.gap_iff.mp
      simpa only [one_mul] using (hj d hd).le
    change r.task (f j) ∈ s
    rw [← cert _ (sub (mem_range_self j)) fit]
    exact hi
  · intro d hd
    rw [one_mul]
    exact lt_of_le_of_lt ((Menu.zero_iff _ _).mpr rfl) (hz d (inc hd))

/-- The task is constant along every connected family of admissible
deformations with continuous optical covariances. -/
theorem connected_obstruction [PreconnectedSpace ι] {X : Set Trial} {V : Set Detector}
    (hz : noisy r V) (ok : attainable r X V) (f : ι → Trial)
    (sub : range f ⊆ X) (cf : Continuous (fun i => (f i).image r.src)) (i j : ι) :
    r.task (f i) = r.task (f j) :=
  (local_constancy r hz ok f sub cf).apply_eq_of_preconnectedSpace i j

/-- On a compact parameter domain, pairwise separation and local constancy
together characterise exact finite stopping with positive error allowances. -/
theorem compact_noisy_iff [CompactSpace ι] {V : Set Detector} (hz : noisy r V)
    (f : ι → Trial) (cf : Continuous (fun i => (f i).image r.src)) :
    attainable r (range f) V ↔
      covers r (range f) V ∧ IsLocallyConstant (fun i => r.task (f i)) := by
  constructor
  · intro h
    exact ⟨separates r h,local_constancy r hz h f Subset.rfl cf⟩
  · rintro ⟨cv,lc⟩
    obtain ⟨_,b⟩ := (compact_iff r V (compact_conflicts r f cf lc)).mp cv
    exact from_basis r b

/-- In this regime, even a strategy without a common deadline cannot
outperform finite fixed acquisition in terms of *possibility*. -/
theorem compact_finite_iff [CompactSpace ι] {V : Set Detector} (hz : noisy r V)
    (f : ι → Trial) (cf : Continuous (fun i => (f i).image r.src)) :
    attainable r (range f) V ↔ ∃ n, basis r (range f) V n := by
  refine ⟨fun h => ?_,fun ⟨_,ok⟩ => from_basis r ok⟩
  obtain ⟨cv,lc⟩ := (compact_noisy_iff r hz f cf).mp h
  exact (compact_iff r V (compact_conflicts r f cf lc)).mp cv

theorem trial_continuous {f : ι → Trial}
    (a : Continuous (fun i => (f i).M)) (s : Continuous (fun i => (f i).s)) (p : Reference) :
    Continuous (fun i => (f i).image p) := by
  have c : Continuous (fun i => block (f i).M (f i).s) := by
    apply continuous_matrix
    intro j k
    fin_cases j <;> fin_cases k <;> simp only [block] <;>
      first | exact continuous_const | exact s | exact a.matrix_elem 0 0 |
        exact a.matrix_elem 0 1 | exact a.matrix_elem 1 0 | exact a.matrix_elem 1 1
  exact (c.matrix_mul (continuous_const (y := p.S))).matrix_mul c.matrix_transpose

end Continuum
end DARCIV
