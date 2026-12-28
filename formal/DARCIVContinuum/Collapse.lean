import DARCIVContinuum.Noise
import DARCIVContinuum.Instrument

/-! Why free positive bulk stretch matters for bounded errors. Zero stretch
is used only as a common limit and is never an admissible trial. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
open scoped Classical
namespace DARCIV
namespace Continuum

open Set Protocol
variable {α : Type} (r : Menu.Rig α)

def vary (v : Trial) (s : ℝ) : Trial := ⟨v.M,s⟩

def freeStretch (X : Set Trial) :=
  ∀ v ∈ X, ∀ s : ℝ, 0 < s → vary v s ∈ X

theorem stretch_invariant {X : Set Trial} {V : Set Detector} (reg : regular X)
    (free : freeStretch X) (no : noisy r V) (ok : attainable r X V)
    {v : Trial} (hv : v ∈ X) {s : ℝ} (hs : 0 < s) :
    r.task v = r.task (vary v s) := by
  letI : PreconnectedSpace (Ioi (0:ℝ)) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioi
  let f : Ioi (0:ℝ) → Trial := fun t => vary v t.1
  have mem : range f ⊆ X := by rintro _ ⟨t,rfl⟩; exact free v hv _ t.property
  have cont : Continuous (fun t => (f t).image r.src) :=
    trial_continuous (f := f) continuous_const continuous_subtype_val r.src
  exact connected_obstruction r no ok f mem cont ⟨v.s,(reg v hv).2⟩ ⟨s,hs⟩

theorem limit_covariance (v : Trial) (p : Reference) :
    (vary v 0).image p = block (front (v.image p)) 0 := by
  let T := (vary v 0).image p
  have fe : front T = front (v.image p) := by
    change front (advanceCov v.M 0 p.S) = front (advanceCov v.M v.s p.S)
    rw [front_advance,front_advance]
  have row (j : Fin 3) : T 2 j = 0 := by
    change (block v.M 0 * p.S * (block v.M 0)ᵀ) 2 j = 0
    simp [Matrix.mul_apply, Fin.sum_univ_succ, block, vecMul, dotProduct]
  have col (i : Fin 3) : T i 2 = 0 := by
    change (block v.M 0 * p.S * (block v.M 0)ᵀ) i 2 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_succ, block]
  rw [← fe]
  change T = block (front T) 0
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact row _ | exact col _

theorem near_zero {v w : Trial} (fronts : front (v.image r.src) = front (w.image r.src))
    {ds : List Detector} (no : noisy r (menu ds)) :
    ∃ s : ℝ, 0 < s ∧ ∀ d ∈ menu ds, ¬ 0 < r.margin (vary v s) (vary w s) d := by
  have cont (u : Trial) : Continuous (fun t => (vary u t).image r.src) :=
    trial_continuous (f := vary u) continuous_const continuous_id r.src
  have op := tubes r (cont v) (cont w) ds 2
  have at0 : ∀ d ∈ menu ds,
      Menu.gap (r.predicted (vary v 0) d) (r.predicted (vary w 0) d) < 2 * r.error d := by
    intro d hd
    have eq : r.predicted (vary v 0) d = r.predicted (vary w 0) d := by
      rw [viewed,viewed,limit_covariance,limit_covariance,fronts]
    exact lt_of_le_of_lt ((Menu.zero_iff _ _).mpr eq) (mul_pos (by norm_num) (no d hd))
  have z : (0:ℝ) ∈ closure (Ioi (0:ℝ)) := by simp [closure_Ioi]
  obtain ⟨s,bound,hs⟩ := mem_closure_iff.mp z _ op at0
  exact ⟨s,hs,fun d hd => not_lt_of_ge (sub_nonpos.mpr (bound d hd).le)⟩

/-- The full, unrestricted front family defeats every finite menu with
strictly positive tolerances unless the task is already constant. -/
theorem collapse_iff {X : Set Trial} {ds : List Detector}
    (reg : regular X) (fr : sameFront r X) (free : freeStretch X)
    (no : noisy r (menu ds)) :
    attainable r X (menu ds) ↔ consensus r X := by
  constructor
  · intro ok v hv w hw
    obtain ⟨s,hs,bad⟩ := near_zero r (fr v hv w hw) no
    rw [stretch_invariant r reg free no ok hv hs,stretch_invariant r reg free no ok hw hs]
    by_contra ne
    obtain ⟨d,hd,sep⟩ := separates r ok _ (free v hv s hs) _ (free w hw s hs) ne
    exact bad d hd sep
  · intro c
    exact from_basis r ((zero_iff r _ _).mpr c)

theorem front_free (f : Front) : freeStretch {v | f.supports v} :=
  fun _ hv _ hs => ⟨⟨hv.1.1,hs⟩,hv.2⟩

theorem full_front_iff {f : Front} {ds : List Detector}
    (hc : f.C = front r.src.S) (no : noisy r (menu ds)) :
    attainable r {v | f.supports v} (menu ds) ↔ consensus r {v | f.supports v} :=
  collapse_iff r (fun _ hv => hv.1) (support_same r f hc) (front_free f) no

theorem raw_pool_iff (g : Acquisition.Device) (a : Acquisition.State) (x y : V3)
    {v : Trial} (hv : v.regular) (hc : r.src = a.ref) {ds : List Detector}
    (no : noisy r (menu ds)) :
    let X := Sensor.pool g (Acquisition.take g a v x y)
    attainable r X (menu ds) ↔ consensus r X := by
  apply full_front_iff r _ no
  rw [hc]
  exact (Acquisition.process_valid g a x y hv).2.1

end Continuum
end DARCIV
