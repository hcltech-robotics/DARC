import DARCIII.Poisson
import DARCIII.Evidence

/-!
# Plate stretching energy from the calibrated optical record

The orientation and metric tests are independent of the constitutive
law. Only the last branch needs the new interval calculation.
-/

noncomputable section
open Matrix
namespace DARC.Optimisation.Evidence
open Optics Optics.Symmetry Optics.Signed

variable (d : Evidence) (p : Poisson.Material) (A : Motion)

/-- Energy per unit reference area. The material parameters are supplied
independently of the observations. Use only after checking validity. -/
def poissonBounds : Band := by
  classical
  exact if d.b ≠ 0 then Band.point (Poisson.cost p (d.decoded * mat A))
    else if d.independent then Band.point (Poisson.density p
      ((mat A)ᵀ * metricOfPair d.C d.K d.D d.L d.a * mat A))
    else ⟨Poisson.lower p (stats (d.material A)) (stats d.D),
          Poisson.upper p (stats (d.material A)) (stats d.D)⟩

/-- The image of the full calibrated fibre, empty for invalid readings.
Every enclosed value is attained by a motion matching all the readings. -/
theorem poisson_costs_iff (e : ℝ) :
    (∃ g, d.fits g ∧ Poisson.cost p (mat (g * A)) = e) ↔
      d.valid ∧ (d.poissonBounds p A).contains e := by
  by_cases hv : d.valid
  · obtain ⟨g,h⟩ := d.exists_iff.mpr hv
    have point (c : ℝ) (hc : ∀ {n}, d.fits n → c = Poisson.cost p (mat (n * A))) :
        (∃ n, d.fits n ∧ Poisson.cost p (mat (n * A)) = e) ↔ (Band.point c).contains e := by
      rw [Band.point_iff]
      exact ⟨fun ⟨_,hn,he⟩ => (hc hn).trans he, fun he => ⟨g,h,(hc h).symm.trans he⟩⟩
    rw [and_iff_right hv,poissonBounds]
    by_cases hb : d.b ≠ 0
    · rw [if_pos hb]
      apply point
      intro n hn
      rw [decoded_map hn hb,mat_mul]
    rw [if_neg hb]
    by_cases hi : d.independent
    · rw [if_pos hi]
      apply point
      intro n hn
      rw [pair_metric hn hi, ← metric_mul]
      rfl
    rw [if_neg hi]
    have hd := (d.pulled A g).trans (projected h).2.1
    refine Iff.trans ?_ (Poisson.oriented_range p (material_pd h A) (det_pos (g*A)) hd e)
    constructor
    · rintro ⟨n,hn,he⟩
      exact ⟨mat (n*A),det_pos _,(d.pulled A n).trans (projected hn).2.1,he⟩
    · rintro ⟨M,hm,hD,he⟩
      let n := liftMap M hm * A⁻¹
      have eq : mat (n*A) = M := by unfold n; rw [inv_mul_cancel_right, mat_lift]
      refine ⟨n,(residual_fits_iff h (not_ne_iff.mp hb) hi n).mpr ?_, by rwa [eq]⟩
      rwa [← d.pulled A n,eq]
  · exact ⟨fun ⟨g,h,_⟩ => (hv (d.exists_iff.mp ⟨g,h⟩)).elim, fun h => (hv h.1).elim⟩

/-- An admissible Poisson ratio can change the energy without changing
whether the readings determine it. -/
theorem poisson_unique_iff :
    (∃! e, ∃ g, d.fits g ∧ Poisson.cost p (mat (g * A)) = e) ↔
      d.valid ∧ d.exactCost A := by
  simp only [d.poisson_costs_iff p A]
  by_cases hv : d.valid
  · obtain ⟨g,h⟩ := d.exists_iff.mpr hv
    have he := ((d.poisson_costs_iff p A _).mp ⟨g,h,rfl⟩).2
    have ho := he.1.trans he.2
    have collapse : (d.poissonBounds p A).lo = (d.poissonBounds p A).hi ↔ d.exactCost A := by
      by_cases hb : d.b ≠ 0
      · simp [poissonBounds,hb,Band.point,exactCost]
      by_cases hi : d.independent
      · simp [poissonBounds,hb,hi,Band.point,exactCost]
      rw [poissonBounds,if_neg hb,if_neg hi]
      simp only [exactCost,hb,hi,false_or]
      exact Poisson.endpoints_eq_iff p (material_pd h A) (det_pos (g*A))
        ((d.pulled A g).trans (projected h).2.1)
    constructor
    · rintro ⟨e,_,hu⟩
      exact ⟨hv,collapse.mp ((hu _ ⟨hv,le_rfl,ho⟩).trans (hu _ ⟨hv,ho,le_rfl⟩).symm)⟩
    · rintro ⟨_,hex⟩
      have eq := collapse.mpr hex
      refine ⟨(d.poissonBounds p A).lo,⟨hv,le_rfl,eq.le⟩,?_⟩
      exact fun _ hh => le_antisymm (hh.2.2.trans eq.ge) hh.2.1
  · simp [hv,ExistsUnique]

end DARC.Optimisation.Evidence
