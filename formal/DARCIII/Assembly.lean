import DARCIII.Registration

/-!
# From patch costs to a decision on independent optical explanations

The scalar R is held fixed. A Cartesian product of optical explanations is
an outer model: the patches might share mechanical degrees of freedom.
No step here glues a family of optical maps into a shell.
-/

noncomputable section
namespace DARC.Optimisation
open Optics.Symmetry

variable {L : Type} [Fintype L]

/-- Each coefficient is the product of quadrature weight and stiffness
in the mechanical application. The extinction weight is not a coefficient. -/
structure Batch (L : Type) where
  μ : Measure L
  z : L → Sample

namespace Batch

variable (B : Batch L)

def valid : Prop := ∀ i, (B.z i).data.valid
def fits (g : L → Motion) : Prop := ∀ i, (B.z i).data.fits (g i)
def precise : Prop := ∀ i, 0 < B.μ.weight i → (B.z i).precise

def total (R : ℝ) (e : L → ℝ) := R + integrate B.μ e
def base (R : ℝ) := B.total R fun i => (B.z i).base
def value (R : ℝ) (g : L → Motion) := B.total R fun i => (B.z i).trial (g i)
def band (R : ℝ) : Band :=
  ⟨B.total R (fun i => (B.z i).band.lo),B.total R (fun i => (B.z i).band.hi)⟩

theorem ordered (hv : B.valid) (R : ℝ) : (B.band R).lo ≤ (B.band R).hi :=
  add_le_add_left (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (Evidence.ordered (hv i) (B.z i).A) (B.μ.nonneg i)) R

private theorem interpolate {a b e : ℝ} (ha : a ≤ e) (hb : e ≤ b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ e = a + t * (b-a) := by
  rcases (ha.trans hb).eq_or_lt with h|h
  · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
  have hd := sub_pos.mpr h
  refine ⟨(e-a)/(b-a),div_nonneg (sub_nonneg.mpr ha) hd.le,
    (div_le_iff₀ hd).mpr (by linarith),?_⟩
  rw [div_mul_cancel₀ _ hd.ne']
  ring

private theorem linear (R t : ℝ) (a b : L → ℝ) :
    B.total R (fun i => a i + t * (b i - a i)) =
      B.total R a + t * (B.total R b - B.total R a) := by
  unfold total integrate
  simp only [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum,
    add_assoc, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Not only sharp bounds: every intermediate aggregate cost is attained
by some independent choice of motions. The right side contains no motions. -/
theorem totals_iff (R e : ℝ) :
    (∃ g, B.fits g ∧ B.value R g = e) ↔ B.valid ∧ (B.band R).contains e := by
  constructor
  · rintro ⟨g,hg,rfl⟩
    have he := fun i => Evidence.contains_cost (hg i) (B.z i).A
    refine ⟨fun i => (B.z i).data.exists_iff.mp ⟨g i,hg i⟩,?_,?_⟩
    · exact add_le_add_left (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (he i).1 (B.μ.nonneg i)) R
    · exact add_le_add_left (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (he i).2 (B.μ.nonneg i)) R
  · rintro ⟨hv,hl,hu⟩
    obtain ⟨t,ht,ht',rfl⟩ := interpolate hl hu
    let a := fun i => (B.z i).band.lo
    let b := fun i => (B.z i).band.hi
    have h : ∀ i, ∃ g, (B.z i).data.fits g ∧ (B.z i).trial g = a i + t * (b i-a i) := by
      intro i
      apply ((B.z i).data.raw_costs_iff (B.z i).A _).mpr
      have hs : 0 ≤ b i-a i := sub_nonneg.mpr (Evidence.ordered (hv i) (B.z i).A)
      refine ⟨hv i,le_add_of_nonneg_right (mul_nonneg ht hs),?_⟩
      change a i + t * (b i-a i) ≤ b i
      linarith [mul_le_of_le_one_left hs ht']
    choose g hg hw using h
    refine ⟨g,hg,?_⟩
    unfold value
    simp_rw [hw]
    exact B.linear R t a b

theorem width (R : ℝ) :
    (B.band R).hi - (B.band R).lo =
      ∑ i, B.μ.weight i * ((B.z i).band.hi - (B.z i).band.lo) := by
  simp only [band,total,integrate,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,mul_sub]

/-- An unobserved cost affects the decision only on positive coefficients.
Even zero-weight records must be valid in this model. -/
theorem exact_iff (hv : B.valid) (R : ℝ) :
    (B.band R).lo = (B.band R).hi ↔ B.precise := by
  have ho : ∀ i, 0 ≤ (B.z i).band.hi - (B.z i).band.lo :=
    fun i => sub_nonneg.mpr (Evidence.ordered (hv i) _)
  rw [eq_comm, ← sub_eq_zero, B.width, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (B.μ.nonneg i) (ho i))]
  constructor
  · intro h i hi
    exact (Evidence.exact_iff (hv i) _).mp (sub_eq_zero.mp
      ((mul_eq_zero.mp (h i (Finset.mem_univ i))).resolve_left hi.ne')).symm
  · intro h i _
    rcases (B.μ.nonneg i).eq_or_lt with he|hi
    · rw [← he,zero_mul]
    have eq : (B.z i).band.lo = (B.z i).band.hi :=
      (Evidence.exact_iff (hv i) _).mpr (h i hi)
    rw [eq,sub_self,mul_zero]

/-- Possible acceptance is witnessed at the lower endpoint. -/
theorem possible_iff (R budget : ℝ) :
    (∃ g, B.fits g ∧ B.value R g ≤ budget) ↔ B.valid ∧ (B.band R).lo ≤ budget := by
  constructor
  · rintro ⟨g,hg,h⟩
    obtain ⟨hv,hl,_⟩ := (B.totals_iff R _).mp ⟨g,hg,rfl⟩
    exact ⟨hv,hl.trans h⟩
  · rintro ⟨hv,h⟩
    obtain ⟨g,hg,he⟩ := (B.totals_iff R _).mpr ⟨hv,le_rfl,B.ordered hv R⟩
    exact ⟨g,hg,he.le.trans h⟩

/-- Worst-case acceptance. The existence clause prevents vacuous success
on an inconsistent or miscalibrated record with no explanation. -/
theorem robust_iff (R budget : ℝ) :
    ((∃ g, B.fits g) ∧ ∀ g, B.fits g → B.value R g ≤ budget) ↔
      B.valid ∧ (B.band R).hi ≤ budget := by
  constructor
  · rintro ⟨⟨g,hg⟩,h⟩
    have hv := ((B.totals_iff R _).mp ⟨g,hg,rfl⟩).1
    obtain ⟨n,hn,he⟩ := (B.totals_iff R _).mpr ⟨hv,B.ordered hv R,le_rfl⟩
    exact ⟨hv,he.ge.trans (h n hn)⟩
  · rintro ⟨hv,h⟩
    obtain ⟨g,hg,_⟩ := (B.totals_iff R _).mpr ⟨hv,B.ordered hv R,le_rfl⟩
    exact ⟨⟨g,hg⟩, fun n hn => ((B.totals_iff R _).mp ⟨n,hn,rfl⟩).2.2.trans h⟩

/-- The intermediate region is a real decision ambiguity in the product
model. Either verdict has a complete raw explanation. -/
theorem divided_iff (R budget : ℝ) :
    ((∃ g, B.fits g ∧ B.value R g ≤ budget) ∧ (∃ g, B.fits g ∧ budget < B.value R g)) ↔
      B.valid ∧ (B.band R).lo ≤ budget ∧ budget < (B.band R).hi := by
  rw [B.possible_iff]
  constructor
  · rintro ⟨⟨hv,h⟩,g,hg,hb⟩
    exact ⟨hv,h,hb.trans_le ((B.totals_iff R _).mp ⟨g,hg,rfl⟩).2.2⟩
  · rintro ⟨hv,h,hb⟩
    obtain ⟨g,hg,he⟩ := (B.totals_iff R _).mpr ⟨hv,B.ordered hv R,le_rfl⟩
    exact ⟨⟨hv,h⟩,g,hg,hb.trans_eq he.symm⟩

end Batch
end DARC.Optimisation
