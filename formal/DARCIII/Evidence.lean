import DARCIII.Range
import DARCII.Fibre

/-!
# Exact membrane costs of a pair of raw readings

The inputs are the Part II observations and calibrations. A separate
positive map A fixes the material metric at the first observation. It
is supplied by mechanics. Relative optical motion alone cannot replace it.
-/

noncomputable section
open Matrix
namespace DARC.Optimisation
open Optics Optics.Symmetry Optics.Signed

/-- The optics record contains no trial motion and no elastic parameters. -/
structure Evidence where
  p : Pose
  q : Pose
  i : Rig
  j : Rig
  k : SpecMeter
  x : V3
  y : V3
  r : Signed.Reading
  t : Signed.Reading

structure Band where
  lo : ℝ
  hi : ℝ

def Band.point (e : ℝ) : Band := ⟨e,e⟩
def Band.contains (b : Band) (e : ℝ) : Prop := b.lo ≤ e ∧ e ≤ b.hi

theorem Band.point_iff (c e : ℝ) : (Band.point c).contains e ↔ c = e :=
  ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le,h.ge⟩⟩

def work (A g : Motion) := cost (mat (g * A))

namespace Evidence

variable (d : Evidence)

def fits (g : Motion) := FitsReading d.p d.q d.i d.j d.k d.x d.y d.r d.t g

/-- Includes reprojection, absolute calibration and joint compatibility. -/
def valid : Prop := ∃ v : Validated d.i d.j d.k d.r d.t, v.compatible

theorem exists_iff : (∃ g, d.fits g) ↔ d.valid :=
  optical_existence_iff d.p d.q d.i d.j d.k d.x d.y d.r d.t

def C := front (d.i.covariance d.r.rays)
def K := initialK d.k d.r
def D := front (d.j.covariance d.t.rays)
def L := correctedL d.k d.r d.t
def a := readArea d.r d.t
def b := mixedColumn (d.i.covariance d.r.rays)
def decoded := readMotion d.i d.j d.r.rays d.t.rays
def independent : Prop := (instrument d.C d.K).det ≠ 0

/-- Starting footprint in material coordinates. -/
def material (A : Motion) := spread (mat A⁻¹) d.C

def pairCost (A : Motion) :=
  density ((mat A)ᵀ * metricOfPair d.C d.K d.D d.L d.a * mat A)

def residual (A : Motion) : Band :=
  ⟨lower (stats (d.material A)) (stats d.D),upper (stats (d.material A)) (stats d.D)⟩

/-- Use only on valid records. Both singleton branches can have different
interpretations: a signed motion, or only a recovered metric. -/
def bounds (A : Motion) : Band := by
  classical
  exact if d.b ≠ 0 then Band.point (cost (d.decoded * mat A))
    else if d.independent then Band.point (d.pairCost A)
    else d.residual A

/-- A data test, with no quantification over motions. -/
def exactCost (A : Motion) : Prop :=
  d.b ≠ 0 ∨ d.independent ∨ (stats (d.material A)).disc = 0 ∨ (stats d.D).disc = 0

variable {d} {g : Motion}

theorem validated (h : d.fits g) : Validated d.i d.j d.k d.r d.t := by
  obtain ⟨_,_,_,e⟩ := h
  exact validated_of_coupled e

theorem projected (h : d.fits g) : Joint.fits d.C d.K d.D d.L d.a (mat g) := by
  obtain ⟨_,_,_,e⟩ := h
  exact coupled_part_one e

theorem pulled (d : Evidence) (A g : Motion) :
    spread (mat (g * A)) (d.material A) = spread (mat g) d.C := by
  rw [material, spread_compose, ← mat_mul, mul_inv_cancel_right]

theorem material_pd (h : d.fits g) (A : Motion) : (d.material A).PosDef :=
  spread_pd (det_pos A⁻¹) (front_pd (validated h).spatial.1.1)

/-- Reconstruction of the two tensors used by any metric energy. -/
theorem decoded_map (h : d.fits g) (hb : d.b ≠ 0) :
    d.decoded = mat g := by
  obtain ⟨_,_,_,e⟩ := h
  exact map_of_explanation e.1 hb

theorem pair_metric (h : d.fits g) (hi : d.independent) :
    metricOfPair d.C d.K d.D d.L d.a = metric g := by
  have v := validated h
  obtain ⟨ha,hc,hk⟩ := projected h
  have hm := metric_of_pair (det_pos g) (front_pd v.spatial.1.1) v.first hi
  change metricOfPair d.C d.K (spread (mat g) d.C) (spread (mat g) d.K) (mat g).det =
    metric g at hm
  rw [hc,hk,ha] at hm
  exact hm

theorem decoded_cost (h : d.fits g) (hb : d.b ≠ 0) (A : Motion) :
    cost (d.decoded * mat A) = work A g := by
  rw [decoded_map h hb, work, mat_mul]

theorem pair_cost (h : d.fits g) (hi : d.independent) (A : Motion) :
    d.pairCost A = work A g := by
  rw [pairCost, pair_metric h hi, ← metric_mul]
  rfl

/-- In the residual case a *single* congruence is both necessary and
sufficient, even when the original record contains angular measurements. -/
theorem residual_fits_iff (h : d.fits g) (hb : d.b = 0) (hi : ¬d.independent) (n : Motion) :
    d.fits n ↔ spread (mat n) d.C = d.D := by
  refine ⟨fun hn => (projected hn).2.1, fun hn => ?_⟩
  have v := validated h
  have hc : d.C.PosDef := front_pd v.spatial.1.1
  obtain ⟨s,_,hs⟩ := (singular_iff hc v.first).mp (not_ne_iff.mp hi)
  change d.K = s • d.C at hs
  have hz : tag d.i d.r = 0 := (direction_zero_iff v.spatial.1.1).mpr hb
  obtain ⟨⟨ha,hm,hk⟩,ht⟩ := (v.fits_iff d.p d.q d.x d.y g).mp h
  rw [hz,mulVec_zero] at ht
  change spread (mat g) d.C = d.D at hm
  have hd : (mat n).det = (mat g).det := by
    have hend := congrArg Matrix.det (hn.trans hm.symm)
    rw [Joint.determinant, Joint.determinant] at hend
    have he := mul_right_cancel₀ hc.det_pos.ne' hend
    nlinarith [det_pos n,det_pos g]
  apply (v.fits_iff d.p d.q d.x d.y n).mpr
  refine ⟨⟨hd.trans ha,hn,?_⟩,by rw [hz,mulVec_zero]; exact ht⟩
  change spread (mat n) d.K = _
  change spread (mat g) d.K = _ at hk
  rw [← hk,hs]
  simp only [spread, Matrix.mul_smul, Matrix.smul_mul]
  exact congrArg (s • ·) (hn.trans hm.symm)

private theorem residual_costs (h : d.fits g) (hb : d.b = 0) (hi : ¬d.independent)
    (A : Motion) (e : ℝ) :
    (∃ n, d.fits n ∧ work A n = e) ↔ (d.residual A).contains e := by
  have hd := (d.pulled A g).trans (projected h).2.1
  have hiff := oriented_range (material_pd h A) (det_pos (g*A)) hd e
  refine Iff.trans ?_ hiff
  constructor
  · rintro ⟨n,hn,he⟩
    exact ⟨mat (n*A),det_pos _,(d.pulled A n).trans (projected hn).2.1,he⟩
  · rintro ⟨M,hm,hD,he⟩
    let n := liftMap M hm * A⁻¹
    have eq : mat (n*A) = M := by unfold n; rw [inv_mul_cancel_right, mat_lift]
    refine ⟨n,(residual_fits_iff h hb hi n).mpr ?_, by rwa [work,eq]⟩
    rwa [← d.pulled A n,eq]

private theorem singleton {A : Motion} {c : ℝ} (h : d.fits g)
    (hc : ∀ {n}, d.fits n → c = work A n) (e : ℝ) :
    (∃ n, d.fits n ∧ work A n = e) ↔ (Band.point c).contains e := by
  rw [Band.point_iff]
  exact ⟨fun ⟨_,hn,he⟩ => (hc hn).trans he, fun he => ⟨g,h,(hc h).symm.trans he⟩⟩

/-- The complete image of the raw optical fibre under the membrane law.
Invalid measurements have an empty image. On valid data every enclosed
value has a witness satisfying every original instrument equation. -/
theorem raw_costs_iff (d : Evidence) (A : Motion) (e : ℝ) :
    (∃ g, d.fits g ∧ work A g = e) ↔ d.valid ∧ (d.bounds A).contains e := by
  by_cases hv : d.valid
  · obtain ⟨g,h⟩ := d.exists_iff.mpr hv
    rw [and_iff_right hv,bounds]
    by_cases hb : d.b ≠ 0
    · rw [if_pos hb]
      exact singleton h (fun hn => decoded_cost hn hb A) e
    rw [if_neg hb]
    by_cases hi : d.independent
    · rw [if_pos hi]
      exact singleton h (fun hn => pair_cost hn hi A) e
    rw [if_neg hi]
    exact residual_costs h (not_ne_iff.mp hb) hi A e
  · exact ⟨fun ⟨g,h,_⟩ => (hv (d.exists_iff.mp ⟨g,h⟩)).elim, fun h => (hv h.1).elim⟩

theorem contains_cost (h : d.fits g) (A : Motion) : (d.bounds A).contains (work A g) :=
  ((d.raw_costs_iff A _).mp ⟨g,h,rfl⟩).2

theorem ordered (hv : d.valid) (A : Motion) : (d.bounds A).lo ≤ (d.bounds A).hi := by
  obtain ⟨_,h⟩ := d.exists_iff.mpr hv
  exact (contains_cost h A).1.trans (contains_cost h A).2

/-- Knowing a scalar cost can require strictly less than knowing a map. -/
theorem exact_iff (hv : d.valid) (A : Motion) :
    (d.bounds A).lo = (d.bounds A).hi ↔ d.exactCost A := by
  obtain ⟨g,h⟩ := d.exists_iff.mpr hv
  by_cases hb : d.b ≠ 0
  · simp [bounds, hb, Band.point, exactCost]
  by_cases hi : d.independent
  · simp [bounds, hb, hi, Band.point, exactCost]
  rw [bounds,if_neg hb,if_neg hi]
  simp only [exactCost,hb,hi,false_or]
  exact endpoints_eq_iff (material_pd h A) (det_pos (g*A))
    ((d.pulled A g).trans (projected h).2.1)

/-- Direct, quantified formulation of observability for arbitrary data. -/
theorem unique_cost_iff (d : Evidence) (A : Motion) :
    (∃! e, ∃ g, d.fits g ∧ work A g = e) ↔ d.valid ∧ d.exactCost A := by
  simp only [d.raw_costs_iff A]
  constructor
  · rintro ⟨e,⟨hv,_⟩,hu⟩
    have h := ordered hv A
    exact ⟨hv,(exact_iff hv A).mp ((hu _ ⟨hv,le_rfl,h⟩).trans (hu _ ⟨hv,h,le_rfl⟩).symm)⟩
  · rintro ⟨hv,he⟩
    have eq := (exact_iff hv A).mpr he
    refine ⟨(d.bounds A).lo,⟨hv,le_rfl,eq.le⟩,?_⟩
    exact fun _ h => le_antisymm (h.2.2.trans eq.ge) h.2.1

/-- If the material calibration is entirely unconstrained, *even a fixed
signed relative motion* permits every nonnegative absolute trial cost.
The optical experiment includes no constitutive prior tying A to C or K. -/
theorem no_reference_iff (d : Evidence) (g : Motion) (e : ℝ) :
    (∃ A : Motion, d.fits g ∧ work A g = e) ↔ d.fits g ∧ 0 ≤ e := by
  constructor
  · rintro ⟨A,hg,rfl⟩
    exact ⟨hg,cost_nonneg _⟩
  · rintro ⟨hg,he⟩
    obtain ⟨N,hn,hc⟩ := (cost_range e).mpr he
    exact ⟨g⁻¹ * liftMap N hn,hg,by rwa [work,mul_inv_cancel_left,mat_lift]⟩

end Evidence
end DARC.Optimisation
