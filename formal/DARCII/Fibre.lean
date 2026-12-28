import DARCII.Correspondence

/-!
# The entire fibre of the raw optical measurements

First check the two instruments separately, including absolute angular
samples. The remaining constraint is exactly the augmented action.
This also covers arbitrary inputs with no physical explanation and
admissible inputs whose signed motion is ambiguous.
-/

noncomputable section
open Matrix MulAction Real
namespace DARC.Optics.Signed
open DARC.Optics.Symmetry

def finalK (k : SpecMeter) (t : Reading) : Cov2 :=
  readPrecision k.step t.glints.pairs (fun i => (k.after i).oblique / (k.after i).normal)

def tag (i : Rig) (r : Reading) := direction (i.covariance r.rays)

/-- Local sensor tests, including a common extinction weight. The two
angular covariances are recovered independently, then reprojected. -/
structure Validated (i j : Rig) (k : SpecMeter) (r t : Reading) : Prop where
  spatial : ValidPair i j r.rays t.rays
  first : (initialK k r).PosDef
  last : (finalK k t).PosDef
  relief : 0 < readRelief r t
  before : r.glints = reflectAt k k.before (initialK k r)⁻¹
  after : t.glints = reflectAt k k.after (finalK k t)⁻¹

def FitsReading (p q : Pose) (i j : Rig) (k : SpecMeter) (x y : V3)
    (r t : Reading) (g : Motion) :=
  ∃ (s h : ℝ) (P : Cov2), Coupled p q i j k x y r t g s h P

variable {p q : Pose} {i j : Rig} {k : SpecMeter} {x y : V3} {r t : Reading}
  {g : Motion} {s h : ℝ} {P : Cov2}

private theorem twice {A : Cov2} (ha : A.PosDef) : A⁻¹⁻¹ = A :=
  nonsing_inv_nonsing_inv A (isUnit_iff_ne_zero.mpr ha.det_pos.ne')

theorem validated_of_coupled (e : Coupled p q i j k x y r t g s h P) :
    Validated i j k r t := by
  obtain ⟨hi,_,_,_⟩ := coupled_calibration e
  have hf : finalK k t = (roughness (mat g) h P)⁻¹ := by
    rw [finalK,e.2.2.2.2]
    exact precision_eq k.step_pos (roughness_pd (det_pos g) e.2.2.1 e.2.1) k.after
  have hd := roughness_pd (det_pos g) e.2.2.1 e.2.1
  obtain ⟨_,hh,_⟩ := optical_parameters e
  exact ⟨((explains_iff _ _ _ _ _ _ _ _ _ _).mp e.1).1,
    hi.symm ▸ e.2.1.inv, hf.symm ▸ hd.inv, hh.symm ▸ e.2.2.1,
    by rw [hi,twice e.2.1]; exact e.2.2.2.1,
    by rw [hf,twice hd]; exact e.2.2.2.2⟩

namespace Validated

variable (v : Validated i j k r t)

def source (v : Validated i j k r t) : Forms :=
  ⟨front (i.covariance r.rays), initialK k r, front_pd v.spatial.1.1, v.first⟩

def target (v : Validated i j k r t) : Forms :=
  ⟨front (j.covariance t.rays), (readRelief r t)^2 • finalK k t,
    front_pd v.spatial.2.1.1, v.last.smul (pow_pos v.relief 2)⟩

/-- Direct calibration and the paired-ratio calculation give the same form. -/
theorem target_eq : v.target.K = correctedL k r t := by
  have hz : (readRelief r t)^2 = reliefSq r t :=
    Real.sq_sqrt (Real.sqrt_pos.mp v.relief).le
  change (readRelief r t)^2 • finalK k t = _
  rw [hz, correctedL]
  have ea : r.glints.pairs = measurePairs k.step (initialK k r)⁻¹ k.before :=
    congrArg Glints.pairs v.before
  have eb : t.glints.pairs = measurePairs k.step (finalK k t)⁻¹ k.after :=
    congrArg Glints.pairs v.after
  rw [ea,eb]
  have hq := update_eq k.step_pos v.first.inv v.last.inv k.before k.after k.stable
  rw [twice v.first,twice v.last] at hq
  rw [hq]

theorem fits_iff (p q : Pose) (x y : V3) (g : Motion) :
    FitsReading p q i j k x y r t g ↔
      Joint.fits v.source.C v.source.K v.target.C v.target.K (readArea r t) (mat g) ∧
      mat g *ᵥ tag i r = tag j t := by
  constructor
  · rintro ⟨s,h,P,e⟩
    refine ⟨?_, ((fits_rays_iff _ _ _ _ _ _ _ _ _).mp ⟨s,e.1⟩).2.2⟩
    rw [v.target_eq]
    exact coupled_part_one e
  · rintro ⟨⟨_,hc,hk⟩,hu⟩
    obtain ⟨s,he⟩ := (fits_rays_iff p q i j x y r.rays t.rays g).mpr
      ⟨v.spatial,hc,hu⟩
    have eq : roughness (mat g) (readRelief r t) (initialK k r)⁻¹ = (finalK k t)⁻¹ := by
      have hq := precision_change (det_pos g) v.relief (initialK k r)⁻¹
      rw [twice v.first] at hq
      have hprec : (roughness (mat g) (readRelief r t) (initialK k r)⁻¹)⁻¹ = finalK k t :=
        smul_right_injective Cov2 (pow_ne_zero 2 v.relief.ne') (hq.trans hk)
      rw [← hprec, twice (roughness_pd (det_pos g) v.relief v.first.inv)]
    exact ⟨s,readRelief r t,(initialK k r)⁻¹,he,v.first.inv,v.relief,v.before,
      by rw [eq]; exact v.after⟩

/-- The abstract intersection computes the whole physical fibre. -/
theorem optical_fibre (e : FitsReading p q i j k x y r t g) :
    {n : Motion | FitsReading p q i j k x y r t n} =
      (fun a : Motion => g*a) ''
        (↑(stabilizer Motion v.source ⊓ stabilizer Motion (Arrow.mk (tag i r))) : Set Motion) := by
  have fit := (v.fits_iff p q x y g).mp e
  have a := (fits_iff_action g v.source v.target (readArea r t)).mp fit.1
  have b := (arrow_eq_iff g (tag i r) (tag j t)).mpr fit.2
  have eq := joint_fibre a b
  rw [reading_stabiliser] at eq
  rw [← eq]
  ext n
  simp only [Set.mem_setOf_eq, v.fits_iff, fits_iff_action, arrow_eq_iff]

/-- At zero mixed covariance the entire original stabiliser survives. -/
theorem untagged_fibre (e : FitsReading p q i j k x y r t g) (hz : tag i r = 0) :
    {n : Motion | FitsReading p q i j k x y r t n} =
      (fun a : Motion => g*a) '' (↑(stabilizer Motion v.source) : Set Motion) := by
  have h : stabilizer Motion v.source ≤ stabilizer Motion (Arrow.mk (tag i r)) := by
    intro n _
    rw [mem_stabilizer_iff,arrow_eq_iff,hz,mulVec_zero]
  rw [v.optical_fibre e,inf_eq_left.mpr h]

theorem two_maps (e : FitsReading p q i j k x y r t g) (hz : tag i r = 0)
    (hi : ¬ Proportional v.source) (n : Motion) :
    FitsReading p q i j k x y r t n ↔ n = g ∨ n = g * halfTurn := by
  change n ∈ {m : Motion | FitsReading p q i j k x y r t m} ↔ _
  rw [v.untagged_fibre e hz]
  constructor
  · rintro ⟨a,ha,rfl⟩
    rcases (independent_stabiliser hi a).mp ha with rfl|rfl
    · exact Or.inl (mul_one g)
    · exact Or.inr rfl
  · rintro (rfl|rfl)
    · exact ⟨1,Subgroup.one_mem _,mul_one n⟩
    · exact ⟨halfTurn,(independent_stabiliser hi _).mpr (Or.inr rfl),rfl⟩

theorem rotation_family (e : FitsReading p q i j k x y r t g) (hz : tag i r = 0)
    (hp : Proportional v.source) :
    {n : Motion | FitsReading p q i j k x y r t n} =
      (fun a : Motion => g*a) ''
        (↑(rotations.map (MulAut.conj (whiteningFrame v.source)).toMonoidHom) : Set Motion) := by
  rw [v.untagged_fibre e hz, proportional_stabiliser hp]

/-- A decision criterion in exact real arithmetic, without any unknown motion. -/
def compatible (v : Validated i j k r t) : Prop :=
  (tag i r = 0 ∧ tag j t = 0 ∧ 0 < readArea r t ∧
    Joint.checks v.source.C v.source.K v.target.C v.target.K (readArea r t)) ∨
  (tag i r ≠ 0 ∧ radiusSq v.target.C (tag j t) = radiusSq v.source.C (tag i r) ∧
    (readMotion i j r.rays t.rays).det = readArea r t ∧
    spread (readMotion i j r.rays t.rays) v.source.K = v.target.K)

theorem exists_iff (p q : Pose) (x y : V3) :
    (∃ g : Motion, FitsReading p q i j k x y r t g) ↔ v.compatible := by
  simp only [v.fits_iff]
  by_cases hz : tag i r = 0
  · simp only [compatible,hz,ne_eq,not_true_eq_false,false_and,true_and,or_false]
    exact zero_tag_compatible_iff v.source v.target _ _
  · have h := signed_correspondence v.source v.target (readArea r t) (tag i r) (tag j t)
    unfold compatible
    constructor
    · intro ex
      exact Or.inr (h.mp (nonzero_tag_unique hz ex))
    · rintro (bad|good)
      · exact (hz bad.1).elim
      · exact (h.mpr good).exists

end Validated

/-- All datasets, including invalid ones. No map, material covariance or
physical stretch is supplied as an input on the right-hand side. -/
theorem optical_existence_iff (p q : Pose) (i j : Rig) (k : SpecMeter)
    (x y : V3) (r t : Reading) :
    (∃ g : Motion, FitsReading p q i j k x y r t g) ↔
      ∃ v : Validated i j k r t, v.compatible := by
  constructor
  · rintro ⟨g,s,h,P,e⟩
    let v := validated_of_coupled e
    exact ⟨v,(v.exists_iff p q x y).mp ⟨g,s,h,P,e⟩⟩
  · rintro ⟨v,h⟩
    exact (v.exists_iff p q x y).mpr h
end DARC.Optics.Signed
