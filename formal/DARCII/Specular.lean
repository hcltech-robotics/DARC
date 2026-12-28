import DARCII.Reconstruction

/-!
# Angular checks and signed optical reconstruction

The three spatial views recover a signed map when the mixed column is
nonzero. Here the specular readings test that same map. Normal relief
and bulk thickness are distinct positive unknowns. The reference slope
covariance is also unknown. A calibrated instrument specifies its
positive incidence factors and the two sets of paired exposures.
-/

noncomputable section
open Matrix Real
namespace DARC.Optics.Signed
open DARC.Optics.Symmetry

structure SpecMeter where
  step : ℝ
  fresnel : ℝ
  before : Fin 3 → Exposure
  after : Fin 3 → Exposure
  step_pos : 0 < step
  fresnel_pos : 0 < fresnel
  stable : ∀ i, (after i).normal / (after i).oblique =
    (before i).normal / (before i).oblique

structure Glints where
  peak : ℝ
  pairs : Fin 3 → Pair

structure Reading where
  rays : Scan
  glints : Glints

def reflectAt (k : SpecMeter) (e : Fin 3 → Exposure) (P : Cov2) : Glints :=
  ⟨normalReturn P k.fresnel, measurePairs k.step P e⟩

def readArea (r t : Reading) : ℝ :=
  opticalArea r.rays.centre.centre t.rays.centre.centre

def reliefSq (r t : Reading) : ℝ :=
  readArea r t * r.glints.peak / t.glints.peak

def readRelief (r t : Reading) := √(reliefSq r t)

def initialK (k : SpecMeter) (r : Reading) : Cov2 :=
  readPrecision k.step r.glints.pairs (fun i => (k.before i).oblique / (k.before i).normal)

def correctedL (k : SpecMeter) (r t : Reading) : Cov2 :=
  reliefSq r t • updatePrecision k.step (initialK k r) r.glints.pairs t.glints.pairs

/-- A joint explanation predicts the raw BRDF samples, not only their ratios. -/
def Coupled (p q : Pose) (i j : Rig) (k : SpecMeter) (x y : V3)
    (r t : Reading) (g : Motion) (s h : ℝ) (P : Cov2) : Prop :=
  Explains p q i j x y r.rays t.rays g s ∧ P.PosDef ∧ 0 < h ∧
    r.glints = reflectAt k k.before P ∧
    t.glints = reflectAt k k.after (roughness (mat g) h P)

theorem valid_peak {i : Rig} {r : Scan} (hr : i.Valid r) :
    r.centre.centre = opacity (peakDepth (i.weight r) (front (i.covariance r))) :=
  congrArg (fun u : Scan => u.centre.centre) hr.2.2.symm

section
variable {p q : Pose} {i j : Rig} {k : SpecMeter} {x y : V3}
  {r t : Reading} {g : Motion} {s h : ℝ} {P : Cov2}

theorem spatial_peaks (e : Explains p q i j x y r.rays t.rays g s) :
    readArea r t =
      opticalArea (opacity (peakDepth (i.weight r.rays) (front (i.covariance r.rays))))
        (opacity (peakDepth (i.weight r.rays)
          (spread (mat g) (front (i.covariance r.rays))))) := by
  obtain ⟨hv,hc,_⟩ := (fits_rays_iff p q i j x y r.rays t.rays g).mp ⟨s,e⟩
  rw [readArea,valid_peak hv.1,valid_peak hv.2.1,← hv.2.2,← hc]

theorem coupled_calibration (e : Coupled p q i j k x y r t g s h P) :
    initialK k r = P⁻¹ ∧ readArea r t = (mat g).det ∧
      reliefSq r t = h^2 ∧ correctedL k r t = spread (mat g) P⁻¹ := by
  obtain ⟨he,hp,hh,hr,ht⟩ := e
  have hv := ((explains_iff _ _ _ _ _ _ _ _ _ _).mp he).1
  have hc := front_pd hv.1.1
  have hw := hv.1.2.1
  have hi : initialK k r = P⁻¹ := by
    rw [initialK,hr]
    exact precision_eq k.step_pos hp k.before
  have hz : reliefSq r t = h^2 := by
    rw [reliefSq, spatial_peaks he, hr, ht]
    exact height_from_signals (det_pos g) hc hp hh hw k.fresnel_pos
  refine ⟨hi,?_,hz,?_⟩
  · rw [spatial_peaks he]
    exact area_of_peaks (det_pos g) hc hw
  · rw [correctedL,hi,hz,hr,ht]
    change h^2 • updatePrecision k.step P⁻¹ (measurePairs k.step P k.before)
      (measurePairs k.step (roughness (mat g) h P) k.after) = _
    rw [update_eq k.step_pos hp (roughness_pd (det_pos g) hh hp) k.before k.after k.stable,
      precision_change (det_pos g) hh]

/-- The area and both calibrated forms agree with Part I in the same frame. -/
theorem coupled_part_one (e : Coupled p q i j k x y r t g s h P) :
    Joint.fits (front (i.covariance r.rays)) (initialK k r) (front (j.covariance t.rays))
      (correctedL k r t) (readArea r t) (mat g) := by
  obtain ⟨hk,ha,_,hl⟩ := coupled_calibration e
  have hc := ((fits_rays_iff _ _ _ _ _ _ _ _ _).mp ⟨s,e.1⟩).2.1
  exact ⟨ha.symm,hc,by rw [hk,hl]⟩

theorem optical_parameters (e : Coupled p q i j k x y r t g s h P) :
    (initialK k r)⁻¹ = P ∧ readRelief r t = h ∧ readBulk i j r.rays t.rays = s := by
  obtain ⟨hk,_,hz,_⟩ := coupled_calibration e
  rw [hk, readRelief, hz, Real.sqrt_sq e.2.2.1.le,
    nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr e.2.1.det_pos.ne')]
  exact ⟨rfl,rfl,bulk_of_explanation e.1⟩

theorem roughness_reversal {M : Cov2} (hm : 0 < M.det) (h : ℝ) (P : Cov2) :
    roughness (-M) h P = roughness M h P := by
  have hi : (-M)⁻¹ = -M⁻¹ := Matrix.inv_eq_right_inv (by
    rw [neg_mul_neg, mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hm.ne')])
  simp [roughness, slopeMap, spread, hi]

theorem coupled_reversal (e : Coupled p q i j k x y r t g s h P)
    (hb : mixedColumn (i.covariance r.rays) = 0) :
    Coupled p q i j k x y r t (g * halfTurn) s h P ∧ g * halfTurn ≠ g := by
  obtain ⟨hr,hn⟩ := reverse_explanation e.1 hb
  exact ⟨⟨hr,e.2.1,e.2.2.1,e.2.2.2.1,by
    rw [reverse_mat,roughness_reversal (det_pos g),e.2.2.2.2]⟩,hn⟩

end
/-- An exact, measurement-only test. The last two equalities check the
absolute angular data with supplied exposure factors. -/
def JointAccepts (i j : Rig) (k : SpecMeter) (r t : Reading) : Prop :=
  let M := readMotion i j r.rays t.rays
  let P := (initialK k r)⁻¹
  let h := readRelief r t
  Accepts i j r.rays t.rays ∧ P.PosDef ∧ 0 < h ∧
    r.glints = reflectAt k k.before P ∧ t.glints = reflectAt k k.after (roughness M h P)

theorem realise_joint (p q : Pose) (x y : V3) {i j : Rig} {k : SpecMeter} {r t : Reading}
    (h : JointAccepts i j k r t) :
    Coupled p q i j k x y r t (liftMap _ (accepted_map h.1).1)
      (readBulk i j r.rays t.rays) (readRelief r t) (initialK k r)⁻¹ :=
  ⟨realise_accepted p q x y h.1,h.2⟩

theorem accepts_of_coupled {p q : Pose} {i j : Rig} {k : SpecMeter} {x y : V3}
    {r t : Reading} {g : Motion} {s h : ℝ} {P : Cov2}
    (e : Coupled p q i j k x y r t g s h P)
    (hb : mixedColumn (i.covariance r.rays) ≠ 0) : JointAccepts i j k r t := by
  obtain ⟨hp,hh,_⟩ := optical_parameters e
  have hm := map_of_explanation e.1 hb
  have ok : Accepts i j r.rays t.rays := by
    apply (raw_unique_iff p q i j x y _ _).mp
    refine ⟨g,⟨s,e.1⟩,?_⟩
    rintro n ⟨u,he⟩
    exact mat_injective ((map_of_explanation he hb).symm.trans hm)
  dsimp only [JointAccepts]
  rw [hp,hh,hm]
  exact ⟨ok,e.2⟩

/-- Main equivalence for arbitrary raw spatial and specular readings.
All unknowns after the motion are existentially quantified on the left.
The right side uses only calibration and recorded numbers. -/
theorem coupled_unique_iff (p q : Pose) (i j : Rig) (k : SpecMeter) (x y : V3)
    (r t : Reading) :
    (∃! g : Motion, ∃ (s h : ℝ) (P : Cov2), Coupled p q i j k x y r t g s h P) ↔
      JointAccepts i j k r t := by
  constructor
  · rintro ⟨g,⟨s,h,P,e⟩,hu⟩
    apply accepts_of_coupled e
    intro hb
    obtain ⟨er,ne⟩ := coupled_reversal e hb
    exact ne (hu _ ⟨s,h,P,er⟩)
  · intro ok
    refine ⟨_,⟨_,_,_,realise_joint p q x y ok⟩,?_⟩
    rintro n ⟨s,h,P,e⟩
    exact mat_injective (map_of_explanation e.1 ok.1.2.1).symm

/-- The motion and the three remaining physical parameters have explicit
unique values. The predicate does not estimate the two centres. -/
theorem coupled_parameters_iff (p q : Pose) (x y : V3)
    {i j : Rig} {k : SpecMeter} {r t : Reading} (ok : JointAccepts i j k r t)
    (g : Motion) (s h : ℝ) (P : Cov2) :
    Coupled p q i j k x y r t g s h P ↔
      mat g = readMotion i j r.rays t.rays ∧ s = readBulk i j r.rays t.rays ∧
      h = readRelief r t ∧ P = (initialK k r)⁻¹ := by
  constructor
  · intro e
    obtain ⟨hp,hh,hs⟩ := optical_parameters e
    exact ⟨(map_of_explanation e.1 ok.1.2.1).symm,hs.symm,hh.symm,hp.symm⟩
  · rintro ⟨hg,rfl,rfl,rfl⟩
    have eq : g = liftMap _ (accepted_map ok.1).1 := mat_injective hg
    rw [eq]
    exact realise_joint p q x y ok

/-- Consequence for the original test suite, with no non-proportionality hypothesis. -/
theorem joint_checks {i j : Rig} {k : SpecMeter} {r t : Reading}
    (ok : JointAccepts i j k r t) :
    0 < readArea r t ∧ Joint.checks (front (i.covariance r.rays)) (initialK k r)
      (front (j.covariance t.rays)) (correctedL k r t) (readArea r t) := by
  let p : Pose := ⟨1,0, by simp,det_one⟩
  have hf := coupled_part_one (realise_joint p p 0 0 ok)
  exact ⟨hf.1 ▸ (accepted_map ok.1).1, Joint.checks_of_fit hf⟩

end DARC.Optics.Signed
