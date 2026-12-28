import DARCII.Instrument
import DARCII.Augmented

/-!
# Signed optical reconstruction in arbitrary oriented observer frames

The inverse sees only two triples of opacity samples and detector
calibrations. The poses are needed to express the map in world axes.
The same isolated patch is identified and centred independently in each
detector. Its absolute translation is not supplied to the decoder.
-/

noncomputable section
open Matrix Real
namespace DARC.Optics.Signed
open DARC.Optics.Symmetry

def worldStep (p q : Pose) (M : Cov2) (s : ℝ) : Cov3 :=
  q.axes * block M s * p.axesᵀ

theorem world_det (p q : Pose) (M : Cov2) (s : ℝ) :
    (worldStep p q M s).det = M.det * s := by
  rw [worldStep, det_mul, det_mul, det_transpose, p.oriented, q.oriented,
    block_det, one_mul, mul_one]

theorem world_positive (p q : Pose) {M : Cov2} {s : ℝ} (hm : 0 < M.det) (hs : 0 < s) :
    0 < (worldStep p q M s).det := by rw [world_det]; exact mul_pos hm hs

theorem world_carry (p q : Pose) (M : Cov2) (s : ℝ) (S : Cov3) :
    carry (worldStep p q M s) S = carry q.axes (advanceCov M s (localCov p S)) := by
  simp only [advanceCov, carry, worldStep, localCov, transpose_mul,
    transpose_transpose, Matrix.mul_assoc]

theorem world_components (p q : Pose) (M : Cov2) (s : ℝ) (S : Cov3) :
    localCov q (carry (worldStep p q M s) S) = advanceCov M s (localCov p S) := by
  rw [world_carry, local_world]

def materialMap (S T : Cov3) : Cov2 :=
  decode (front S) (front T) (direction S) (direction T)

def readMotion (i j : Rig) (r t : Scan) : Cov2 :=
  materialMap (i.covariance r) (j.covariance t)

def readBulk (i j : Rig) (r t : Scan) : ℝ :=
  readStretch (i.covariance r) (j.covariance t)

def readWorld (p q : Pose) (i j : Rig) (r t : Scan) : Cov3 :=
  worldStep p q (readMotion i j r t) (readBulk i j r t)

/-- End-to-end recovery. Weights can differ here since the inverse uses
within-view attenuation ratios. Conservation is imposed in Explains below. -/
theorem optical_reconstruction (p q : Pose) (i j : Rig) (x y : V3)
    {S : Cov3} (hs : S.PosDef) (hb : mixedColumn (localCov p S) ≠ 0)
    {M : Cov2} {s w w' : ℝ} (hm : 0 < M.det) (ht : 0 < s) (hw : 0 < w) (hw' : 0 < w') :
    let A := worldStep p q M s
    let r := i.measure p w S x
    let t := j.measure q w' (carry A S) y
    readMotion i j r t = M ∧ readBulk i j r t = s ∧ readWorld p q i j r t = A := by
  have hp := carry_pd hs (world_positive p q hm ht)
  have hc : (localCov p S).PosDef := p.rotated_pd hs
  dsimp only
  simp only [readWorld, readMotion, readBulk, i.recovered p hw hs, j.recovered q hw' hp,
    world_components, materialMap, decode_covariance hc hb hm ht, stretch_advance hc M ht,
    and_self]

/-- A physical witness uses a single conserved extinction weight. The two
world centres are independent. The positive normal stretch is an unknown. -/
def Explains (p q : Pose) (i j : Rig) (x y : V3) (r t : Scan)
    (g : Motion) (s : ℝ) : Prop :=
  0 < s ∧ ∃ (S : Cov3) (w : ℝ), S.PosDef ∧ 0 < w ∧
    i.measure p w S x = r ∧ j.measure q w (carry (worldStep p q (mat g) s) S) y = t

def ValidPair (i j : Rig) (r t : Scan) : Prop :=
  i.Valid r ∧ j.Valid t ∧ i.weight r = j.weight t

/-- The physical quantifiers over world covariance and extinction weight
can be eliminated using the two observed scans. -/
theorem explains_iff (p q : Pose) (i j : Rig) (x y : V3) (r t : Scan)
    (g : Motion) (s : ℝ) :
    Explains p q i j x y r t g s ↔ ValidPair i j r t ∧ 0 < s ∧
      advanceCov (mat g) s (i.covariance r) = j.covariance t := by
  constructor
  · rintro ⟨h, S, w, hs, hw, rfl, rfl⟩
    have hp := carry_pd hs (world_positive p q (det_pos g) h)
    refine ⟨⟨i.valid_measure p hw hs x, j.valid_measure q hw hp y, ?_⟩, h, ?_⟩
    · rw [i.weight_recovered p hw hs, j.weight_recovered q hw hp]
    · rw [i.recovered p hw hs, j.recovered q hw hp, world_components]
  · rintro ⟨⟨hr,ht,hw⟩,h,e⟩
    obtain ⟨hs,he⟩ := i.realise p x hr
    refine ⟨h,_,_,hs,hr.2.1,he,?_⟩
    rw [world_carry, local_world, e, hw]
    exact (j.realise q y ht).2

theorem fits_rays_iff (p q : Pose) (i j : Rig) (x y : V3) (r t : Scan)
    (g : Motion) :
    (∃ s : ℝ, Explains p q i j x y r t g s) ↔
      ValidPair i j r t ∧ spread (mat g) (front (i.covariance r)) = front (j.covariance t) ∧
      mat g *ᵥ direction (i.covariance r) = direction (j.covariance t) := by
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨hpair,hp,e⟩ := (explains_iff p q i j x y r t g s).mp h
    exact ⟨hpair, (exists_advance_iff hpair.1.1 hpair.2.1.1 (det_pos g)).mp ⟨s,hp,e⟩⟩
  · rintro ⟨hpair,he⟩
    obtain ⟨s,hp,e⟩ := (exists_advance_iff hpair.1.1 hpair.2.1.1 (det_pos g)).mpr he
    exact ⟨s, (explains_iff p q i j x y r t g s).mpr ⟨hpair,hp,e⟩⟩

theorem bulk_of_explanation {p q : Pose} {i j : Rig} {x y : V3} {r t : Scan}
    {g : Motion} {s : ℝ} (h : Explains p q i j x y r t g s) :
    readBulk i j r t = s := by
  obtain ⟨hv,hp,e⟩ := (explains_iff p q i j x y r t g s).mp h
  exact ((advance_iff hv.1.1 hv.2.1.1 (det_pos g) hp).mp e).2.2.symm

theorem map_of_explanation {p q : Pose} {i j : Rig} {x y : V3} {r t : Scan}
    {g : Motion} {s : ℝ} (h : Explains p q i j x y r t g s)
    (hb : mixedColumn (i.covariance r) ≠ 0) : readMotion i j r t = mat g := by
  obtain ⟨hv,hp,e⟩ := (explains_iff p q i j x y r t g s).mp h
  rw [readMotion, ← e]
  exact decode_covariance hv.1.1 hb (det_pos g) hp

/-- A physically realisable scan with zero correlation has a second
explanation at exactly the same positive normal stretch. -/
theorem reverse_explanation {p q : Pose} {i j : Rig} {x y : V3} {r t : Scan}
    {g : Motion} {s : ℝ} (h : Explains p q i j x y r t g s)
    (hb : mixedColumn (i.covariance r) = 0) :
    Explains p q i j x y r t (g * halfTurn) s ∧ g * halfTurn ≠ g := by
  obtain ⟨hv,hp,e⟩ := (explains_iff p q i j x y r t g s).mp h
  constructor
  · rw [explains_iff, reverse_mat, zero_mixed_reversal hv.1.1 hb]
    exact ⟨hv,hp,e⟩
  · intro eq
    exact halfTurn_ne_one (mul_left_cancel (eq.trans (mul_one g).symm))

def radiusMatch (S T : Cov3) : Prop :=
  radiusSq (front T) (direction T) = radiusSq (front S) (direction S)

/-- This criterion is a predicate on the input readings, with no candidate
deformation or estimated physical parameter as an argument. -/
def Accepts (i j : Rig) (r t : Scan) : Prop :=
  ValidPair i j r t ∧ mixedColumn (i.covariance r) ≠ 0 ∧
    radiusMatch (i.covariance r) (j.covariance t)

theorem accepted_map {i j : Rig} {r t : Scan} (h : Accepts i j r t) :
    0 < (readMotion i j r t).det ∧ 0 < readBulk i j r t ∧
      advanceCov (readMotion i j r t) (readBulk i j r t) (i.covariance r) = j.covariance t := by
  have hs := h.1.1.1
  have ht := h.1.2.1.1
  have hu := mt (direction_zero_iff hs).mp h.2.1
  have he : radiusSq (front (j.covariance t)) (direction (j.covariance t)) =
      radiusSq (front (i.covariance r)) (direction (i.covariance r)) := h.2.2
  obtain ⟨hm,hc,hb⟩ := decode_fits (front_pd hs) (front_pd ht) hu he
  have hp := stretch_positive hs ht
  exact ⟨hm,hp,(advance_iff hs ht hm hp).mpr ⟨hc,hb,rfl⟩⟩

/-- Every accepted pair has the indicated explicit witness, at any registered
positions and with any oriented observer frames. -/
theorem realise_accepted (p q : Pose) (x y : V3)
    {i j : Rig} {r t : Scan} (h : Accepts i j r t) :
    Explains p q i j x y r t (liftMap _ (accepted_map h).1) (readBulk i j r t) :=
  (explains_iff _ _ _ _ _ _ _ _ _ _).mpr ⟨h.1,(accepted_map h).2⟩

/-- Unconditional existence and uniqueness over the raw spatial measurements.
An arbitrary invalid or incompatible pair never passes the test. -/
theorem raw_unique_iff (p q : Pose) (i j : Rig) (x y : V3) (r t : Scan) :
    (∃! g : Motion, ∃ s : ℝ, Explains p q i j x y r t g s) ↔ Accepts i j r t := by
  constructor
  · rintro ⟨g,⟨s,he⟩,unique⟩
    obtain ⟨hv,hc,ht⟩ := (fits_rays_iff p q i j x y r t g).mp ⟨s,he⟩
    refine ⟨hv,?_,?_⟩
    · intro hb
      obtain ⟨hrev,hne⟩ := reverse_explanation he hb
      exact hne (unique _ ⟨s,hrev⟩)
    · unfold radiusMatch
      rw [← hc, ← ht, radius_transport (front_pd hv.1.1) (det_pos g)]
  · intro h
    refine ⟨_,⟨_,realise_accepted p q x y h⟩,?_⟩
    rintro n ⟨s,he⟩
    exact mat_injective (map_of_explanation he h.2.1).symm

/-- A stronger conclusion for an accepted pair. It characterises all witnesses
including the unknown normal stretch, even if the world centres are different. -/
theorem accepted_iff_parameters (p q : Pose) (x y : V3) {i j : Rig} {r t : Scan}
    (h : Accepts i j r t) (g : Motion) (s : ℝ) :
    Explains p q i j x y r t g s ↔ mat g = readMotion i j r t ∧ s = readBulk i j r t := by
  constructor
  · intro e
    exact ⟨(map_of_explanation e h.2.1).symm, (bulk_of_explanation e).symm⟩
  · rintro ⟨hg,rfl⟩
    rw [explains_iff,hg]
    exact ⟨h.1,(accepted_map h).2⟩

end DARC.Optics.Signed
