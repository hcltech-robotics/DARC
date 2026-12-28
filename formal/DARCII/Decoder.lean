import DARCII.Intersection

/-!
# An explicit decoder for a positive form and a directed vector

The first column is the measured vector. Complete it using the measured
form and the positive orientation. This frame transports by left
multiplication. Its inverse therefore recovers a signed map without a
choice of eigenvector, angle branch or solution of a search problem.
-/

noncomputable section
open Matrix MulAction Real
namespace DARC.Optics.Signed
open DARC.Optics.Symmetry

def columns (u v : Vec 2) : Cov2 := Matrix.of fun i => ![u i, v i]

theorem columns_mul (M : Cov2) (u v : Vec 2) :
    columns (M *ᵥ u) (M *ᵥ v) = M * columns u v := by
  ext i j
  fin_cases j <;> simp [columns, mul_apply, mulVec, dotProduct]

/-- A positive quarter-turn in the whitened footprint, in observer coordinates. -/
def mate (C : Cov2) (u : Vec 2) : Vec 2 :=
  -(√C.det)⁻¹ • ((C * quarter) *ᵥ u)

def adapted (C : Cov2) (u : Vec 2) : Cov2 := columns u (mate C u)

/-- An explicit function of four readings. Its inverse is used only for a nonzero source tag. -/
def decode (C D : Cov2) (u w : Vec 2) : Cov2 :=
  adapted D w * (adapted C u)⁻¹

theorem mate_transport {M C : Cov2} (hm : 0 < M.det) (u : Vec 2) :
    mate (spread M C) (M *ᵥ u) = M *ᵥ mate C u := by
  have e : spread M C * quarter * M = M.det • (M * (C * quarter)) := by
    rw [spread, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc Mᵀ, signed_area, Matrix.mul_smul, Matrix.mul_smul]
  rw [mate, mate, Joint.determinant, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm.le,
    mulVec_mulVec, e, smul_mulVec, smul_smul, mulVec_smul, mulVec_mulVec]
  congr 1
  rw [neg_mul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ hm.ne', mul_one]

theorem adapted_transport {M C : Cov2} (hm : 0 < M.det) (u : Vec 2) :
    adapted (spread M C) (M *ᵥ u) = M * adapted C u := by
  rw [adapted, adapted, mate_transport hm, columns_mul]

def whiten (C : Cov2) (u : Vec 2) := (chol C)⁻¹ *ᵥ u
def radiusSq (C : Cov2) (u : Vec 2) : ℝ := whiten C u ⬝ᵥ whiten C u

theorem unwhiten {C : Cov2} (hc : C.PosDef) (u : Vec 2) :
    chol C *ᵥ whiten C u = u := by
  rw [whiten, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
    (tangent_factor hc).1.ne'), one_mulVec]

theorem radius_formula {C : Cov2} (hc : C.PosDef) (u : Vec 2) :
    radiusSq C u = u ⬝ᵥ C⁻¹ *ᵥ u := by
  have e : C⁻¹ = ((chol C)⁻¹)ᵀ * (chol C)⁻¹ := by
    calc
      _ = (chol C * (chol C)ᵀ)⁻¹ := congrArg Inv.inv (tangent_factor hc).2.symm
      _ = _ := by rw [Matrix.mul_inv_rev, transpose_nonsing_inv]
  rw [e, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rfl

theorem radius_pos {C : Cov2} (hc : C.PosDef) {u : Vec 2} (hu : u ≠ 0) :
    0 < radiusSq C u := by
  rw [radius_formula hc]
  simpa using hc.inv.2 u hu

theorem adapted_one (p : Vec 2) :
    adapted 1 p = !![p 0, -p 1; p 1, p 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adapted, columns, mate, quarter, dotProduct, Fin.sum_univ_two]

theorem adapted_chol {C : Cov2} (hc : C.PosDef) (u : Vec 2) :
    adapted C u = chol C * adapted 1 (whiten C u) := by
  have eq : spread (chol C) 1 = C := by rw [spread, Matrix.mul_one, (tangent_factor hc).2]
  rw [← adapted_transport (tangent_factor hc).1, eq, unwhiten hc]

theorem adapted_det {C : Cov2} (hc : C.PosDef) (u : Vec 2) :
    (adapted C u).det = (chol C).det * radiusSq C u := by
  rw [adapted_chol hc, det_mul, adapted_one, det_fin_two]
  simp [radiusSq, dotProduct, Fin.sum_univ_two]

theorem adapted_positive {C : Cov2} (hc : C.PosDef) {u : Vec 2} (hu : u ≠ 0) :
    0 < (adapted C u).det := by
  rw [adapted_det hc]
  exact mul_pos (tangent_factor hc).1 (radius_pos hc hu)

theorem adapted_factor {C : Cov2} (hc : C.PosDef) (u : Vec 2) :
    spread (adapted C u) 1 = radiusSq C u • C := by
  have e (p : Vec 2) : spread (adapted 1 p) 1 = (p ⬝ᵥ p) • (1 : Cov2) := by
    rw [adapted_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [spread, mul_apply, dotProduct, Fin.sum_univ_two] <;> ring
  rw [adapted_chol hc, ← spread_compose, e, spread, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, (tangent_factor hc).2]
  rfl

/-- Exact left inverse on every compatible nonzero directed reading. -/
theorem decode_transport {C M : Cov2} (hc : C.PosDef) (hm : 0 < M.det)
    {u : Vec 2} (hu : u ≠ 0) :
    decode C (spread M C) u (M *ᵥ u) = M := by
  rw [decode, adapted_transport hm, Matrix.mul_assoc, mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (adapted_positive hc hu).ne'), Matrix.mul_one]

theorem decode_of_fit {C D M : Cov2} (hc : C.PosDef) (hm : 0 < M.det)
    {u w : Vec 2} (hu : u ≠ 0) (hd : spread M C = D) (ht : M *ᵥ u = w) :
    decode C D u w = M := by
  rw [← hd, ← ht, decode_transport hc hm hu]

theorem radius_transport {C M : Cov2} (hc : C.PosDef) (hm : 0 < M.det) (u : Vec 2) :
    radiusSq (spread M C) (M *ᵥ u) = radiusSq C u := by
  have hi := isUnit_iff_ne_zero.mpr hm.ne'
  rw [radius_formula (spread_pd hm hc), radius_formula hc, spread,
    Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← transpose_nonsing_inv,
    ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec u M⁻¹ M, nonsing_inv_mul M hi,
    one_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec,
    nonsing_inv_mul M hi, one_mulVec]

theorem decode_frame {C : Cov2} (hc : C.PosDef) {u : Vec 2} (hu : u ≠ 0)
    (D : Cov2) (w : Vec 2) : decode C D u w * adapted C u = adapted D w := by
  rw [decode, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (adapted_positive hc hu).ne'), Matrix.mul_one]

theorem decode_vector {C : Cov2} (hc : C.PosDef) {u : Vec 2} (hu : u ≠ 0)
    (D : Cov2) (w : Vec 2) : decode C D u w *ᵥ u = w := by
  have e := decode_frame hc hu D w
  rw [adapted, adapted, ← columns_mul] at e
  exact congrArg (fun B : Cov2 => B.col 0) e

/-- The equality of squared whitened lengths is sufficient as well as necessary. -/
theorem decode_fits {C D : Cov2} (hc : C.PosDef) (hd : D.PosDef)
    {u w : Vec 2} (hu : u ≠ 0) (he : radiusSq D w = radiusSq C u) :
    0 < (decode C D u w).det ∧ spread (decode C D u w) C = D ∧
      decode C D u w *ᵥ u = w := by
  have hp := radius_pos hc hu
  refine ⟨?_,?_,decode_vector hc hu D w⟩
  · rw [decode, det_mul, det_nonsing_inv, Ring.inverse_eq_inv, adapted_det hd, he]
    exact mul_pos (mul_pos (tangent_factor hd).1 hp) (inv_pos.mpr (adapted_positive hc hu))
  · have e := congrArg (fun B : Cov2 => spread B 1) (decode_frame hc hu D w)
    change spread (decode C D u w * adapted C u) 1 = spread (adapted D w) 1 at e
    rw [← spread_compose, adapted_factor hc, adapted_factor hd, he, spread,
      Matrix.mul_smul, Matrix.smul_mul] at e
    exact smul_right_injective _ hp.ne' e

/-- The spatial channel alone plus a nonzero directed observation has an exact inverse. -/
theorem spatial_unique_iff {C D : Cov2} (hc : C.PosDef) (hd : D.PosDef)
    {u w : Vec 2} (hu : u ≠ 0) :
    (∃! M : Cov2, 0 < M.det ∧ spread M C = D ∧ M *ᵥ u = w) ↔
      radiusSq D w = radiusSq C u := by
  constructor
  · rintro ⟨M,⟨hm,rfl,rfl⟩,_⟩
    exact radius_transport hc hm u
  · intro h
    refine ⟨decode C D u w, decode_fits hc hd hu h, ?_⟩
    rintro M ⟨hm,e,f⟩
    exact (decode_of_fit hc hm hu e f).symm

/-- In dimension two the stabiliser intersection is trivial exactly for a nonzero
directed tag. This includes proportional forms and circular current footprints. -/
theorem directed_stabiliser_iff (X : Forms) (u : Vec 2) :
    stabilizer Motion X ⊓ stabilizer Motion (Arrow.mk u) = ⊥ ↔ u ≠ 0 := by
  rw [← joint_injective_iff]
  constructor
  · rintro h rfl
    exact half_turn_obstruction X (Arrow.mk 0)
      ((arrow_eq_iff _ _ _).mpr (mulVec_zero _)) h
  · intro hu g h he
    obtain ⟨e,f⟩ := Prod.mk.inj he
    have hc : spread (mat g) X.C = spread (mat h) X.C := congrArg Forms.C e
    have ht : mat g *ᵥ u = mat h *ᵥ u := congrArg Arrow.vec f
    apply mat_injective
    exact (decode_of_fit X.spatial (det_pos g) hu hc ht).symm.trans
      (decode_transport X.spatial (det_pos h) hu)

/-- No compatibility premise. The angular and area channels independently check
the single map produced by the directed spatial decoder. -/
theorem signed_correspondence (X Y : Forms) (a : ℝ) (u w : Vec 2) :
    (∃! g : Motion, Joint.fits X.C X.K Y.C Y.K a (mat g) ∧ mat g *ᵥ u = w) ↔
      u ≠ 0 ∧ radiusSq Y.C w = radiusSq X.C u ∧
      (decode X.C Y.C u w).det = a ∧ spread (decode X.C Y.C u w) X.K = Y.K := by
  simp only [← arrow_eq_iff, augmented_unique_iff, directed_stabiliser_iff]
  constructor
  · rintro ⟨⟨g,⟨ha,hc,hk⟩,ht⟩,hu⟩
    have t := (arrow_eq_iff _ _ _).mp ht
    have e := decode_of_fit X.spatial (det_pos g) hu hc t
    rw [e]
    exact ⟨hu, by rw [← hc, ← t, radius_transport X.spatial (det_pos g)], ha,hk⟩
  · rintro ⟨hu,hr,ha,hk⟩
    obtain ⟨hm,hc,ht⟩ := decode_fits X.spatial Y.spatial hu hr
    exact ⟨⟨liftMap _ hm, ⟨ha,hc,hk⟩, (arrow_eq_iff _ _ _).mpr ht⟩,hu⟩

/-- A vanishing source tag cannot develop a nonzero target tag. When both
vanish, existence reduces exactly to the three tests of Part I. -/
theorem zero_tag_compatible_iff (X Y : Forms) (a : ℝ) (w : Vec 2) :
    (∃ g : Motion, Joint.fits X.C X.K Y.C Y.K a (mat g) ∧ mat g *ᵥ 0 = w) ↔
      w = 0 ∧ 0 < a ∧ Joint.checks X.C X.K Y.C Y.K a := by
  rw [← orbit_iff_checks, mem_orbit_iff]
  simp only [fits_iff_action, mulVec_zero]
  constructor
  · rintro ⟨g,h,rfl⟩
    exact ⟨rfl,g,h⟩
  · rintro ⟨rfl,g,h⟩
    exact ⟨g,h,rfl⟩

theorem nonzero_tag_unique {X Y : Forms} {a : ℝ} {u w : Vec 2} (hu : u ≠ 0)
    (hf : ∃ g : Motion, Joint.fits X.C X.K Y.C Y.K a (mat g) ∧ mat g *ᵥ u = w) :
    ∃! g : Motion, Joint.fits X.C X.K Y.C Y.K a (mat g) ∧ mat g *ᵥ u = w := by
  simp only [← arrow_eq_iff, augmented_unique_iff, directed_stabiliser_iff] at hf ⊢
  exact ⟨hf,hu⟩

end DARC.Optics.Signed
