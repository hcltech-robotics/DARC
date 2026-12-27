import DARCOptics.Equivariance

/-!
# Orbit membership, the area coordinate and the fibre of a measurement

The three unnormalised determinants transform by the same character.
Taking two ratios eliminates area. With an independently measured area
we retain it as a coordinate and obtain three tests instead of two.
-/

noncomputable section
open Matrix MulAction
namespace DARC.Optics.Symmetry

/-- An observed pair together with an area coordinate. A tag of 1 fixes
the reference. The membership theorem itself forces a positive final tag. -/
structure AreaReading where
  forms : Forms
  area : ℝ

instance readingAction : MulAction Motion AreaReading where
  smul g y := ⟨g • y.forms, (mat g).det * y.area⟩
  one_smul y := by
    change AreaReading.mk ((1 : Motion) • y.forms) ((mat 1).det * y.area) = y
    rw [one_smul, mat_one, det_one, one_mul]
  mul_smul g h y := by
    change AreaReading.mk ((g*h) • y.forms) ((mat (g*h)).det * y.area) =
      AreaReading.mk (g • h • y.forms) ((mat g).det * ((mat h).det * y.area))
    rw [mat_mul, det_mul, mul_assoc, MulAction.mul_smul]

theorem fits_iff_action (g : Motion) (X Y : Forms) (a : ℝ) :
    Joint.fits X.C X.K Y.C Y.K a (mat g) ↔
      g • AreaReading.mk X 1 = AreaReading.mk Y a := by
  change Joint.fits X.C X.K Y.C Y.K a (mat g) ↔
    AreaReading.mk (g • X) ((mat g).det * 1) = AreaReading.mk Y a
  rw [AreaReading.mk.injEq, mul_one, action_eq_iff]
  exact and_comm

/-- The area constraint is part of the observation. The set of maps
with a prescribed non-unit determinant would not itself be a group. -/
theorem orbit_iff_checks (X Y : Forms) (a : ℝ) :
    AreaReading.mk Y a ∈ orbit Motion (AreaReading.mk X 1) ↔
      0 < a ∧ Joint.checks X.C X.K Y.C Y.K a := by
  rw [mem_orbit_iff]
  constructor
  · rintro ⟨g,hg⟩
    have fit := (fits_iff_action g X Y a).mpr hg
    exact ⟨fit.1 ▸ det_pos g, Joint.checks_of_fit fit⟩
  · rintro ⟨ha,h⟩
    obtain ⟨M,hM⟩ := (Joint.compatible_iff X.spatial X.angular Y.spatial Y.angular ha).mpr h
    let g := liftMap M (hM.1.symm ▸ ha)
    exact ⟨g, (fits_iff_action g X Y a).mp hM⟩

theorem pencil_relative (g : Motion) (X : Forms) (t : ℝ) :
    ((g • X).C + t • (g • X).K).det =
      (mat g).det^2 * (X.C + t • X.K).det := by
  rw [← Joint.determinant]
  change (spread (mat g) X.C + t • spread (mat g) X.K).det = _
  simp only [spread, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem relative_invariants (g : Motion) (X : Forms) :
    Joint.checks X.C X.K (g • X).C (g • X).K (mat g).det :=
  Joint.checks_of_fit (M := mat g) ⟨rfl,rfl,rfl⟩

/-- Without an independent area measurement, two determinant ratios
suffice. All denominators are positive by construction. -/
def signature (X : Forms) : ℝ × ℝ :=
  (X.K.det / X.C.det, (X.C + X.K).det / X.C.det)

theorem signature_invariant (g : Motion) (X : Forms) :
    signature (g • X) = signature X := by
  obtain ⟨hc,hk,hm⟩ := relative_invariants g X
  have hn := pow_ne_zero 2 (det_pos g).ne'
  simp only [signature, hc, hk, hm, mul_div_mul_left _ _ hn]

theorem orbit_iff_signature (X Y : Forms) :
    Y ∈ orbit Motion X ↔ signature Y = signature X := by
  constructor
  · rintro ⟨g,rfl⟩
    exact signature_invariant g X
  · intro h
    have hx := X.spatial.det_pos
    have hy := Y.spatial.det_pos
    let a := Real.sqrt (Y.C.det / X.C.det)
    have hp := div_pos hy hx
    have ha : 0 < a := Real.sqrt_pos.mpr hp
    have hs : a^2 = Y.C.det / X.C.det := Real.sq_sqrt hp.le
    have hh {u v : ℝ} (he : u / Y.C.det = v / X.C.det) : u = a^2 * v := by
      rw [hs, div_mul_eq_mul_div, eq_div_iff hx.ne', mul_comm Y.C.det]
      exact (div_eq_div_iff hy.ne' hx.ne').mp he
    have checks : Joint.checks X.C X.K Y.C Y.K a :=
      ⟨by rw [hs, div_mul_cancel₀ _ hx.ne'], hh (congrArg Prod.fst h), hh (congrArg Prod.snd h)⟩
    obtain ⟨g,hg⟩ := (orbit_iff_checks X Y a).mpr ⟨ha,checks⟩
    exact ⟨g, congrArg AreaReading.forms hg⟩

/-- A single positive definite spatial channel determines the positive
area ratio for every feasible map. -/
theorem area_unique {X : Forms} {g h : Motion} (he : (g • X).C = (h • X).C) :
    (mat g).det = (mat h).det := by
  have hs := congrArg Matrix.det he
  rw [(relative_invariants g X).1, (relative_invariants h X).1] at hs
  exact (sq_eq_sq₀ (det_pos g).le (det_pos h).le).mp
    (mul_right_cancel₀ X.spatial.det_pos.ne' hs)

theorem stabiliser_det {X : Forms} {q : Motion} (hq : q ∈ stabilizer Motion X) :
    (mat q).det = 1 := by
  have he : q • X = (1 : Motion) • X := (mem_stabilizer_iff.mp hq).trans (one_smul _ _).symm
  rw [area_unique (X := X) (g := q) (h := 1) (congrArg Forms.C he), mat_one, det_one]

theorem reading_stabiliser (X : Forms) (a : ℝ) :
    stabilizer Motion (AreaReading.mk X a) = stabilizer Motion X := by
  ext q
  rw [mem_stabilizer_iff]
  change AreaReading.mk (q • X) ((mat q).det * a) = AreaReading.mk X a ↔ _
  rw [AreaReading.mk.injEq]
  exact ⟨fun h => mem_stabilizer_iff.mpr h.1,
    fun h => ⟨mem_stabilizer_iff.mp h, by rw [stabiliser_det h, one_mul]⟩⟩

/-- A fibre is the left coset gH. The stabiliser of the reference
acts on the right of g. This order matters for non-commuting maps. -/
theorem fibre_coset {X Y : Forms} {g : Motion} (hg : g • X = Y) :
    {n : Motion | n • X = Y} =
      (fun q : Motion => g*q) '' (stabilizer Motion X : Set Motion) := by
  ext n
  constructor
  · intro hn
    change n • X = Y at hn
    refine ⟨g⁻¹*n, mem_stabilizer_iff.mpr ?_, mul_inv_cancel_left g n⟩
    rw [MulAction.mul_smul, hn, ← hg, inv_smul_smul]
  · rintro ⟨q,hq,rfl⟩
    change (g*q) • X = Y
    rw [MulAction.mul_smul, mem_stabilizer_iff.mp hq, hg]

theorem measured_fibre {X Y : Forms} {g : Motion} {a : ℝ}
    (hg : Joint.fits X.C X.K Y.C Y.K a (mat g)) :
    {n : Motion | Joint.fits X.C X.K Y.C Y.K a (mat n)} =
      (fun q : Motion => g*q) '' (stabilizer Motion X : Set Motion) := by
  rw [← fibre_coset ((action_eq_iff g X Y).mpr hg.2)]
  ext n
  simp only [Set.mem_setOf_eq]
  refine ⟨fun hn => (action_eq_iff n X Y).mpr hn.2, fun hn => ⟨?_,(action_eq_iff n X Y).mp hn⟩⟩
  have he := hn.trans ((action_eq_iff g X Y).mpr hg.2).symm
  exact (area_unique (X := X) (g := n) (h := g) (congrArg Forms.C he)).trans hg.1

end DARC.Optics.Symmetry
