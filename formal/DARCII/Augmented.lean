import DARCII.Correlation

/-!
# The augmented material observation

A physical step has three independent coordinates. The oriented tangent
map acts on the forms and the arrow. The positive relief and bulk normal
scales disappear from this calibrated observation by different laws.
-/

noncomputable section
open Matrix Real MulAction
namespace DARC.Optics.Signed
open DARC.Optics.Symmetry

theorem mixed_from_direction {S : Cov3} (hs : S.PosDef) :
    √(normalVar S) • direction S = mixedColumn S := by
  rw [direction, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (normal_positive hs)).ne',
    one_smul]

theorem covariance_ext {S T : Cov3} (hs : S.PosDef) (ht : T.PosDef)
    (hf : front S = front T) (hu : direction S = direction T)
    (hv : normalVar S = normalVar T) : S = T := by
  have hb : mixedColumn S = mixedColumn T := by
    rw [← mixed_from_direction hs, ← mixed_from_direction ht, hu, hv]
  exact (reassemble hs).symm.trans (by rw [hf,hb,hv,reassemble ht])

theorem stretch_positive {S T : Cov3} (hs : S.PosDef) (ht : T.PosDef) :
    0 < readStretch S T :=
  div_pos (Real.sqrt_pos.mpr (normal_positive ht)) (Real.sqrt_pos.mpr (normal_positive hs))

/-- The normal variance also determines the positive bulk stretch. This
equivalence checks the unnormalised covariance, not only its spatial block. -/
theorem advance_iff {S T : Cov3} (hs : S.PosDef) (ht : T.PosDef)
    {M : Cov2} (hm : 0 < M.det) {s : ℝ} (hp : 0 < s) :
    advanceCov M s S = T ↔
      spread M (front S) = front T ∧ M *ᵥ direction S = direction T ∧ s = readStretch S T := by
  constructor
  · rintro rfl
    exact ⟨(front_advance M s S).symm, (direction_advance M hp S).symm,
      (stretch_advance hs M hp).symm⟩
  · rintro ⟨hf,hu,rfl⟩
    refine covariance_ext (advance_pd hm hp hs) ht
      ((front_advance _ _ _).trans hf) ((direction_advance M hp S).trans hu) ?_
    rw [normal_advance, readStretch, div_pow, Real.sq_sqrt (normal_positive ht).le,
      Real.sq_sqrt (normal_positive hs).le, div_mul_cancel₀ _ (normal_positive hs).ne']

theorem exists_advance_iff {S T : Cov3} (hs : S.PosDef) (ht : T.PosDef)
    {M : Cov2} (hm : 0 < M.det) :
    (∃ s : ℝ, 0 < s ∧ advanceCov M s S = T) ↔
      spread M (front S) = front T ∧ M *ᵥ direction S = direction T := by
  constructor
  · rintro ⟨s,hp,he⟩
    obtain ⟨hf,hd,_⟩ := (advance_iff hs ht hm hp).mp he
    exact ⟨hf,hd⟩
  · rintro ⟨hf,hu⟩
    exact ⟨_,stretch_positive hs ht,
      (advance_iff hs ht hm (stretch_positive hs ht)).mpr ⟨hf,hu,rfl⟩⟩

/-- First the Part I tangent/relief step, then the separate bulk scale. -/
abbrev PhysicalStep := Step × Scale

structure Material where
  S : Cov3
  P : Cov2
  z : ℝ
  spatial : S.PosDef
  slopes : P.PosDef
  relief : 0 < z

theorem material_ext {x y : Material} (hc : x.S = y.S) (hp : x.P = y.P) (hz : x.z = y.z) :
    x = y := by
  cases x
  cases y
  congr

def evolve (q : PhysicalStep) (x : Material) : Material :=
  ⟨advanceCov (mat q.1.1) (factor q.2) x.S,
    roughness (mat q.1.1) (factor q.1.2) x.P, factor q.1.2 * x.z,
    advance_pd (det_pos q.1.1) (factor_pos q.2) x.spatial,
    roughness_pd (det_pos q.1.1) (factor_pos q.1.2) x.slopes,
    mul_pos (factor_pos q.1.2) x.relief⟩

theorem advance_compose (N M : Cov2) (t s : ℝ) (S : Cov3) :
    advanceCov N t (advanceCov M s S) = advanceCov (N*M) (t*s) S := by
  unfold advanceCov carry
  rw [← block_mul, transpose_mul]
  simp only [Matrix.mul_assoc]

instance materialAction : MulAction PhysicalStep Material where
  smul := evolve
  one_smul x := by
    change evolve 1 x = x
    have h1 : factor 1 = 1 := rfl
    apply material_ext <;>
      simp [evolve, mat_one, h1, advanceCov, carry, block_one, roughness, slopeMap, spread]
  mul_smul q p x := by
    change evolve (q*p) x = evolve q (evolve p x)
    apply material_ext
    · exact (advance_compose (mat q.1.1) (mat p.1.1) (factor q.2) (factor p.2) x.S).symm
    · exact (roughness_compose (mat q.1.1) (mat p.1.1)
        (factor q.1.2) (factor p.1.2) x.P).symm
    · exact mul_assoc (factor q.1.2) (factor p.1.2) x.z

def surface (x : Material) : Surface :=
  ⟨front x.S,x.P,x.z,front_pd x.spatial,x.slopes,x.relief⟩

def observe (x : Material) : Forms × Arrow :=
  (calibrate (surface x), ⟨direction x.S⟩)

theorem surface_evolves (q : PhysicalStep) (x : Material) :
    surface (q • x) = q.1 • surface x := by
  apply surface_ext
  · exact front_advance _ _ _
  · rfl
  · rfl

theorem augmented_equivariance (q : PhysicalStep) (x : Material) :
    observe (q • x) = q.1.1 • observe x := by
  rw [observe, surface_evolves, calibration_equivariant, observe, Prod.smul_mk]
  apply Prod.ext
  · rfl
  · apply Arrow.ext
    exact direction_advance (mat q.1.1) (factor_pos q.2) x.S

def observationHom :
    MulActionHom (fun q : PhysicalStep => q.1.1) Material (Forms × Arrow) :=
  ⟨observe, augmented_equivariance⟩

/-- Exact uniform and pointwise obstruction in terms of a physical mixed column. -/
theorem material_observable_iff (x : Material) :
    Function.Injective (fun g : Motion => g • observe x) ↔ mixedColumn x.S ≠ 0 := by
  change Function.Injective (fun g : Motion =>
    (g • calibrate (surface x), g • Arrow.mk (direction x.S))) ↔ _
  rw [joint_injective_iff, directed_stabiliser_iff, ne_eq, direction_zero_iff x.spatial]

end DARC.Optics.Signed
