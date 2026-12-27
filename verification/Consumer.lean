import DARCOptics
import Mathlib.GroupTheory.GroupAction.Quotient

open DARC.Optics DARC.Optics.Symmetry Matrix MulAction
noncomputable section

/- The public actions supply the types expected by mathlib's orbit–stabiliser construction. -/
example (X : Forms) : ↥(orbit Motion X) ≃ (Motion ⧸ stabilizer Motion X) :=
  MulAction.orbitEquivQuotientStabilizer Motion X

example (X : Forms) (a : ℝ) :
    ↥(orbit Motion (AreaReading.mk X a)) ≃ (Motion ⧸ stabilizer Motion X) := by
  have e := MulAction.orbitEquivQuotientStabilizer Motion (AreaReading.mk X a)
  rw [reading_stabiliser] at e
  exact e

/- Remove the observation predicates. The raw criterion including orientation
is exactly an existence assertion about real matrices. -/
example (C K D L : Matrix (Fin 2) (Fin 2) ℝ)
    (hc : C.PosDef) (hk : K.PosDef) (hd : D.PosDef) (hl : L.PosDef) (a : ℝ) :
    (0 < a ∧ D.det = a^2*C.det ∧ L.det = a^2*K.det ∧
      (D+L).det = a^2*(C+K).det) ↔
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ, 0 < M.det ∧ M.det = a ∧
      M*C*Mᵀ = D ∧ M*K*Mᵀ = L := by
  let X : Forms := ⟨C,K,hc,hk⟩
  let Y : Forms := ⟨D,L,hd,hl⟩
  change (0 < a ∧ Joint.checks X.C X.K Y.C Y.K a) ↔ _
  rw [← orbit_iff_checks, mem_orbit_iff]
  constructor
  · rintro ⟨g,h⟩
    exact ⟨mat g,det_pos g,(fits_iff_action g X Y a).mpr h⟩
  · rintro ⟨M,hg,h⟩
    exact ⟨liftMap M hg,(fits_iff_action (liftMap M hg) X Y a).mp h⟩

/- In this statement there is a witness M, so incompatible measurements
cannot make uniqueness true merely because there are no solutions. -/
example (X : Forms) (g : Motion) :
    (∀ n : Motion,
      mat n * X.C * (mat n)ᵀ = mat g * X.C * (mat g)ᵀ →
      mat n * X.K * (mat n)ᵀ = mat g * X.K * (mat g)ᵀ →
      (mat n)ᵀ * mat n = (mat g)ᵀ * mat g) ↔
    (¬ (∃ b : ℝ, 0 < b ∧ X.K = b • X.C)) ∨
      (∃ c : ℝ, 0 < c ∧ mat g * X.C * (mat g)ᵀ = c • (1 : Cov2)) := by
  change _ ↔ ¬Proportional X ∨ Circular (g • X)
  rw [← metric_iff]
  exact ⟨fun hn n he => hn n (congrArg Forms.C he) (congrArg Forms.K he),
    fun hd n h₁ h₂ => hd n (forms_ext h₁ h₂)⟩

#print axioms MulAction.orbitEquivQuotientStabilizer
