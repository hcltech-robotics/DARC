import DARCOptics.Correspondence

/-!
# DARC II. Observability under a second equivariant measurement

A fibre is empty unless the two observations are jointly attainable. For
a feasible pair its elements form a left coset of the intersection of the
two reference stabilisers. No finiteness or linearity assumption is needed.
-/

noncomputable section
open MulAction Matrix
namespace DARC.Optics.Signed

section Abstract
variable {G X Z : Type*} [Group G] [MulAction G X] [MulAction G Z]

/-- The stabiliser of a pair for the diagonal action. -/
theorem stabiliser_intersection (x : X) (z : Z) :
    stabilizer G (x,z) = stabilizer G x ⊓ stabilizer G z := by
  ext q
  rw [Subgroup.mem_inf, mem_stabilizer_iff, mem_stabilizer_iff,
    mem_stabilizer_iff, Prod.smul_mk, Prod.mk.injEq]

/-- A compatible reading determines a left coset, not a subgroup of solutions. -/
theorem joint_fibre {x y : X} {z w : Z} {g : G} (hx : g • x = y) (hz : g • z = w) :
    {n : G | n • x = y ∧ n • z = w} =
      (fun q : G => g*q) '' (↑(stabilizer G x ⊓ stabilizer G z) : Set G) := by
  ext n
  constructor
  · rintro ⟨h,k⟩
    refine ⟨g⁻¹*n, Subgroup.mem_inf.mpr ⟨mem_stabilizer_iff.mpr ?_,
      mem_stabilizer_iff.mpr ?_⟩, mul_inv_cancel_left g n⟩
    · rw [MulAction.mul_smul,h,← hx,inv_smul_smul]
    · rw [MulAction.mul_smul,k,← hz,inv_smul_smul]
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨h,k⟩ := Subgroup.mem_inf.mp hq
    change (g*q) • x = y ∧ (g*q) • z = w
    exact ⟨by rw [MulAction.mul_smul,mem_stabilizer_iff.mp h,hx],
      by rw [MulAction.mul_smul,mem_stabilizer_iff.mp k,hz]⟩

/-- The observation map on motions is injective exactly for a free reference pair. -/
theorem joint_injective_iff (x : X) (z : Z) :
    Function.Injective (fun g : G => (g • x, g • z)) ↔
      stabilizer G x ⊓ stabilizer G z = ⊥ := by
  constructor
  · intro h
    apply eq_bot_iff.mpr
    intro q hq
    obtain ⟨hx,hz⟩ := Subgroup.mem_inf.mp hq
    apply Subgroup.mem_bot.mpr
    apply h
    simp only [one_smul, mem_stabilizer_iff.mp hx, mem_stabilizer_iff.mp hz]
  · intro h g n e
    obtain ⟨hx,hz⟩ := Prod.mk.inj e
    have hm : n ∈ {m : G | m • x = g • x ∧ m • z = g • z} := ⟨hx.symm,hz.symm⟩
    rw [joint_fibre (g := g) rfl rfl, h] at hm
    obtain ⟨q,hq,rfl⟩ := hm
    change g = g*q
    rw [Subgroup.mem_bot.mp hq,mul_one]

/-- Unconditional version. Incompatible observations have no unique solution. -/
theorem joint_unique_iff (x y : X) (z w : Z) :
    (∃! g : G, g • x = y ∧ g • z = w) ↔
      (∃ g : G, g • x = y ∧ g • z = w) ∧ stabilizer G x ⊓ stabilizer G z = ⊥ := by
  constructor
  · rintro ⟨g,⟨hx,hz⟩,hu⟩
    refine ⟨⟨g,hx,hz⟩,eq_bot_iff.mpr ?_⟩
    intro q hq
    have hm : g*q ∈ {n : G | n • x = y ∧ n • z = w} := by
      rw [joint_fibre hx hz]
      exact ⟨q,hq,rfl⟩
    exact Subgroup.mem_bot.mpr (mul_left_cancel ((hu (g*q) hm).trans (mul_one g).symm))
  · rintro ⟨⟨g,hx,hz⟩,h⟩
    refine ⟨g,⟨hx,hz⟩,?_⟩
    rintro n ⟨hn,hk⟩
    exact (joint_injective_iff x z).mpr h
      (Prod.ext (hn.trans hx.symm) (hk.trans hz.symm))

end Abstract

open DARC.Optics.Symmetry

/-- Keep the independent area observation. Its stabiliser adds no further restriction. -/
theorem augmented_unique_iff {Z : Type*} [MulAction Motion Z]
    (X Y : Forms) (a : ℝ) (z w : Z) :
    (∃! g : Motion, Joint.fits X.C X.K Y.C Y.K a (mat g) ∧ g • z = w) ↔
      (∃ g : Motion, Joint.fits X.C X.K Y.C Y.K a (mat g) ∧ g • z = w) ∧
        stabilizer Motion X ⊓ stabilizer Motion z = ⊥ := by
  simp only [fits_iff_action, joint_unique_iff, reading_stabiliser]

/-- A vector with a sign, expressed in the same oriented frame as both forms. -/
@[ext] structure Arrow where
  vec : Vec 2

instance arrowAction : MulAction Motion Arrow where
  smul g p := ⟨mat g *ᵥ p.vec⟩
  one_smul p := by
    change Arrow.mk (mat 1 *ᵥ p.vec) = p
    rw [mat_one,one_mulVec]
  mul_smul g h p := by
    change Arrow.mk (mat (g*h) *ᵥ p.vec) = Arrow.mk (mat g *ᵥ mat h *ᵥ p.vec)
    rw [mat_mul,mulVec_mulVec]

theorem arrow_eq_iff (g : Motion) (u v : Vec 2) :
    g • Arrow.mk u = Arrow.mk v ↔ mat g *ᵥ u = v := by
  change Arrow.mk (mat g *ᵥ u) = Arrow.mk v ↔ _
  rw [Arrow.mk.injEq]

/-- Simultaneous reversal cannot be eliminated by an invariant extra observation. -/
theorem half_turn_obstruction {Z : Type*} [MulAction Motion Z]
    (X : Forms) (z : Z) (hz : halfTurn • z = z) :
    ¬ Function.Injective (fun g : Motion => (g • X, g • z)) := by
  intro hi
  apply halfTurn_ne_one
  apply hi
  simp only [halfTurn_fixes,hz,one_smul]

end DARC.Optics.Signed
