import DARCOptics.Orbit
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The common stabiliser

Independence reduces the stabiliser to the identity and a half-turn.
For proportional data, whitening the spatial covariance identifies
the whole stabiliser, including the converse, with the rotation group.
-/

noncomputable section
open Matrix MulAction
namespace DARC.Optics.Symmetry

def Proportional (X : Forms) : Prop := ∃ b : ℝ, 0 < b ∧ X.K = b • X.C

def halfTurn : Motion := liftMap (-1) (by norm_num [det_fin_two])

theorem halfTurn_mat : mat halfTurn = -1 := rfl

theorem halfTurn_ne_one : halfTurn ≠ 1 := by
  intro he
  have hn := congrArg (fun g => mat g 0 0) he
  change (-1 : Cov2) 0 0 = (1 : Cov2) 0 0 at hn
  norm_num at hn

theorem halfTurn_sq : halfTurn * halfTurn = 1 := by
  apply mat_injective
  simp [mat_mul, halfTurn_mat, mat_one]

theorem halfTurn_central (g : Motion) : g * halfTurn = halfTurn * g := by
  apply mat_injective
  simp [mat_mul, halfTurn_mat]

theorem reverse_mat (g : Motion) : mat (g*halfTurn) = -mat g := by
  simp [mat_mul, halfTurn_mat]

theorem halfTurn_fixes (X : Forms) : halfTurn • X = X := by
  rw [action_eq_iff]
  simp [halfTurn_mat, spread]

theorem independent_stabiliser {X : Forms} (hi : ¬Proportional X) (q : Motion) :
    q ∈ stabilizer Motion X ↔ q = 1 ∨ q = halfTurn := by
  constructor
  · intro h
    have hn : (instrument X.C X.K).det ≠ 0 := mt (singular_iff X.spatial X.angular).mp hi
    obtain ⟨hc,hk⟩ := (action_eq_iff q X X).mp (mem_stabilizer_iff.mp h)
    have tt := two_signs (M := 1) (N := mat q) X.spatial X.angular hn
      (by simp) (det_pos q) (by rw [stabiliser_det h, det_one])
      (by rw [hc]; simp [spread]) (by rw [hk]; simp [spread])
    exact tt.imp (fun e => mat_injective (e.trans mat_one.symm))
      (fun e => mat_injective (e.trans halfTurn_mat.symm))
  · rintro (rfl|rfl)
    · exact Subgroup.one_mem _
    · exact mem_stabilizer_iff.mpr (halfTurn_fixes X)

theorem independent_fibre {X Y : Forms} (hi : ¬Proportional X)
    {g : Motion} (hg : g • X = Y) (n : Motion) :
    n • X = Y ↔ n = g ∨ n = g * halfTurn := by
  change n ∈ {m : Motion | m • X = Y} ↔ _
  rw [fibre_coset hg]
  constructor
  · rintro ⟨q,hq,rfl⟩
    rcases (independent_stabiliser hi q).mp hq with h|h
    · exact Or.inl (by simp only [h,mul_one])
    · exact Or.inr (by rw [h])
  · rintro (rfl|rfl)
    · exact ⟨1, Subgroup.one_mem _, mul_one _⟩
    · exact ⟨halfTurn,mem_stabilizer_iff.mpr (halfTurn_fixes X),rfl⟩

/-- Rotations as a subgroup in the ambient group of tangent maps. -/
def roundPair : Forms := ⟨1,1,PosDef.one,PosDef.one⟩

def rotations : Subgroup Motion := stabilizer Motion roundPair

theorem mem_rotations (q : Motion) :
    q ∈ rotations ↔ mat q ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · intro hq
    have h := (action_eq_iff q roundPair roundPair).mp (mem_stabilizer_iff.mp hq)
    exact ⟨by simpa [roundPair,spread] using h.1, stabiliser_det hq⟩
  · rintro ⟨ho,_⟩
    apply mem_stabilizer_iff.mpr
    rw [action_eq_iff]
    simp [spread, roundPair, ho]

abbrev SO2 := ↥(Matrix.specialOrthogonalGroup (Fin 2) ℝ)

def rotationEquiv : ↥rotations ≃* SO2 where
  toFun q := ⟨mat q.val, (mem_rotations q.val).mp q.property⟩
  invFun R := by
    have hp : 0 < R.val.det := by
      rw [((Matrix.mem_specialOrthogonalGroup_iff).mp R.property).2]
      exact one_pos
    exact ⟨liftMap R.val hp, (mem_rotations _).mpr R.property⟩
  left_inv _ := Subtype.ext (mat_injective rfl)
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

/-- Cholesky provides an actual orientation-preserving frame A, C = AAᵀ. -/
def whiteningFrame (X : Forms) : Motion := liftMap (chol X.C) (tangent_factor X.spatial).1

theorem frame_covariance (X : Forms) : spread (mat (whiteningFrame X)) 1 = X.C := by
  rw [spread, Matrix.mul_one]
  exact (tangent_factor X.spatial).2

theorem proportional_fix {X : Forms} (hp : Proportional X) (q : Motion) :
    q ∈ stabilizer Motion X ↔ spread (mat q) X.C = X.C := by
  rw [mem_stabilizer_iff, action_eq_iff]
  obtain ⟨b,_,hb⟩ := hp
  refine ⟨And.left, fun hc => ⟨hc,?_⟩⟩
  rw [hb, spread, Matrix.mul_smul, Matrix.smul_mul, ← spread, hc]

/-- Every oriented spatial factor gives the same subgroup, not merely
a parametrised subset of compatible rotations. -/
theorem conjugate_stabiliser {X : Forms} (hp : Proportional X) {A : Motion}
    (ha : spread (mat A) 1 = X.C) :
    stabilizer Motion X = rotations.map (MulAut.conj A).toMonoidHom := by
  unfold rotations
  rw [← stabilizer_smul_eq_stabilizer_map_conj]
  ext q
  rw [proportional_fix hp, mem_stabilizer_iff, action_eq_iff]
  change spread (mat q) X.C = X.C ↔
    spread (mat q) (spread (mat A) 1) = spread (mat A) 1 ∧
    spread (mat q) (spread (mat A) 1) = spread (mat A) 1
  rw [ha, and_self]

theorem proportional_stabiliser {X : Forms} (hp : Proportional X) :
    stabilizer Motion X = rotations.map (MulAut.conj (whiteningFrame X)).toMonoidHom :=
  conjugate_stabiliser hp (frame_covariance X)

def stabiliserEquivSO2 {X : Forms} (hp : Proportional X) :
    ↥(stabilizer Motion X) ≃* SO2 :=
  (MulEquiv.subgroupCongr (proportional_stabiliser hp)).trans
    (((MulAut.conj (whiteningFrame X)).subgroupMap rotations).symm.trans rotationEquiv)

/-- Pointwise form of conjugacy. The two implications establish that
whitened rotations exhaust the stabiliser. -/
theorem stabiliser_iff_rotation {X : Forms} (hp : Proportional X) (q : Motion) :
    q ∈ stabilizer Motion X ↔
      mat ((whiteningFrame X)⁻¹ * q * whiteningFrame X) ∈
        Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [proportional_stabiliser hp, Subgroup.mem_map_equiv, MulAut.conj_symm_apply, mem_rotations]

end DARC.Optics.Symmetry
