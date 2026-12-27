import DARCOptics.Stabiliser

/-!
# Which physical quantities descend to a fibre?

A quantity is observable exactly when it is constant on the relevant
coset. For the relative metric this amounts to the target stabiliser
being orthogonal. For a proportional pair that happens precisely at a
circular target footprint.
-/

noncomputable section
open Matrix MulAction Real
namespace DARC.Optics.Symmetry

/-- A fixed feasible map avoids vacuous identifiability on empty fibres. -/
def Determined {α : Type*} (X : Forms) (g : Motion) (f : Motion → α) : Prop :=
  ∀ n : Motion, n • X = g • X → f n = f g

theorem determined_iff {α : Type*} (X : Forms) (g : Motion) (f : Motion → α) :
    Determined X g f ↔ ∀ q ∈ stabilizer Motion X, f (g*q) = f g := by
  constructor
  · intro h q hq
    apply h
    rw [MulAction.mul_smul, mem_stabilizer_iff.mp hq]
  · intro h n hn
    have ht : n ∈ {m : Motion | m • X = g • X} := hn
    rw [fibre_coset (g := g) (X := X) rfl] at ht
    obtain ⟨q,hq,rfl⟩ := ht
    exact h q hq

theorem independent_observable {α : Type*} {X : Forms} (hi : ¬Proportional X)
    (g : Motion) (f : Motion → α) :
    Determined X g f ↔ f (g*halfTurn) = f g := by
  rw [determined_iff]
  constructor
  · exact fun h => h _ (mem_stabilizer_iff.mpr (halfTurn_fixes X))
  · intro h q hq
    rcases (independent_stabiliser hi q).mp hq with rfl|rfl
    · rw [mul_one]
    · exact h

theorem proportional_invariant (g : Motion) (X : Forms) :
    Proportional (g • X) ↔ Proportional X := by
  have step (u : Motion) (Z : Forms) (h : Proportional Z) : Proportional (u • Z) := by
    obtain ⟨c,hc,he⟩ := h
    refine ⟨c,hc,?_⟩
    change spread (mat u) Z.K = c • spread (mat u) Z.C
    rw [he, spread, Matrix.mul_smul, Matrix.smul_mul, spread]
  exact ⟨fun h => by simpa using step g⁻¹ (g • X) h, step g X⟩

def Circular (Y : Forms) : Prop := ∃ c : ℝ, 0 < c ∧ Y.C = c • (1 : Cov2)

/-- A quarter-turn in whitened coordinates is a genuine extra symmetry.
If it is also orthogonal in the original coordinates then the footprint
has equal diagonal entries and zero cross term. -/
theorem extra_symmetry {Y : Forms} (hp : Proportional Y) :
    ∃ q ∈ stabilizer Motion Y, q ≠ 1 ∧ q ≠ halfTurn ∧ (q ∈ rotations → Circular Y) := by
  have hd := Y.spatial.det_pos
  have hc : 0 < Y.C 0 0 := by
    simpa [dotProduct, mulVec, Fin.sum_univ_two] using Y.spatial.2 ![1,0] (by simp)
  let y := (√Y.C.det)⁻¹
  have hy : 0 < y := inv_pos.mpr (Real.sqrt_pos.mpr hd)
  have hu : (0:ℝ)^2 + Y.C.det * y^2 = 1 := by
    simp only [y, zero_pow (by decide : 2 ≠ 0), zero_add, inv_pow, Real.sq_sqrt hd.le,
      mul_inv_cancel₀ hd.ne']
  have hr := (turn_det Y.spatial 0 y).trans hu
  let q := liftMap (turn Y.C 0 y) (hr.symm ▸ one_pos)
  have hq : mat q = turn Y.C 0 y := rfl
  have ho : mat q 0 1 ≠ 0 := (mul_pos hy hc).ne'
  refine ⟨q,(proportional_fix hp q).mpr (turn_preserves Y.spatial hu),?_,?_,?_⟩
  · intro h
    rw [h, mat_one] at ho
    simp at ho
  · intro h
    rw [h, halfTurn_mat] at ho
    simp at ho
  · intro h
    rw [mem_rotations, mem_specialOrthogonalGroup_fin_two_iff, hq] at h
    obtain ⟨ha,hb,_⟩ := h
    simp [turn] at ha hb
    have h0 : Y.C 0 1 = 0 := by
      apply mul_left_cancel₀ hy.ne'
      rw [mul_zero]
      linarith
    have h1 : Y.C 0 0 = Y.C 1 1 := hb.resolve_right hy.ne'
    refine ⟨Y.C 0 0,hc,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [symmetric₂ Y.spatial, h0, h1]

theorem stabiliser_dichotomy (X : Forms) :
    (∀ q : Motion, q ∈ stabilizer Motion X ↔ q = 1 ∨ q = halfTurn) ↔ ¬Proportional X := by
  refine ⟨?_, independent_stabiliser⟩
  intro hh hp
  obtain ⟨q,hq,hn,ht,_⟩ := extra_symmetry hp
  exact ((hh q).mp hq).elim hn ht

def metric (g : Motion) : Cov2 := (mat g)ᵀ * mat g

def strain (g : Motion) : Cov2 := (1/2 : ℝ) • (metric g - 1)

theorem metric_mul (g h : Motion) : metric (g*h) = (mat h)ᵀ * metric g * mat h := by
  simp only [metric, mat_mul, transpose_mul, Matrix.mul_assoc]

theorem strain_eq_iff (g h : Motion) : strain g = strain h ↔ metric g = metric h := by
  unfold strain
  rw [(smul_right_injective Cov2 (by norm_num : (1/2 : ℝ) ≠ 0)).eq_iff, sub_left_inj]

/-- Fibres can equivalently be described by left multiplication by the
*target* stabiliser. Such multiplication preserves metric iff orthogonal. -/
theorem metric_stabiliser_iff (X : Forms) (g : Motion) :
    Determined X g metric ↔ stabilizer Motion (g • X) ≤ rotations := by
  constructor
  · intro hd q hq
    have he := hd (q*g) (by rw [MulAction.mul_smul, mem_stabilizer_iff.mp hq])
    rw [mem_rotations, mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
    refine ⟨?_,stabiliser_det hq⟩
    have hm : metric (q*g*g⁻¹) = metric (g*g⁻¹) := by
      rw [metric_mul (q*g), he, ← metric_mul]
    rw [mul_inv_cancel_right, mul_inv_cancel] at hm
    simpa only [metric, mat_one, transpose_one, Matrix.one_mul] using hm
  · intro hh n hn
    let q := n*g⁻¹
    have hq : q ∈ stabilizer Motion (g • X) := by
      rw [mem_stabilizer_iff]
      dsimp only [q]
      rw [MulAction.mul_smul, inv_smul_smul, hn]
    have ho := hh hq
    rw [mem_rotations, mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff'] at ho
    have h1 : metric q = 1 := ho.1
    have h2 : q*g = n := inv_mul_cancel_right n g
    rw [← h2, metric_mul, h1, Matrix.mul_one]
    rfl

theorem circular_stabiliser {Y : Forms} (hc : Circular Y) :
    stabilizer Motion Y ≤ rotations := by
  intro q hq
  have he := ((action_eq_iff q Y Y).mp (mem_stabilizer_iff.mp hq)).1
  obtain ⟨c,hc,hs⟩ := hc
  rw [hs,spread,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one] at he
  rw [mem_rotations,mem_specialOrthogonalGroup_iff,mem_orthogonalGroup_iff]
  exact ⟨smul_right_injective Cov2 hc.ne' he, stabiliser_det hq⟩

/-- Exact pointwise criterion. In the proportional case, the target
shape, not the reference shape, decides whether strain is identifiable. -/
theorem metric_iff (X : Forms) (g : Motion) :
    Determined X g metric ↔ ¬Proportional X ∨ Circular (g • X) := by
  constructor
  · intro h
    by_cases hi : Proportional X
    · right
      obtain ⟨q,hq,_,_,he⟩ := extra_symmetry ((proportional_invariant g X).mpr hi)
      exact he ((metric_stabiliser_iff X g).mp h hq)
    · exact Or.inl hi
  · rintro (hi|hc)
    · rw [independent_observable hi]
      simp [metric, reverse_mat]
    · exact (metric_stabiliser_iff X g).mpr (circular_stabiliser hc)

/-- The exceptional metric is computable directly from the observed
radius squared c and the reference covariance, without choosing a sign
or a rotation in the fibre. -/
theorem circular_metric {X : Forms} {g : Motion} {c : ℝ}
    (h : (g • X).C = c • (1 : Cov2)) : metric g = c • X.C⁻¹ := by
  have hu := isUnit_iff_ne_zero.mpr (det_pos g).ne'
  have hv := isUnit_iff_ne_zero.mpr X.spatial.det_pos.ne'
  change mat g * X.C * (mat g)ᵀ = c • (1 : Cov2) at h
  have hs := congrArg (fun B : Cov2 => (mat g)⁻¹ * B * mat g) h
  dsimp only at hs
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, nonsing_inv_mul _ hu,
    Matrix.mul_assoc] at hs
  have he := congrArg (fun B : Cov2 => X.C⁻¹ * B) hs
  dsimp only at he
  rw [← Matrix.mul_assoc, nonsing_inv_mul _ hv, Matrix.one_mul, Matrix.mul_smul,
    Matrix.mul_one] at he
  exact he

theorem strain_iff (X : Forms) (g : Motion) :
    Determined X g strain ↔ ¬Proportional X ∨ Circular (g • X) := by
  rw [← metric_iff]
  simp only [Determined, strain_eq_iff]

end DARC.Optics.Symmetry
