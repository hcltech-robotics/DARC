import DARCIV.Sharp
import DARCIV.Azimuth

/-! Algebra for a fixed strictly oblique view with unknown positive
bulk stretch. Here x and y are the two components of M b *before*
the bulk stretch. The task is invariant under M ↦ −M. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
namespace DARCIV

namespace Oblique
variable {f : Front} {p : Reference}
variable {M N : Cov2}

def X (u : Axis) (p : Reference) (M : Cov2) := u.along (M *ᵥ mixedColumn p.S)
def Y (u : Axis) (p : Reference) (M : Cov2) := u.component (M *ᵥ mixedColumn p.S)

theorem det_pos (h : f.fits M) (hf : f.valid) : 0 < M.det := h.1.symm ▸ hf.2.2.2.2.1

theorem radius (f : Front) (b : Vec 2) (hf : f.valid) (h : f.fits M) :
    radiusSq f.D (M *ᵥ b) = radiusSq f.C b := by
  rw [← h.2.1,radius_transport hf.1 (det_pos h hf)]

theorem proportional (hf : f.valid) (h : f.fits M) (g : f.fits N)
    {b : Vec 2} (hb : b ≠ 0) {k : ℝ} (e : M *ᵥ b = k • (N *ᵥ b)) :
    M = N ∨ M = -N := by
  have a := radius f b hf h
  rw [e,Sharp.scaled,radius f b hf g] at a
  have z : k^2 = 1 := mul_right_cancel₀ (radius_pos hf.1 hb).ne' (a.trans (one_mul _).symm)
  have d := decode_of_fit hf.1 (det_pos h hf) hb h.2.1 rfl
  rcases sq_eq_one_iff.mp z with rfl|rfl
  · left
    rw [one_smul] at e
    rw [←d,e,decode_of_fit hf.1 (det_pos g hf) hb g.2.1 rfl]
  · right
    rw [neg_one_smul,←neg_mulVec] at e
    have n := Sharp.reverse_fit g
    rw [←d,e,decode_of_fit hf.1 (det_pos n hf) hb n.2.1 rfl]

theorem separate (u : Axis) {b c : Vec 2}
    (ex : u.along b = u.along c) (ey : u.component b = u.component c) : b = c := by
  unfold Axis.along at ex
  unfold Axis.component at ey
  ext i
  fin_cases i
  · change b 0 = c 0
    linear_combination u.y * ex + u.x * ey - (b 0 - c 0) * u.unit
  · change b 1 = c 1
    linear_combination -u.x * ex + u.y * ey - (b 1 - c 1) * u.unit

theorem axis_line (u : Axis) (p : Reference) (hf : f.valid) (h : f.fits M) (g : f.fits N)
    (hm : Y u p M = 0) (hn : Y u p N = 0) :
    M = N ∨ M = -N := by
  have nz : X u p N ≠ 0 := by
    intro e
    apply map_nonzero (det_pos g hf) p.live
    apply separate u
    · exact e.trans (by simp [Axis.along])
    · exact hn.trans (by simp [Axis.component])
  apply proportional hf h g p.live (k := X u p M/X u p N)
  apply separate u
  · change X u p M = _
    have l (k : ℝ) (b : Vec 2) : u.along (k • b) = k*u.along b := by
      simp [Axis.along];ring
    rw [l]
    exact (div_mul_cancel₀ _ nz).symm
  · have l (k : ℝ) (b : Vec 2) : u.component (k • b) = k*u.component b := by
      simp [Axis.component];ring
    rw [l]
    change Y u p M = _ * Y u p N
    rw [hm,hn,mul_zero]

theorem cross_ne (u : Axis) (p : Reference) (hf : f.valid) (h : f.fits M) (g : f.fits N)
    (hn : Y u p N ≠ 0) (diff : Y u p M ^ 2 ≠ Y u p N ^ 2) :
    X u p M * Y u p N - X u p N * Y u p M ≠ 0 := by
  intro e
  have pr : M = N ∨ M = -N := by
    apply proportional hf h g p.live (k := Y u p M/Y u p N)
    apply separate u
    · have l (k : ℝ) (b : Vec 2) : u.along (k • b) = k*u.along b := by
        simp [Axis.along];ring
      rw [l]
      change X u p M = _ * X u p N
      field_simp
      linarith
    · have l (k : ℝ) (b : Vec 2) : u.component (k • b) = k*u.component b := by
        simp [Axis.component];ring
      rw [l]
      exact (div_mul_cancel₀ _ hn).symm
  rcases pr with rfl|rfl
  · exact diff rfl
  · apply diff
    have a : Y u p (-N) = -Y u p N := by
      simp only [Y,neg_mulVec,Axis.component,Pi.neg_apply];ring
    rw [a,neg_sq]

/-- The sign of t selects the signed motion, |t| is its bulk stretch. -/
def lift (M : Cov2) (t : ℝ) : Trial := if 0 < t then ⟨M,t⟩ else ⟨-M,-t⟩

def calcView (D : Cov2) (a : Tilt) (v x y t : ℝ) : Cov2 :=
  let l := a.c^2*D 0 0 + 2*a.c*a.t*(t*x) + a.t^2*(t^2*v)
  let b := a.c*D 0 1 + a.t*(t*y)
  !![l,b;b,D 1 1]

theorem realised (u : Axis) (a : Tilt) (hf : f.valid) (hc : f.C = front p.S) (h : f.fits M)
    {t : ℝ} (ht : t ≠ 0) :
    f.supports (lift M t) ∧
    u.observe a p (lift M t).M (lift M t).s =
      calcView (spread u.Rᵀ f.D) a (normalVar p.S) (X u p M) (Y u p M) t := by
  unfold lift
  split
  · rename_i hp
    refine ⟨⟨⟨det_pos h hf,hp⟩,h⟩,?_⟩
    change u.observe a p M t = _
    rw [u.view a p (det_pos h hf) hp,←hc,h.2.1]
    rfl
  · rename_i hm
    have hp : 0 < -t := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hm) ht)
    have g := Sharp.reverse_fit h
    refine ⟨⟨⟨det_pos g hf,hp⟩,g⟩,?_⟩
    change u.observe a p (-M) (-t) = _
    have l (b : Vec 2) : u.along (-b) = -u.along b := by simp [Axis.along];ring
    have c (b : Vec 2) : u.component (-b) = -u.component b := by simp [Axis.component];ring
    rw [u.view a p (det_pos g hf) hp,←hc,g.2.1,neg_mulVec,l,c,neg_mul_neg,neg_mul_neg,neg_sq]
    rfl


theorem coincide (a : Tilt) (D : Cov2) (v x y z w : ℝ) (hv : 0 < v)
    (hy : y ≠ 0) (hw : w ≠ 0) (he : y^2 ≠ w^2) (hn : x*w-z*y ≠ 0) :
    ∃ t r : ℝ, t ≠ 0 ∧ r ≠ 0 ∧ calcView D a v x y t = calcView D a v z w r := by
  let k := 2*a.c*(x*w-z*y)/(a.t*v*(y^2-w^2))
  have d := mul_ne_zero (mul_ne_zero a.sin_ne hv.ne') (sub_ne_zero.mpr he)
  have nz : k ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) a.cos_ne) hn) d
  have hk : k*(a.t*v*(y^2-w^2)) = 2*a.c*(x*w-z*y) := div_mul_cancel₀ _ d
  have diag : a.c^2*D 0 0 + 2*a.c*a.t*(k*w*x) + a.t^2*((k*w)^2*v) =
      a.c^2*D 0 0 + 2*a.c*a.t*(k*y*z) + a.t^2*((k*y)^2*v) := by
    linear_combination -a.t*k*hk
  refine ⟨k*w,k*y,mul_ne_zero nz hw,mul_ne_zero nz hy,?_⟩
  dsimp only [calcView]
  rw [diag,mul_right_comm k w y]

variable {α : Type} (u : Axis) (a : Tilt) (E : Cov2 → α)

def solves (u : Axis) (a : Tilt) (p : Reference) (f : Front) (E : Cov2 → α) :=
  ∃ rule : Cov2 → α, ∀ v, f.supports v → rule (u.observe a p v.M v.s) = E v.M

theorem same_when_different (hf : f.valid) (hc : f.C = front p.S)
    (even : ∀ T, E (-T) = E T) (ok : solves u a p f E)
    (h : f.fits M) (g : f.fits N) (hm : Y u p M ≠ 0) (hn : Y u p N ≠ 0)
    (diff : Y u p M ^ 2 ≠ Y u p N ^ 2) : E M = E N := by
  obtain ⟨rule,good⟩ := ok
  have read (T : Cov2) (t : ℝ) (ht : t ≠ 0) (hT : f.fits T) :
      rule (calcView (spread u.Rᵀ f.D) a (normalVar p.S) (X u p T) (Y u p T) t) = E T := by
    obtain ⟨reg,eq⟩ := realised u a hf hc hT ht
    rw [←eq,good _ reg]
    unfold lift
    split
    · rfl
    · exact even _
  obtain ⟨s,r,hs,hr,eq⟩ := coincide a (spread u.Rᵀ f.D) (normalVar p.S)
    (X u p M) (Y u p M) (X u p N) (Y u p N) (normal_positive p.pd)
    hm hn diff (cross_ne u p hf h g hn diff)
  exact (read M s hs h).symm.trans ((congrArg rule eq).trans (read N r hr g))

end Oblique
end DARCIV
