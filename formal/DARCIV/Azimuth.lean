import DARCIV.Target

/-! An exact one-view criterion in the signed-pair branch. The quantifier
is uniform over two possibly different, unknown positive normal stretches.
Angles are the nondegenerate tilts of DARC II. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
namespace DARCIV

namespace Axis

def along (u : Axis) (b : Vec 2) := u.y*b 0 - u.x*b 1

private theorem mixed (u : Axis) (S : Cov3) :
    (localCov u.pose S) 0 2 = u.along (mixedColumn S) := by
  simp [along,localCov,pose,block,R,mixedColumn,mul_apply,Fin.sum_univ_succ]
  ring

private theorem depth (u : Axis) (S : Cov3) :
    (localCov u.pose S) 2 2 = normalVar S := by
  simp [localCov,pose,block,R,normalVar,mul_apply,Fin.sum_univ_succ]

private theorem entries (a : Tilt) {S : Cov3} (hs : S.PosDef) :
    tilted a S =
    !![a.c^2*S 0 0 + 2*a.c*a.t*S 0 2 + a.t^2*S 2 2, a.c*S 0 1+a.t*S 1 2;
       a.c*S 0 1+a.t*S 1 2,S 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact (tilted_entries a hs).1
  · exact (tilted_entries a hs).2
  · simp [tilted,front,axes,views,Tilt.axes,mul_apply,Fin.sum_univ_succ,
      symmetric_entry hs 0 1]
    ring
  · simp [tilted,front,axes,views,Tilt.axes,mul_apply,Fin.sum_univ_succ]

def observe (u : Axis) (a : Tilt) (p : Reference) (M : Cov2) (s : ℝ) :=
  tilted a (localCov u.pose (advanceCov M s p.S))

theorem view (u : Axis) (a : Tilt) (p : Reference)
    {M : Cov2} (hm : 0 < M.det) {s : ℝ} (hs : 0 < s) :
    let D := spread u.Rᵀ (spread M (front p.S))
    let b := M *ᵥ mixedColumn p.S
    let x := a.c^2*D 0 0 + 2*a.c*a.t*(s*u.along b) + a.t^2*(s^2*normalVar p.S)
    let y := a.c*D 0 1 + a.t*(s*u.component b)
    u.observe a p M s = !![x,y;y,D 1 1] := by
  let T := advanceCov M s p.S
  have hT := advance_pd hm hs p.pd
  have h : (localCov u.pose T).PosDef := u.pose.rotated_pd hT
  have eq := u.spatial T
  rw [show front T = _ from front_advance M s _] at eq
  have e (i j : Fin 2) := congrArg (fun P : Cov2 => P i j) eq
  have e00 : localCov u.pose T 0 0 = _ := e 0 0
  have e01 : localCov u.pose T 0 1 = _ := e 0 1
  have e11 : localCov u.pose T 1 1 = _ := e 1 1
  have xx (w : Vec 2) : u.along (s • w) = s*u.along w := by
    simp only [along,Pi.smul_apply,smul_eq_mul];ring
  have yy (w : Vec 2) : u.component (s • w) = s*u.component w := by
    simp only [component,Pi.smul_apply,smul_eq_mul];ring
  dsimp only
  change tilted a (localCov u.pose T) = _
  rw [entries a h,e00,e01,e11,mixed,channel,depth]
  unfold T
  rw [normal_advance,mixed_advance,xx,yy]

/-- A side view resolves the sign for *every* positive unknown bulk
stretch iff its unchanged tangent axis sees the transported mixed vector.
In the blind azimuth the two diagonal quadratics overlap. -/
theorem uniform_iff (u : Axis) (a : Tilt) (p : Reference)
    {M : Cov2} (hm : 0 < M.det) :
    (∀ s r : ℝ, 0 < s → 0 < r → u.observe a p M s ≠ u.observe a p (-M) r) ↔
    u.component (M *ᵥ mixedColumn p.S) ≠ 0 := by
  have hn : 0 < (-M).det := by
    rw [show (-M).det = M.det by simp [det_fin_two]]
    exact hm
  let b := M *ᵥ mixedColumn p.S
  have n1 : u.along (-b) = -u.along b := by simp [along];ring
  have n2 : u.component (-b) = -u.component b := by simp [component];ring
  have n3 : spread (-M) (front p.S) = spread M (front p.S) := by
    simp [spread]
  constructor
  · intro good zero
    let k := 2*a.c*u.along b / (a.t*normalVar p.S)
    let s := 1+|k|
    let r := s+k
    have hs : 0 < s := by unfold s;positivity
    have hr : 0 < r := by dsimp [r,s];linarith [neg_le_abs k]
    have hk : k*(a.t*normalVar p.S) = 2*a.c*u.along b :=
      div_mul_cancel₀ _ (mul_ne_zero a.sin_ne (normal_positive p.pd).ne')
    have hd : 2*a.c*a.t*(s*u.along b) + a.t^2*(s^2*normalVar p.S) =
        2*a.c*a.t*(r*(-u.along b)) + a.t^2*(r^2*normalVar p.S) := by
      unfold r
      linear_combination -a.t*(2*s+k)*hk
    apply good s r hs hr
    rw [u.view a p hm hs,u.view a p hn hr]
    rw [n3,neg_mulVec]
    change u.component b = 0 at zero
    dsimp only [b] at n1 n2 hd zero
    rw [n1,n2,zero,add_assoc,hd,←add_assoc]
    simp
  · intro nz s r hs hr e
    have eq := congrArg (fun D : Cov2 => D 0 1) e
    rw [u.view a p hm hs,u.view a p hn hr] at eq
    rw [n3,neg_mulVec] at eq
    change u.component b ≠ 0 at nz
    dsimp only [b] at n2
    rw [n2] at eq
    have imposs : a.t*((s+r)*u.component b) = 0 := by
      dsimp only [b]
      simp only [Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one] at eq
      linarith
    exact (mul_ne_zero a.sin_ne (mul_ne_zero (add_pos hs hr).ne' nz)) imposs

end Axis
end DARCIV
