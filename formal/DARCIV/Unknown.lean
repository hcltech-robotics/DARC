import DARCIV.Example
import DARCIV.Axis

/-! When the reference mixed column is unknown, a single repeated tilt
selected from the front record cannot guarantee the sign. The chosen
azimuth and angle are arbitrary functions of one fixed isotropic record.
The two reference covariances in this construction are different. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
namespace DARCIV

namespace Unknown

def zoom (k : ℝ) : Cov2 := k • (1 : Cov2)
def plate (d x v : ℝ) : Cov3 := !![d,0,x;0,d,0;x,0,v]

theorem zoom_det (k : ℝ) : (zoom k).det = k^2 := by
  norm_num [zoom,det_fin_two,pow_two]

theorem plate_front (d x v : ℝ) : front (plate d x v) = zoom d := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [plate,front,views,axes,zoom]

theorem zoom_plate (k x v : ℝ) :
    advanceCov (zoom k) 1 (slab x 0 v) = plate (k^2) (k*x) v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slab,plate,advanceCov,carry,block,zoom,mul_apply,Fin.sum_univ_succ] <;> ring

theorem side_plate (a : Tilt) (d x v : ℝ) :
    tilted a (plate d x v) = !![a.c^2*d + 2*a.c*a.t*x + a.t^2*v,0;0,d] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [plate,tilted,front,views,axes,Tilt.axes,mul_apply,Fin.sum_univ_succ]
  ring

def offset (a : Tilt) := 3*a.t/(8*a.c)
def first (a : Tilt) := slab (offset a) 0 (1 + (offset a)^2)
def second (a : Tilt) := slab (-offset a/3) 0 (2 + (offset a)^2)

theorem offset_ne (a : Tilt) : offset a ≠ 0 :=
  div_ne_zero (mul_ne_zero (by norm_num) a.sin_ne) (mul_ne_zero (by norm_num) a.cos_ne)

theorem admissible (a : Tilt) :
    (first a).PosDef ∧ (second a).PosDef ∧
    mixedColumn (first a) ≠ 0 ∧ mixedColumn (second a) ≠ 0 ∧ first a ≠ second a := by
  refine ⟨slab_pd (by nlinarith), slab_pd (by nlinarith [sq_nonneg (offset a)]),
    slab_live (offset_ne a) _ _, slab_live (div_ne_zero (neg_ne_zero.mpr (offset_ne a)) (by norm_num : (3:ℝ) ≠ 0)) _ _,?_⟩
  intro e
  have h := congrArg normalVar e
  change 1 + (offset a)^2 = 2 + (offset a)^2 at h
  linarith

theorem reference_alias (a : Tilt) : tilted a (first a) = tilted a (second a) := by
  have eq (x v : ℝ) : slab x 0 v = plate 1 x v := rfl
  rw [first,second,eq,eq,side_plate,side_plate]
  have h : 2*a.c*a.t*offset a = 2*a.c*a.t*(-offset a/3)+a.t^2 := by
    have h := a.cos_ne
    unfold offset
    field_simp
    ring
  rw [h]
  congr 3
  ring

theorem target_alias (a : Tilt) :
    tilted a (advanceCov (zoom 2) 1 (first a)) =
    tilted a (advanceCov (zoom (-2)) 1 (second a)) := by
  rw [first,second,zoom_plate,zoom_plate,side_plate,side_plate,neg_sq]
  have h : 2*a.c*a.t*(2*offset a) = 2*a.c*a.t*(-2*(-offset a/3))+a.t^2 := by
    have h := a.cos_ne
    unfold offset
    field_simp
    ring
  rw [h]
  congr 3
  ring

/-- Roll the construction into the selected azimuth. -/
def roll (u : Axis) (S : Cov3) := carry u.pose.axes S

theorem roll_pd (u : Axis) {S : Cov3} (h : S.PosDef) : (roll u S).PosDef :=
  carry_pd h (by rw [u.pose.oriented];norm_num)

theorem roll_front (u : Axis) (S : Cov3) : front (roll u S) = spread u.R (front S) :=
  front_advance _ _ _

theorem roll_round (u : Axis) (d : ℝ) : spread u.R (zoom d) = zoom d := by
  rw [spread,zoom,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    Matrix.mul_eq_one_comm.mp u.orthogonal]

theorem roll_live (u : Axis) {S : Cov3} (h : mixedColumn S ≠ 0) :
    mixedColumn (roll u S) ≠ 0 := by
  change mixedColumn (advanceCov u.R 1 S) ≠ 0
  rw [mixed_advance,one_smul]
  exact map_nonzero (by rw [u.R_det];norm_num) h

theorem commute (u : Axis) (k : ℝ) (S : Cov3) :
    advanceCov (zoom k) 1 (roll u S) = roll u (advanceCov (zoom k) 1 S) := by
  have h : block (zoom k) 1 * u.pose.axes = u.pose.axes * block (zoom k) 1 := by
    simp [Axis.pose,block_mul,zoom]
  have c (A B T : Cov3) : carry A (carry B T) = carry (A*B) T := by
    simp only [carry,transpose_mul,Matrix.mul_assoc]
  rw [roll,advanceCov,c,h,← c]
  rfl

abbrev Start := Cov2 × Cov2 × Cov2 × Cov2 × ℝ

def frontData (S : Cov3) (M : Cov2) : Start :=
  (front S, (1 : Cov2), front (advanceCov M 1 S), roughness M 1 1,M.det)

def common : Start := (1,1,zoom 4,roughness (zoom 2) 1 1,4)

def side (choice : Axis × Tilt) (S : Cov3) (M : Cov2) : Cov2 × Cov2 :=
  (tilted choice.2 (localCov choice.1.pose S),
    tilted choice.2 (localCov choice.1.pose (advanceCov M 1 S)))

theorem start_data (u : Axis) (x v k : ℝ) (hk : k^2 = 4) :
    frontData (roll u (slab x 0 v)) (zoom k) = common := by
  have expand (r : ℝ) : spread (zoom r) 1 = zoom (r^2) := by
    simp only [spread,zoom,Matrix.mul_one,transpose_smul,transpose_one,
      Matrix.smul_mul,Matrix.one_mul,smul_smul,pow_two]
  have h : spread (zoom k) 1 = zoom 4 := by rw [expand,hk]
  have e : spread (zoom 2) 1 = zoom 4 := by rw [expand]; norm_num
  have eq := Blind.indistinct (M := zoom k) (N := zoom 2)
    (by rw [zoom_det,hk];norm_num) (by rw [zoom_det];norm_num) (h.trans e.symm)
  have eq' : roughness (zoom k) 1 1 = roughness (zoom 2) 1 1 := congrArg Prod.snd eq
  have r1 : spread u.R 1 = 1 := by rw [spread, Matrix.mul_one, Matrix.mul_eq_one_comm.mp u.orthogonal]
  rw [frontData,roll_front,slab_front,r1,commute,roll_front,zoom_plate,plate_front,
    roll_round,zoom_det,hk,eq']
  rfl

/-- The policy chooses the tilt *after* the first record is specified.
It must use that same relative pose in the two registered local frames. -/
theorem repeated_pose_lower_bound (choose : Start → Axis × Tilt) :
    ∃ S T : Cov3, S.PosDef ∧ T.PosDef ∧ mixedColumn S ≠ 0 ∧ mixedColumn T ≠ 0 ∧
      S ≠ T ∧ frontData S (zoom 2) = common ∧ frontData T (zoom (-2)) = common ∧
      side (choose common) S (zoom 2) = side (choose common) T (zoom (-2)) ∧
      zoom 2 ≠ zoom (-2) := by
  let u := (choose common).1
  let a := (choose common).2
  obtain ⟨h,k,hb,kb,ne⟩ := admissible a
  refine ⟨roll u (first a),roll u (second a),roll_pd _ h,roll_pd _ k,
    roll_live _ hb,roll_live _ kb,?_,start_data _ _ _ _ (by norm_num),
    start_data _ _ _ _ (by norm_num),?_,?_⟩
  · intro eq
    have e := congrArg (localCov u.pose) eq
    rw [roll,roll,local_world,local_world] at e
    exact ne e
  · change side (u,a) _ _ = side (u,a) _ _
    dsimp only [side]
    rw [commute,commute,roll,roll,roll,roll,local_world,local_world,local_world,
      local_world,reference_alias,target_alias]
  · intro eq
    have e := congrArg (fun M : Cov2 => M 0 0) eq
    norm_num [zoom] at e

end Unknown
end DARCIV
