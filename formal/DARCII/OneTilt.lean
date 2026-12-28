import DARCII.Correspondence

/-!
# A sharp obstruction for a front detector plus one repeated tilt

Both states use the same tilt in their respective calibrated local frames.
The reference mixed column and depth variance are unknown. For every such
nondegenerate tilt we exhibit two different positive reference covariances.
Their movements are M and -M, with the same bulk stretch 1/2 and area ratio 2.
All available front and one-sided projections agree. The opposite tilt
distinguishes them. This does not address adaptive or pre-calibrated designs.
-/

noncomputable section
open Matrix
namespace DARC.Optics.Signed
namespace OneTilt

def slab (d b v : ℝ) : Cov3 := !![d,0,b;0,1/4,0;b,0,v]

private theorem slab_pos {b v : ℝ} (h : b^2 < v) : (slab 1 b v).PosDef := by
  let A : Cov3 := !![1,0,0;0,1/2,0;b,0,1]
  have ha : 0 < A.det := by
    have hA : A.det = 1/2 := by simp [A, det_fin_three]
    rw [hA]
    norm_num
  have e : carry A (block 1 (v-b^2)) = slab 1 b v := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [carry, A, block, slab, mul_apply, Fin.sum_univ_succ]
    ring
  rw [← e]
  exact carry_pd (block_pd PosDef.one (sub_pos.mpr h)) ha

def left (a : Tilt) := slab 1 (5/16 * (a.t/a.c)) ((a.t/a.c)^2)
def right (a : Tilt) := slab 1 (-3/16 * (a.t/a.c)) ((a.t/a.c)^2 + 1)

theorem left_positive (a : Tilt) : (left a).PosDef := by
  apply slab_pos
  nlinarith [sq_pos_of_ne_zero (div_ne_zero a.sin_ne a.cos_ne)]

theorem right_positive (a : Tilt) : (right a).PosDef := by
  apply slab_pos
  nlinarith [sq_nonneg (a.t/a.c)]

theorem nonzero (a : Tilt) :
    mixedColumn (left a) ≠ 0 ∧ mixedColumn (right a) ≠ 0 := by
  have h := div_ne_zero a.sin_ne a.cos_ne
  constructor
  · intro hz
    have e := congrFun hz 0
    change 5/16 * (a.t/a.c) = 0 at e
    exact mul_ne_zero (by norm_num) h e
  · intro hz
    have e := congrFun hz 0
    change -3/16 * (a.t/a.c) = 0 at e
    exact mul_ne_zero (by norm_num) h e

theorem distinct (a : Tilt) : left a ≠ right a := by
  intro e
  have hv := congrArg normalVar e
  change (a.t/a.c)^2 = (a.t/a.c)^2 + 1 at hv
  linarith

private theorem slab_projection (a : Tilt) (d b v : ℝ) :
    tilted a (slab d b v) = !![a.c^2*d + 2*a.c*a.t*b + a.t^2*v,0;0,1/4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [tilted, front, views, axes, Tilt.axes, slab, mul_apply, Fin.sum_univ_succ]
  ring

private theorem plus_step (b v : ℝ) :
    advanceCov stretchAxis (1/2) (slab 1 b v) = slab 4 b (v/4) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [advanceCov, carry, block, stretchAxis, slab, mul_apply, Fin.sum_univ_succ] <;> ring

private theorem minus_step (b v : ℝ) :
    advanceCov (-stretchAxis) (1/2) (slab 1 b v) = slab 4 (-b) (v/4) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [advanceCov, carry, block, stretchAxis, slab, mul_apply, Fin.sum_univ_succ] <;> ring

def finalLeft (a : Tilt) := advanceCov stretchAxis (1/2) (left a)
def finalRight (a : Tilt) := advanceCov (-stretchAxis) (1/2) (right a)

def sameViews (a : Tilt) (S T : Cov3) := front S = front T ∧ tilted a S = tilted a T

private theorem front_slab (d b v : ℝ) : front (slab d b v) = !![d,0;0,1/4] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [front, views, axes, slab]

private theorem same_of_eq (a : Tilt) (d b v B V : ℝ)
    (he : 2*a.c*a.t*b + a.t^2*v = 2*a.c*a.t*B + a.t^2*V) :
    sameViews a (slab d b v) (slab d B V) := by
  constructor
  · exact (front_slab d b v).trans (front_slab d B V).symm
  · simp only [slab_projection, add_assoc, he]

theorem initial_alias (a : Tilt) : sameViews a (left a) (right a) := by
  unfold left right
  apply same_of_eq
  have hc := a.cos_ne
  field_simp
  ring

theorem final_alias (a : Tilt) : sameViews a (finalLeft a) (finalRight a) := by
  unfold finalLeft finalRight left right
  simp only [plus_step, minus_step]
  apply same_of_eq
  have hc := a.cos_ne
  field_simp
  ring

theorem opposite_separates (a : Tilt) :
    tilted a.opposite (left a) ≠ tilted a.opposite (right a) := by
  intro e
  apply distinct a
  apply (projections_injective a (left_positive a) (right_positive a)).mp
  rw [projections,projections,(initial_alias a).1,(initial_alias a).2,e]

def origin : Pose := ⟨1,0,by simp,det_one⟩

theorem local_origin (S : Cov3) : localCov origin S = S := by
  simp [localCov, origin]

private theorem front_origin (S : Cov3) : origin.footprint S = front S :=
  congrArg front (local_origin S)

/-- Equality of *all* ray opacities on these two detectors, including any offsets. -/
def sameImages (a : Tilt) (w : ℝ) (x : V3) (S T : Cov3) :=
  ∀ u : Vec 2, origin.alpha w S x u = origin.alpha w T x u ∧
    (oblique origin a).alpha w S x u = (oblique origin a).alpha w T x u

theorem images_equal {a : Tilt} {S T : Cov3} (hS : S.PosDef) (hT : T.PosDef)
    (he : sameViews a S T) (w : ℝ) (x : V3) : sameImages a w x S T := by
  intro u
  simp only [Pose.alpha_eq _ w hS, Pose.alpha_eq _ w hT, front_origin, oblique_footprint,
    local_origin, he.1, he.2, and_self]

theorem opposite_detected (a : Tilt) {w d : ℝ} (hw : 0 < w) (hd : 0 < d) (x : V3) :
    sample (oblique origin a.opposite) d w (left a) x ≠
    sample (oblique origin a.opposite) d w (right a) x := by
  intro h
  have e := congrArg (readFootprint d) h
  rw [sample_decode _ hd hw (left_positive a), sample_decode _ hd hw (right_positive a),
    oblique_footprint, oblique_footprint, local_origin, local_origin] at e
  exact opposite_separates a e

theorem maps : 0 < stretchAxis.det ∧ 0 < (-stretchAxis).det ∧
    stretchAxis ≠ -stretchAxis := by
  refine ⟨by rw [stretchAxis_det]; norm_num, ?_, ?_⟩
  · norm_num [stretchAxis,det_fin_two]
  · intro e
    have he := congrArg (fun M : Cov2 => M 0 0) e
    norm_num [stretchAxis] at he

/-- With an unknown initial covariance, repeating the same single tilt in
the two local frames cannot guarantee signed recovery. Both sources have
a nonzero mixed column. Every ray in the two available views agrees, as
does the entire final slope covariance, for any common initial slope law.
Four samples in the missing view already separate the two initial states. -/
theorem one_tilt_insufficient (a : Tilt) (x y : V3) {w d : ℝ}
    (hw : 0 < w) (hd : 0 < d) (h : ℝ) (P : Cov2) :
    (left a).PosDef ∧ (right a).PosDef ∧
    mixedColumn (left a) ≠ 0 ∧ mixedColumn (right a) ≠ 0 ∧
    stretchAxis ≠ -stretchAxis ∧
    sameImages a w x (left a) (right a) ∧
    sameImages a w y (finalLeft a) (finalRight a) ∧
    roughness (-stretchAxis) h P = roughness stretchAxis h P ∧
    sample (oblique origin a.opposite) d w (left a) x ≠
      sample (oblique origin a.opposite) d w (right a) x := by
  have hl : (finalLeft a).PosDef :=
    advance_pd maps.1 (by norm_num : 0 < (1/2:ℝ)) (left_positive a)
  have hr : (finalRight a).PosDef :=
    advance_pd maps.2.1 (by norm_num : 0 < (1/2:ℝ)) (right_positive a)
  exact ⟨left_positive a, right_positive a, (nonzero a).1, (nonzero a).2, maps.2.2,
    images_equal (left_positive a) (right_positive a) (initial_alias a) w x,
    images_equal hl hr (final_alias a) w y, roughness_reversal maps.1 h P,
    opposite_detected a hw hd x⟩

end OneTilt
end DARC.Optics.Signed
