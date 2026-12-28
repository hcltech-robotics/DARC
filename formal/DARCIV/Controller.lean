import DARCIV.Threshold

/-! Policies use the initial raw observations, a previously measured
reference and a set of available calibrated poses. An independently
supplied normal-depth relation changes the sign lower bound. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
namespace DARCIV

open DARC.Optics.Symmetry

namespace Record

def withDepth (z : Record) (n : ℝ) :=
  let x := (z.F 0 0 - z.a.c^2*z.D 0 0 - z.a.t^2*n)/(2*z.a.c*z.a.t)
  z.src.inverse (assemble z.D ![x,z.y] n)

/-- If the target normal variance is supplied independently, the diagonal
entry of one genuine oblique view is linear in the missing coordinate. -/
theorem depth_known {z : Record} {v : Trial} (h : z.fits v) :
    z.withDepth (normalVar (v.image z.src)) = v := by
  let T := v.image z.src
  have eq : (z.F 0 0-z.a.c^2*z.D 0 0-z.a.t^2*normalVar T)/(2*z.a.c*z.a.t) = T 0 2 := by
    apply (div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) z.a.cos_ne) z.a.sin_ne)).mpr
    rw [← h.2.2,← h.2.1,(tilted_entries _ (Trial.pd h.1 z.src)).1]
    change _ - z.a.c^2*T 0 0 - z.a.t^2*T 2 2 = _
    unfold T
    ring
  dsimp only [withDepth]
  rw [eq,read_y h,←h.2.1]
  change z.src.inverse (assemble _ (mixedColumn T) _) = _
  rw [reassemble (Trial.pd h.1 z.src),Reference.inverse_image _ h.1]

end Record

namespace Acquisition
variable {α : Type}

def liftLast : Last α → Program α
  | .done v => .done v
  | .take d k => .take d fun r => .done (k r)

theorem lift_correct (z : Last α) (read : Detector → Samples) :
    (liftLast z).run read = z.run read := by cases z <;> rfl

def pairAvailable (d : Detector) (a : Tilt) (can : Detector → Prop) :=
  can (d.atTilt a) ∧ can (d.atTilt a.opposite)

def motion (g : Device) (p : Reference) (raw : Raw) (can : Detector → Prop)
    (a : Tilt) : Program Trial := by
  classical
  let f := process g raw
  exact if f.valid ∧ f.C = front p.S then
    if f.independent ∧ can (f.nextPose p g.after a) then f.identify p g.after a
    else f.twoRounds p g.after a id
  else .done none

def energy (g : Device) (p : Reference) (raw : Raw) (can : Detector → Prop)
    (a : Tilt) (A : Motion) (τ : ℝ) : Program Prop := by
  classical
  let f := process g raw
  exact if can (Side.request f p A g.after) then liftLast (Side.plan f p A τ g.after)
  else f.budgetPlan p g.after a A τ

variable (g : Device) (s : State) {v : Trial} (x y : V3)
    (can : Detector → Prop) (a : Tilt)

/-- The rig need only supply the pair when the sign-targeted branch
cannot be used. The policy reads at most two additional target views. -/
theorem motion_correct (hv : v.regular)
    (reach : let f := process g (take g s v x y)
             ¬ (f.independent ∧ can (f.nextPose s.ref g.after a)) →
               pairAvailable g.after a can) :
    let plan := motion g s.ref (take g s v x y) can a
    plan.allowed can ∧ plan.run (scene s.ref v g.after.pose s.weight y) = some v := by
  obtain ⟨hf,hc,ht⟩ := process_valid g s x y hv
  dsimp only [motion]
  rw [if_pos ⟨hf,hc⟩]
  split
  · rename_i h
    exact ⟨Front.identify_allowed _ _ _ _ can (fun _ => h.2) (fun e => (e h.1).elim),
      Front.identify_correct _ _ hf hc ht s.ext _⟩
  · rename_i h
    exact ⟨Front.two_allowed _ _ _ _ can _ (reach h).1 (reach h).2,
      Front.twoRounds_correct _ _ _ hc ht s.ext _⟩

theorem energy_correct (A : Motion) (τ : ℝ) (hv : v.regular)
    (reach : let f := process g (take g s v x y)
             f.early A τ = none → ¬ can (Side.request f s.ref A g.after) →
               pairAvailable g.after a can) :
    let plan := energy g s.ref (take g s v x y) can a A τ
    plan.allowed can ∧ plan.run (scene s.ref v g.after.pose s.weight y) =
      some (Front.passes A τ v) := by
  obtain ⟨hf,hc,ht⟩ := process_valid g s x y hv
  dsimp only [energy]
  split
  · rename_i h
    refine ⟨?_,(lift_correct _ _).trans (Side.plan_correct _ _ _ hf hc ht s.ext _)⟩
    rw [Side.plan,if_pos ⟨hf,hc⟩]
    cases (process g (take g s v x y)).early A τ with
    | none => exact ⟨h,fun _ => trivial⟩
    | some => trivial
  · rename_i h
    exact ⟨Front.budget_allowed _ _ _ _ can _ _ (fun e => reach e h),
      Front.budget_correct _ _ _ _ hf hc ht s.ext _⟩

/-- One tilt also suffices for motion if a validated input law supplies
the target normal variance from the front record. -/
def depthReading (g : Device) (p : Reference) (raw : Raw) (a : Tilt)
    (know : Front → ℝ) : Last Trial :=
  let f := process g raw
  let cam := g.after.atTilt a
  .take cam fun r => some ((Record.mk p a f.D (cam.read r)).withDepth (know f))

theorem known_correct (hv : v.regular) (know : Front → ℝ)
    (law : know (process g (take g s v x y)) = normalVar (v.image s.ref)) :
    (depthReading g s.ref (take g s v x y) a know).run
      (scene s.ref v g.after.pose s.weight y) = some v := by
  obtain ⟨_,hc,ht⟩ := process_valid g s x y hv
  dsimp only [depthReading,Last.run]
  rw [law,capture_tilt s.ref hv g.after a s.ext]
  apply congrArg some
  apply Record.depth_known
  refine ⟨hv,?_,rfl⟩
  rw [Trial.image,front_advance,←hc]
  exact ht.2.2.1

end Acquisition
end DARCIV
