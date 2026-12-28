import DARCIV.Gate
import DARCIV.Menu

/-! A two-round protocol after the calibrated front record. Constructors
separate a decision now from an instruction to acquire a particular pose.
The callbacks see only that pose's four ray measurements. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
namespace DARCIV

open DARC.Optics.Symmetry

inductive Last (α : Type) where
  | done (answer : Option α)
  | take (cam : Detector) (thenRead : Samples → Option α)

inductive Program (α : Type) where
  | done (answer : Option α)
  | take (cam : Detector) (thenRead : Samples → Last α)

variable {α : Type}

def Last.run (observe : Detector → Samples) : Last α → Option α
  | .done x => x
  | .take d k => k (observe d)

def Program.run (observe : Detector → Samples) : Program α → Option α
  | .done x => x
  | .take d k => (k (observe d)).run observe

/-- The physical scene is fed only to the interpreter, never to the planner. -/
def scene (p : Reference) (v : Trial) (q : Pose) (w : ℝ) (y : V3) (c : Detector) :=
  c.raw w (carry q.axes (v.image p)) y

theorem capture_tilt (p : Reference) {v : Trial} (hv : v.regular)
    (d : Detector) (a : Tilt) {w : ℝ} (hw : 0 < w) (y : V3) :
    (d.atTilt a).read (scene p v d.pose w y (d.atTilt a)) = tilted a (v.image p) := by
  have hp := carry_pd (Trial.pd hv p)
    (show 0 < d.pose.axes.det by rw [d.pose.oriented];norm_num)
  rw [scene,d.exact_tilt a hp hw,local_world]

namespace Record
variable (z : Record) (d : Detector)

/-- No third measurement is supplied to the two early exits. -/
def continueWith (b : Tilt) (P : Trial → Prop) (task : Trial → α) : Last α :=
  match z.decide P task with
  | .reject => .done none
  | .certify a => .done (some a)
  | .compare v w =>
    let cam := d.atTilt b
    .take cam (fun r => z.finish b (cam.read r) task (.compare v w))

theorem third_iff (b : Tilt) (P : Trial → Prop) (task : Trial → α) :
    (∃ k, z.continueWith d b P task = .take (d.atTilt b) k) ↔
      ∃ v w, z.accepts P v ∧ z.accepts P w ∧ task v ≠ task w := by
  rw [← z.ask_iff]
  unfold continueWith
  cases z.decide P task <;> simp [Result.needsView]

theorem continue_correct (P : Trial → Prop) (task : Trial → α)
    {v : Trial} (hv : z.accepts P v) {w : ℝ} (hw : 0 < w) (y : V3)
    {b : Tilt} (hb : transverse z.a b) :
    (z.continueWith d b P task).run (scene z.src v d.pose w y) = some (task v) := by
  have h := z.finish_correct P task hb hv
  unfold continueWith
  cases e : z.decide P task with
  | reject => rw [e] at h; exact h
  | certify a => rw [e] at h; exact h
  | compare j k =>
    rw [e] at h
    dsimp only [Last.run]
    rw [capture_tilt z.src hv.1.1 d b hw]
    exact h

end Record

namespace Front

def twoRounds (f : Front) (p : Reference) (d : Detector) (a : Tilt)
    (task : Trial → α) : Program α :=
  .take (d.atTilt a) fun samples =>
    let z : Record := ⟨p,a,f.D,(d.atTilt a).read samples⟩
    z.continueWith d a.opposite f.supports task

/-- The first instruction and its follow-up depend only on released
observables, the supplied prior, calibration, and the previous reply. -/
theorem twoRounds_correct {f : Front} {p : Reference} (d : Detector)
    (a : Tilt) (task : Trial → α) (hc : f.C = front p.S)
    {v : Trial} (hv : f.supports v) {w : ℝ} (hw : 0 < w) (y : V3) :
    (f.twoRounds p d a task).run (scene p v d.pose w y) = some (task v) := by
  dsimp only [twoRounds,Program.run]
  rw [capture_tilt p hv.1 d a hw]
  let z : Record := ⟨p,a,f.D,tilted a (v.image p)⟩
  have hd : front (v.image p) = f.D := by
    rw [Trial.image,front_advance,← hc]; exact hv.2.2.1
  have ok : z.accepts f.supports v := ⟨⟨hv.1,hd,rfl⟩,hv⟩
  exact z.continue_correct d _ _ ok hw y (Record.opposite_ok _)

/-- For signed motion, use the targeted detector if the two forms are
independent. Otherwise choose the positive tilt and use the two-lift rule. -/
def identify (f : Front) (p : Reference) (d : Detector) (a : Tilt) : Program Trial := by
  classical
  exact if f.valid ∧ f.C = front p.S then
    if f.independent then
      let cam := f.nextPose p d a
      .take cam fun samples => .done (some (f.recover p a (cam.read samples)))
    else f.twoRounds p d a id
  else .done none

theorem identify_correct {f : Front} {p : Reference} (d : Detector)
    (a : Tilt) (hf : f.valid) (hc : f.C = front p.S)
    {v : Trial} (hv : f.supports v) {w : ℝ} (hw : 0 < w) (y : V3) :
    (f.identify p d a).run (scene p v d.pose w y) = some v := by
  rw [identify,if_pos ⟨hf,hc⟩]
  split
  · rename_i hi
    have h : f.consistent p v := ⟨hc,hf.2.1,hi,hv⟩
    exact congrArg some (one_more_view h d a hw y)
  · exact twoRounds_correct d a id hc hv hw y

/-- The mechanical law and reference A enter here. The stopping rule uses
the exact attained front interval, then the exact two-candidate filter. -/
def budgetPlan (f : Front) (p : Reference) (d : Detector) (a : Tilt)
    (A : Motion) (τ : ℝ) : Program Prop := by
  classical
  exact if f.valid ∧ f.C = front p.S then
    match f.early A τ with
    | some x => .done (some x)
    | none => f.twoRounds p d a (passes A τ)
  else .done none

theorem budget_correct {f : Front} {p : Reference} (d : Detector) (a : Tilt)
    (A : Motion) (τ : ℝ) (hf : f.valid) (hc : f.C = front p.S)
    {v : Trial} (hv : f.supports v) {w : ℝ} (hw : 0 < w) (y : V3) :
    (f.budgetPlan p d a A τ).run (scene p v d.pose w y) = some (passes A τ v) := by
  rw [budgetPlan,if_pos ⟨hf,hc⟩]
  cases h : f.early A τ with
  | none => exact twoRounds_correct d a _ hc hv hw y
  | some x => exact congrArg some (early_sound hf A τ hv h)

theorem first_iff {f : Front} {p : Reference} (d : Detector) (a : Tilt)
    (A : Motion) (τ : ℝ) (hf : f.valid) (hc : f.C = front p.S) :
    (∃ k, f.budgetPlan p d a A τ = .take (d.atTilt a) k) ↔
      ∃ v w, f.supports v ∧ f.supports w ∧ passes A τ v ∧ ¬passes A τ w := by
  rw [budgetPlan,if_pos ⟨hf,hc⟩,← early_iff hf]
  cases f.early A τ <;> simp [twoRounds]

end Front
end DARCIV
