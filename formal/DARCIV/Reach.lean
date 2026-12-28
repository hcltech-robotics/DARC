import DARCIV.Protocol
import DARCIV.Sharp
import DARCIV.Azimuth
import DARCIV.Side

/-! Reachability of each requested pose, including continuations on
unexpected replies. A finite camera menu may replace the last tilt. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
namespace DARCIV

open DARC.Optics.Symmetry
variable {α : Type}

def Last.allowed (can : Detector → Prop) : Last α → Prop
  | .done _ => True
  | .take d _ => can d

def Program.allowed (can : Detector → Prop) : Program α → Prop
  | .done _ => True
  | .take d k => can d ∧ ∀ r, (k r).allowed can

namespace Front
variable (f : Front) (p : Reference) (d : Detector) (a : Tilt) (can : Detector → Prop)

theorem two_allowed (task : Trial → α)
    (first : can (d.atTilt a)) (last : can (d.atTilt a.opposite)) :
    (f.twoRounds p d a task).allowed can := by
  refine ⟨first,fun r => ?_⟩
  unfold Record.continueWith
  dsimp only
  split
  · trivial
  · trivial
  · exact last

theorem identify_allowed
    (pair : f.independent → can (f.nextPose p d a))
    (circle : ¬ f.independent → can (d.atTilt a) ∧ can (d.atTilt a.opposite)) :
    (f.identify p d a).allowed can := by
  unfold identify
  split
  · split
    · rename_i h
      exact ⟨pair h,fun _ => trivial⟩
    · rename_i h
      exact f.two_allowed p d a can id (circle h).1 (circle h).2
  · trivial

theorem budget_allowed (A : Motion) (τ : ℝ)
    (req : f.early A τ = none → can (d.atTilt a) ∧ can (d.atTilt a.opposite)) :
    (f.budgetPlan p d a A τ).allowed can := by
  unfold budgetPlan
  split
  · cases he : f.early A τ with
    | some => trivial
    | none => exact f.two_allowed p d a can _ (req he).1 (req he).2
  · trivial

/-- A Boolean readout for the exact-real policy. -/
def verdict (r : Option Prop) : Option Bool := by
  classical
  exact r.map (fun claim => decide claim)

theorem threshold {A : Motion} {τ : ℝ} (hf : f.valid) (hc : f.C = front p.S)
    {v : Trial} (hv : f.supports v) {w : ℝ} (hw : 0 < w) (y : V3) :
    verdict ((f.budgetPlan p d a A τ).run (scene p v d.pose w y)) =
      some (decide (price A v ≤ τ)) := by
  rw [budget_correct d a A τ hf hc hv hw]
  simp [verdict,passes]

end Front

namespace Record
open Menu
variable (z : Record) (P : Trial → Prop) (task : Trial → α) (d : Pose)
  (m : Choices) {v w : Trial}

/-- Complete dichotomy after the observed lifts disagree. Exactly the
surviving trials are quantified over. The error bounds apply to the
*new* decoded footprints, not to the candidate construction. -/
theorem menu_iff (h : z.decide P task = .compare v w) :
    let p : Menu.Pair := ⟨z.src,d,v,w⟩
    (∃ rule : (Detector → Cov2) → Option α, ∀ u, z.accepts P u →
      ∀ obs, p.allows m u obs → rule obs = some (task u)) ↔
        0 < p.score m (p.best m) := by
  have a := z.correct P task
  rw [h,Result.contract] at a
  dsimp only
  simpa only [a.1] using (Menu.Pair.policy_iff ⟨z.src,d,v,w⟩ m task a.2)

theorem menu_pose (h : z.decide P task = .compare v w) :
    let p : Menu.Pair := ⟨z.src,d,v,w⟩
    0 < p.score m (p.best m) →
    p.best m ∈ m.first :: m.others ∧
    ∀ u, z.accepts P u → ∀ obs, p.allows m u obs →
      p.readOne m task (obs (p.best m)) = some (task u) := by
  have a := z.correct P task
  rw [h,Result.contract] at a
  let p : Menu.Pair := ⟨z.src,d,v,w⟩
  exact fun hp => ⟨(p.selected m).1,fun u hu obs hobs =>
    p.best_correct m task hp ((a.1 u).mp hu) (hobs _ (p.selected m).1)⟩

end Record

namespace Sharp

def straight : Detector := ⟨⟨1,0,by simp,by simp⟩,1,one_pos⟩

variable {f : Front} {p : Reference}

theorem local_scene (p : Reference) (v : Trial) (w : ℝ) (y : V3) :
    scene p v straight.pose w y = (fun d => d.raw w (v.image p) y) := by
  funext d
  simp [scene,straight,carry]

/-- Sharp per-record condition in the material coordinate frame. The
detector and decoder can depend on S and the front forms. They must be
fixed *before* the choice of the unknown trial. -/
theorem signed_one_iff (hf : f.valid) (hc : f.C = front p.S)
    {w : ℝ} (hw : 0 < w) (y : V3) :
    (∃ (d : Detector) (recover : Samples → Cov2),
      ∀ v, f.supports v → recover (d.raw w (v.image p) y) = v.M) ↔ f.independent := by
  constructor
  · rintro ⟨d,k,ok⟩ hi
    exact one_view_impossible hf (fun hn => hn hi) hc (fun _ _ => d) w y ⟨fun _ _ => k,ok⟩
  · intro hi
    let cam := f.nextPose p straight fortyFive
    refine ⟨cam,fun r => (f.recover p fortyFive (cam.read r)).M,fun v hv => ?_⟩
    have h : f.consistent p v := ⟨hc,hf.2.1,hi,hv⟩
    have e := Front.one_more_view h straight fortyFive hw y
    have c : carry straight.pose.axes (v.image p) = v.image p := by simp [straight,carry]
    rw [c] at e
    exact congrArg Trial.M e

/-- The upper bound uses the actual (at most two) requested views.
The matching lower bound allows an arbitrary single orthographic pose. -/
theorem sharp (hf : f.valid) (hc : f.C = front p.S)
    {w : ℝ} (hw : 0 < w) (y : V3) :
    (∀ v, f.supports v →
      (f.identify p straight fortyFive).run
        (fun d => d.raw w (v.image p) y) = some v) ∧
    (¬ ∃ M : Cov2, ∀ v, f.supports v → M = v.M) ∧
    ((∃ (d : Detector) (k : Samples → Cov2),
      ∀ v, f.supports v → k (d.raw w (v.image p) y) = v.M) ↔ f.independent) := by
  refine ⟨fun v hv => ?_,no_front_sign hf,signed_one_iff hf hc hw y⟩
  rw [← local_scene]
  exact Front.identify_correct straight fortyFive hf hc hv hw y

/-- For the same initial data, one material-directed detector reads the
invariants for every trial, although some different signed maps give
identical raw samples even at that detector. -/
theorem task_gap (hf : f.valid) (hc : f.C = front p.S) (hi : ¬ f.independent)
    (A : Motion) {w : ℝ} (hw : 0 < w) (y : V3) :
    let d := Side.request f p A straight
    (∀ v, f.supports v → Side.fromSide f p A
      (d.read (d.raw w (v.image p) y)) = Side.invariants A v) ∧
    (∃ v u, f.supports v ∧ f.supports u ∧ v.M ≠ u.M ∧
      d.raw w (v.image p) y = d.raw w (u.image p) y) := by
  let d := Side.request f p A straight
  constructor
  · intro v hv
    have e := Side.actual f p A straight hc hv hw y
    rw [local_scene] at e
    exact e
  · obtain ⟨v,u,hv,hu,ne,_,eq⟩ := every_detector hf hi hc d
    refine ⟨v,u,hv,hu,ne,?_⟩
    change d.raw _ _ _ = d.raw _ _ _
    rw [Detector.raw,Detector.raw,sample_ideal _ _ _ (Trial.pd hv.1 p),eq,
      sample_ideal _ _ _ (Trial.pd hu.1 p)]

end Sharp
end DARCIV
