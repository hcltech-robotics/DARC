import DARCIV.Direction
import DARCIV.Protocol

/-! One additional view for a different objective. The line of sight is
tangent to the material patch. This is an orthographic projection of
a positive-volume optical covariance, not a zero-thickness surface image. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
namespace DARCIV

open DARC.Optics.Symmetry
namespace Side

/-- The detector axes are the selected tangent u, the normal n, and u × n. -/
def lateral (u : Axis) : Pose where
  axes := !![u.x,0,u.y;u.y,0,-u.x;0,1,0]
  origin := 0
  ortho := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply,Fin.sum_univ_succ] <;>
      nlinarith [u.unit]
  oriented := by simp [det_fin_three];nlinarith [u.unit]

def camera (p : Pose) (u : Axis) : Pose where
  axes := p.axes * (lateral u).axes
  origin := p.origin
  ortho := by
    rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc p.axesᵀ,p.ortho,
      Matrix.one_mul,(lateral u).ortho]
  oriented := by rw [det_mul,p.oriented,(lateral u).oriented,one_mul]

def sideView (d : Detector) (u : Axis) : Detector :=
  ⟨camera d.pose u,d.pitch,d.pos⟩

theorem express (p : Pose) (u : Axis) (T : Cov3) :
    (camera p u).footprint (carry p.axes T) = (lateral u).footprint T := by
  have e : localCov (camera p u) (carry p.axes T) =
      localCov (lateral u) (localCov p (carry p.axes T)) := by
    simp only [camera,localCov,transpose_mul,Matrix.mul_assoc]
  rw [local_world] at e
  exact congrArg front e

theorem entries (u : Axis) (T : Cov3) :
    (lateral u).footprint T 0 1 = u.component (mixedColumn T) ∧
    (lateral u).footprint T 1 1 = normalVar T := by
  simp [lateral,Pose.footprint,axes,views,Axis.component,mixedColumn,normalVar,
    mul_apply,Fin.sum_univ_succ]

def normalised (F : Cov2) := F 0 1 / √(F 1 1)

theorem measured (u : Axis) (T : Cov3) :
    normalised ((lateral u).footprint T) = u.component (direction T) := by
  rw [normalised,(entries u T).1,(entries u T).2]
  simp only [direction,Axis.component,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
  ring

def choose (f : Front) (p : Reference) (A : Motion) := axis f.D (form p f.D A)
def request (f : Front) (p : Reference) (A : Motion) (d : Detector) :=
  sideView d (choose f p A)

def fromSide (f : Front) (p : Reference) (A : Motion) (F : Cov2) :=
  (value p f.D (form p f.D A) (normalised F), f.area * (mat A).det,
    √(F 1 1) / √(normalVar p.S))

def invariants (A : Motion) (v : Trial) :=
  (gramTrace (v.M * mat A), (v.M * mat A).det, v.s)

theorem decode_side {f : Front} {p : Reference} (A : Motion)
    (hc : f.C = front p.S) {v : Trial} (hv : f.supports v) :
    fromSide f p A ((lateral (choose f p A)).footprint (v.image p)) = invariants A v := by
  have hd : front (v.image p) = f.D := by
    rw [Trial.image,front_advance,←hc,hv.2.2.1]
  rw [fromSide,measured,(entries _ _).2,invariants,det_mul,hv.2.1]
  exact Prod.ext (read_trace p A hv.1 hd) (Prod.ext rfl (stretch_advance p.pd v.M hv.1.2))

theorem actual (f : Front) (p : Reference) (A : Motion) (d : Detector)
    (hc : f.C = front p.S) {v : Trial} (hv : f.supports v)
    {w : ℝ} (hw : 0 < w) (y : V3) :
    let cam := request f p A d
    fromSide f p A (cam.read (scene p v d.pose w y cam)) = invariants A v := by
  have pd := carry_pd (Trial.pd hv.1 p)
    (show 0 < d.pose.axes.det by rw [d.pose.oriented];norm_num)
  dsimp only
  rw [scene,Detector.exact _ pd hw]
  change fromSide _ _ _ ((camera _ _).footprint _) = _
  rw [express]
  exact decode_side A hc hv


/-- The readout may be any supplied function of these three invariants.
No analogue is assumed for a direction-dependent stress component. -/
def measure {α : Type} (f : Front) (p : Reference) (A : Motion) (d : Detector)
    (law : ℝ × ℝ × ℝ → α) : Last α :=
  let cam := request f p A d
  .take cam fun r => some (law (fromSide f p A (cam.read r)))

theorem task {α : Type} {f : Front} {p : Reference} (A : Motion) (d : Detector)
    (law : ℝ × ℝ × ℝ → α) (hc : f.C = front p.S) {v : Trial} (hv : f.supports v)
    {w : ℝ} (hw : 0 < w) (y : V3) :
    (measure f p A d law).run (scene p v d.pose w y) = some (law (invariants A v)) := by
  exact congrArg (some ∘ law) (actual f p A d hc hv hw y)

def membrane (r : ℝ × ℝ × ℝ) := (r.1-1)^2 + 1 - 2*r.2.1^2

theorem value_eq (A : Motion) (v : Trial) :
    membrane (invariants A v) = Front.price A v := by
  simp only [membrane,invariants,gramTrace,Front.price,cost,density,det_mul,det_transpose,pow_two]

/-- An optimal count of new target views for this threshold when the
computed side detector is admissible. The reference and front data are
supplied before the policy runs. -/
def plan (f : Front) (p : Reference) (A : Motion) (τ : ℝ) (d : Detector) :
    Last Prop := by
  classical
  exact if f.valid ∧ f.C = front p.S then
    match f.early A τ with
    | some ans => .done (some ans)
    | none => measure f p A d (fun r => membrane r ≤ τ)
  else .done none

theorem plan_correct {f : Front} {p : Reference} (A : Motion) (τ : ℝ) (d : Detector)
    (hf : f.valid) (hc : f.C = front p.S) {v : Trial} (hv : f.supports v)
    {w : ℝ} (hw : 0 < w) (y : V3) :
    (plan f p A τ d).run (scene p v d.pose w y) = some (Front.passes A τ v) := by
  rw [plan,if_pos ⟨hf,hc⟩]
  cases e : f.early A τ with
  | some b => exact congrArg some (Front.early_sound hf A τ hv e)
  | none =>
    have h := task A d (fun r => membrane r ≤ τ) hc hv hw y
    rw [value_eq] at h
    exact h

theorem need_iff {f : Front} {p : Reference} (A : Motion) (τ : ℝ) (d : Detector)
    (hf : f.valid) (hc : f.C = front p.S) :
    (∃ k, plan f p A τ d = .take (request f p A d) k) ↔
    ¬ ∃ b : Prop, ∀ v, f.supports v → (b ↔ Front.passes A τ v) := by
  rw [plan,if_pos ⟨hf,hc⟩]
  cases e : f.early A τ with
  | some b =>
    constructor
    · rintro ⟨k,h⟩; contradiction
    · intro no
      exact (no ⟨b,fun _ hv => iff_of_eq (Front.early_sound hf A τ hv e)⟩).elim
  | none =>
    constructor
    · rintro _ ⟨b,ok⟩
      obtain ⟨v,u,hv,hu,hyes,hno⟩ := (Front.early_iff hf A τ).mp e
      exact hno ((ok u hu).mp ((ok v hv).mpr hyes))
    · exact fun _ => ⟨_,rfl⟩

end Side
end DARCIV
