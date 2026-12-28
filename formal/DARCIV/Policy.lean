import DARCIV.Quadratic

/-! Verification of exact data, a decision-specific stopping rule, and the
opposite calibrated pose when the remaining answers differ. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
namespace DARCIV


namespace Record

def coordinate (z : Record) (v : Trial) := v.image z.src 0 2
def prediction (z : Record) (a : Tilt) (v : Trial) := tilted a (v.image z.src)
def transverse (a b : Tilt) := b.c*a.t - b.t*a.c ≠ 0

variable {z : Record} {v w : Trial}

theorem coordinate_injective (hv : z.fits v) (hw : z.fits w)
    (e : z.coordinate v = z.coordinate w) : v = w :=
  (lift_recovers hv).symm.trans ((congrArg z.lift e).trans (lift_recovers hw))

/-- Any other tilt in this plane, including the opposite, has a known
contrast. No hypothesis that D is diagonal is used. -/
theorem new_contrast (hv : z.fits v) (hw : z.fits w) (b : Tilt) :
    z.a.t * (z.prediction b v 0 0 - z.prediction b w 0 0) =
    2*b.t*(b.c*z.a.t-b.t*z.a.c)*(z.coordinate v-z.coordinate w) := by
  have diag (u : Trial) (hu : z.fits u) (j : Tilt) :
      z.prediction j u 0 0 = j.c^2*z.D 0 0 + 2*j.c*j.t*z.coordinate u +
        j.t^2*normalVar (u.image z.src) := by
    rw [← hu.2.1]
    exact (tilted_entries j (Trial.pd hu.1 z.src)).1
  have m := diag v hv z.a
  have n := diag w hw z.a
  rw [show z.prediction z.a v = z.F from hv.2.2] at m
  rw [show z.prediction z.a w = z.F from hw.2.2] at n
  apply mul_left_cancel₀ z.a.sin_ne
  rw [diag v hv b,diag w hw b]
  linear_combination -b.t^2 * m + b.t^2 * n

theorem opposite_contrast (hv : z.fits v) (hw : z.fits w) :
    z.prediction z.a.opposite v 0 0 - z.prediction z.a.opposite w 0 0 =
    -diagGain z.a * (z.coordinate v-z.coordinate w) := by
  apply mul_left_cancel₀ z.a.sin_ne
  rw [new_contrast hv hw]
  simp only [Tilt.opposite,diagGain]
  ring

theorem distinguishes (hv : z.fits v) (hw : z.fits w) {b : Tilt}
    (hb : transverse z.a b) (e : z.prediction b v 0 0 = z.prediction b w 0 0) :
    v = w := by
  have d := new_contrast hv hw b
  rw [e, sub_self, mul_zero] at d
  exact coordinate_injective hv hw (sub_eq_zero.mp
    ((mul_eq_zero.mp d.symm).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) b.sin_ne) hb)))

theorem opposite_ok (a : Tilt) : transverse a a.opposite := by
  change a.c * a.t - -a.t * a.c ≠ 0
  rw [show a.c * a.t - -a.t * a.c = 2*a.c*a.t by ring]
  exact mul_ne_zero (mul_ne_zero (by norm_num) a.cos_ne) a.sin_ne

end Record

/-- A policy can ask about the map, a predicate, or any prescribed quantity.
The optional extra test is fixed before scrutinising the two algebraic lifts. -/
inductive Result (α : Type) where
  | reject
  | certify (value : α)
  | compare (v w : Trial)

namespace Result
variable {α : Type}

def contract (ok : Trial → Prop) (task : Trial → α) : Result α → Prop
  | .reject => ¬∃ v, ok v
  | .certify a => (∃ v, ok v) ∧ ∀ v, ok v → task v = a
  | .compare v w => (∀ x, ok x ↔ x = v ∨ x = w) ∧ task v ≠ task w

/-- Finite real comparisons with an explicit oracle for any extra test.
Here "noncomputable" is Lean's exact real model, not search for a witness. -/
def decideTwo (ok : Trial → Prop) (task : Trial → α) (v w : Trial) : Result α := by
  classical
  exact if ok v then
    if ok w then
      if task v = task w then .certify (task v) else .compare v w
    else .certify (task v)
  else if ok w then .certify (task w) else .reject

theorem decideTwo_correct (ok : Trial → Prop) (task : Trial → α) (v w : Trial)
    (cover : ∀ x, ok x → x = v ∨ x = w) :
    (decideTwo ok task v w).contract ok task := by
  classical
  by_cases hv : ok v
  · by_cases hw : ok w
    · by_cases e : task v = task w
      · rw [decideTwo,if_pos hv,if_pos hw,if_pos e]
        exact ⟨⟨v,hv⟩,fun x hx => (cover x hx).elim (congrArg task)
          (fun he => (congrArg task he).trans e.symm)⟩
      · rw [decideTwo,if_pos hv,if_pos hw,if_neg e]
        refine ⟨fun x => ⟨cover x,?_⟩,e⟩
        rintro (rfl|rfl) <;> assumption
    · rw [decideTwo,if_pos hv,if_neg hw]
      refine ⟨⟨v,hv⟩,fun x hx => congrArg task ((cover x hx).resolve_right ?_)⟩
      exact fun e => hw (e ▸ hx)
  · by_cases hw : ok w
    · rw [decideTwo,if_neg hv,if_pos hw]
      refine ⟨⟨w,hw⟩,fun x hx => congrArg task ((cover x hx).resolve_left ?_)⟩
      exact fun e => hv (e ▸ hx)
    · rw [decideTwo,if_neg hv,if_neg hw]
      rintro ⟨x,hx⟩
      rcases cover x hx with rfl|rfl <;> contradiction

def needsView : Result α → Prop
  | .compare _ _ => True
  | _ => False

theorem need_iff {a : Result α} {ok : Trial → Prop} {task : Trial → α}
    (h : a.contract ok task) :
    a.needsView ↔ ∃ v w, ok v ∧ ok w ∧ task v ≠ task w := by
  cases a with
  | reject =>
    change (¬∃ v, ok v) at h
    exact ⟨False.elim, fun ⟨v,_,hv,_⟩ => (h ⟨v,hv⟩).elim⟩
  | certify a =>
    simp only [contract] at h
    exact ⟨False.elim, fun ⟨v,w,hv,hw,hne⟩ => (hne ((h.2 v hv).trans (h.2 w hw).symm)).elim⟩
  | compare v w =>
    simp only [contract] at h
    exact ⟨fun _ => ⟨v,w,(h.1 v).mpr (.inl rfl),(h.1 w).mpr (.inr rfl),h.2⟩,
      fun _ => True.intro⟩

end Result

namespace Record
variable {α : Type} (z : Record)

def accepts (P : Trial → Prop) (v : Trial) := z.fits v ∧ P v

def decide (P : Trial → Prop) (task : Trial → α) :=
  Result.decideTwo (z.accepts P) task (z.lift z.high) (z.lift z.low)

theorem correct (P : Trial → Prop) (task : Trial → α) :
    (z.decide P task).contract (z.accepts P) task :=
  Result.decideTwo_correct _ _ _ _ fun _ hx => two_lifts hx.1

theorem ask_iff (P : Trial → Prop) (task : Trial → α) :
    (z.decide P task).needsView ↔
      ∃ v w, z.accepts P v ∧ z.accepts P w ∧ task v ≠ task w :=
  Result.need_iff (z.correct P task)

/-- Given a choice of extra angle, validate it against both surviving lifts.
Reject an inconsistent reading, even when its diagonal alone would match. -/
def finish (b : Tilt) (G : Cov2) (task : Trial → α) : Result α → Option α
  | .reject => none
  | .certify r => some r
  | .compare v w => by
    classical
    exact if z.prediction b v = G then some (task v)
      else if z.prediction b w = G then some (task w) else none

theorem finish_correct (P : Trial → Prop) (task : Trial → α)
    {b : Tilt} (hb : transverse z.a b) {u : Trial} (hu : z.accepts P u) :
    z.finish b (z.prediction b u) task (z.decide P task) = some (task u) := by
  have h := z.correct P task
  cases hres : z.decide P task with
  | reject =>
    rw [hres,Result.contract] at h
    exact (h ⟨u,hu⟩).elim
  | certify r =>
    rw [hres,Result.contract] at h
    exact congrArg some (h.2 _ hu).symm
  | compare v w =>
    rw [hres,Result.contract] at h
    have h1 := (h.1 v).mpr (.inl rfl)
    rcases (h.1 u).mp hu with rfl|rfl
    · simp [finish]
    · have ne : z.prediction b v ≠ z.prediction b u := by
        intro e
        apply h.2
        exact congrArg task (distinguishes h1.1 hu.1 hb (by rw [e]))
      simp [finish,ne]

theorem fallback (P : Trial → Prop) (task : Trial → α)
    {u : Trial} (hu : z.accepts P u) :
    z.finish z.a.opposite (z.prediction z.a.opposite u) task (z.decide P task) =
      some (task u) :=
  z.finish_correct P task (opposite_ok _) hu

end Record
end DARCIV
