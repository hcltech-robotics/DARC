import DARCIVContinuum.Separation

/-! A finite list of permitted detectors, with an arbitrary surviving set.
The logical tests are noncomputable on a general predicate. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
open scoped Classical
namespace DARCIV
namespace Continuum

variable {α : Type} (r : Menu.Rig α)

def cuts (X : Set Trial) (d : Detector) : Prop :=
  ∃ v ∈ X, ∃ w ∈ X, r.task v ≠ r.task w ∧ 0 < r.margin v w d

def score (X : Set Trial) (d : Detector) : ℝ :=
  if covers r X {d} then 2 else if cuts r X d then 1 else 0

def choose (X : Set Trial) (d : Detector) (ds : List Detector) :=
  Menu.pick (score r X) d ds

theorem legal (X : Set Trial) (d : Detector) (ds : List Detector) :
    choose r X d ds ∈ d :: ds ∧
    ∀ e ∈ d :: ds, score r X e ≤ score r X (choose r X d ds) :=
  Menu.pick_correct _ _ _

theorem first_if_possible {X : Set Trial} {d : Detector} {ds : List Detector}
    (one : ∃ e ∈ d :: ds, covers r X {e}) : covers r X {choose r X d ds} := by
  obtain ⟨e,he,h⟩ := one
  have high := (legal r X d ds).2 e he
  rw [score,if_pos h] at high
  by_contra bad
  rw [score,if_neg bad] at high
  split at high <;> norm_num at high

theorem useful {X : Set Trial} {d : Detector} {ds : List Detector}
    (cv : covers r X (menu (d :: ds))) (nc : ¬ consensus r X) :
    cuts r X (choose r X d ds) := by
  unfold consensus at nc
  push_neg at nc
  obtain ⟨v,hv,w,hw,ne⟩ := nc
  obtain ⟨e,he,p⟩ := cv v hv w hw ne
  have he' : cuts r X e := ⟨v,hv,w,hw,ne,p⟩
  let b := choose r X d ds
  have high : score r X e ≤ score r X b := (legal r X d ds).2 e he
  by_cases hb : covers r X {b}
  · obtain ⟨f,hf,m⟩ := hb v hv w hw ne
    rw [Set.mem_singleton_iff.mp hf] at m
    exact ⟨v,hv,w,hw,ne,m⟩
  · by_contra h
    have bad : ¬ cuts r X b := h
    simp only [score,if_neg hb,if_neg bad,if_pos he'] at high
    split at high <;> norm_num at high

theorem retains_cover {X : Set Trial} {ds : List Detector} (cv : covers r X (menu ds))
    (d : Detector) (y : Cov2) :
    covers r (retain r X d y) (menu (Menu.Rig.dropPose ds d)) := by
  intro v hv w hw ne
  obtain ⟨e,he,pos⟩ := cv v hv.1 w hw.1 ne
  refine ⟨e,Menu.Rig.drop_iff.mpr ⟨he,?_⟩,pos⟩
  rintro rfl
  exact r.no_joint_fit hv.2 hw.2 pos

theorem strict_reduction {X : Set Trial} {d : Detector} (h : cuts r X d) (y : Cov2) :
    retain r X d y ⊂ X := by
  obtain ⟨v,hv,w,hw,_,sep⟩ := h
  exact ⟨fun _ hx => hx.1,fun sub => r.no_joint_fit (sub hv).2 (sub hw).2 sep⟩

/-- A fuel unit pays for one query. The update reads only the chosen entry. -/
def run (g : Detector → Cov2) (n : ℕ) : Set Trial → List Detector → Option α :=
  Nat.rec (motive := fun _ => Set Trial → List Detector → Option α)
    (fun X _ => report r X)
    (fun _ next X ds => if consensus r X then report r X else
      match ds with
      | [] => none
      | d :: rest =>
        let b := choose r X d rest
        if cuts r X b then next (retain r X b (g b)) (Menu.Rig.dropPose ds b)
        else none)
    n

theorem run_zero (g : Detector → Cov2) (X : Set Trial) (ds : List Detector) :
    run r g 0 X ds = report r X := rfl

theorem run_cons (g : Detector → Cov2) (n : ℕ) (X : Set Trial) (d : Detector)
    (ds : List Detector) :
    run r g (n+1) X (d :: ds) =
      if consensus r X then report r X else
        let b := choose r X d ds
        if cuts r X b then run r g n (retain r X b (g b))
          (Menu.Rig.dropPose (d :: ds) b)
        else none := rfl

theorem run_nil (g : Detector → Cov2) (n : ℕ) (X : Set Trial) :
    run r g (n+1) X [] = if consensus r X then report r X else none := rfl

theorem local_read {g g' : Detector → Cov2} {ds : List Detector}
    (same : ∀ d ∈ ds, g d = g' d) (n : ℕ) (X : Set Trial) :
    run r g n X ds = run r g' n X ds := by
  induction n generalizing X ds with
  | zero => rfl
  | succ n ih =>
    cases ds with
    | nil => rw [run_nil,run_nil]
    | cons d ds =>
      simp only [run_cons]
      rw [same _ (legal r X d ds).1]
      rw [ih (ds := Menu.Rig.dropPose (d :: ds) (choose r X d ds))
        (fun e he => same e (Menu.Rig.drop_iff.mp he).1)]

theorem sound {X : Set Trial} {ds : List Detector} {v : Trial}
    {g : Detector → Cov2} {n : ℕ} {a : α} (hv : v ∈ X)
    (hg : fits r (menu ds) v g) (out : run r g n X ds = some a) : a = r.task v := by
  induction n generalizing X ds with
  | zero => exact report_sound r hv out
  | succ n ih =>
    cases ds with
    | nil =>
      rw [run_nil] at out
      split at out
      · exact report_sound r hv out
      · contradiction
    | cons d ds =>
      simp only [run_cons] at out
      split at out
      · exact report_sound r hv out
      · split at out
        · apply ih _ _ out
          · exact ⟨hv,hg _ (legal r X d ds).1⟩
          · exact fun e he => hg e (Menu.Rig.drop_iff.mp he).1
        · contradiction

theorem run_correct {X : Set Trial} {ds : List Detector} {n : ℕ}
    (cv : covers r X (menu ds)) (enough : ds.length ≤ n) :
    correct r X (menu ds) (fun g => run r g n X ds) := by
  induction n generalizing X ds with
  | zero =>
    have he := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero enough)
    subst ds
    have c : consensus r X := by
      intro v hv w hw
      by_contra ne
      obtain ⟨d,hd,_⟩ := cv v hv w hw ne
      exact (List.not_mem_nil hd).elim
    exact fun _ hv _ _ => report_of_consensus r hv c
  | succ n ih =>
    intro v hv g hg
    by_cases c : consensus r X
    · cases ds with
      | nil => simpa only [run_nil,if_pos c] using report_of_consensus r hv c
      | cons d ds => simpa only [run_cons,if_pos c] using report_of_consensus r hv c
    cases ds with
    | nil =>
      exfalso
      apply c
      intro u hu w hw
      by_contra ne
      obtain ⟨d,hd,_⟩ := cv u hu w hw ne
      exact (List.not_mem_nil hd).elim
    | cons d ds =>
      have hit := useful r cv c
      let b := choose r X d ds
      have mem : b ∈ d :: ds := (legal r X d ds).1
      have len : (Menu.Rig.dropPose (d :: ds) b).length ≤ n :=
        Nat.le_of_lt_succ (lt_of_lt_of_le (Menu.Rig.consumes mem) enough)
      simp only [run_cons,if_neg c,if_pos hit]
      exact ih (retains_cover r cv b (g b)) len v ⟨hv,hg b mem⟩ g
        (fun e he => hg e (Menu.Rig.drop_iff.mp he).1)

/-- No finiteness assumption on X. In particular no sampled bank occurs. -/
theorem finite_menu_iff (X : Set Trial) (ds : List Detector) :
    correct r X (menu ds) (fun g => run r g ds.length X ds) ↔ covers r X (menu ds) :=
  ⟨fun h => necessary r h,fun c => run_correct r c le_rfl⟩

theorem basis_iff (X : Set Trial) (V : Set Detector) (n : ℕ) :
    basis r X V n ↔ ∃ ds : List Detector, ds.length ≤ n ∧ menu ds ⊆ V ∧
      correct r X (menu ds) (fun g => run r g ds.length X ds) := by
  simp only [basis,finite_menu_iff]

end Continuum
end DARCIV
