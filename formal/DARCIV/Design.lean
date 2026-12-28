import DARCIV.Menu

/-!
Decision-directed camera selection. The list of trials is supplied and exact.
A request consumes a detector, observes its decoded footprint and retains every
trial within its error box. The selection objective is a heuristic for the
number of requests. Its worst-case correctness has a precise criterion.
-/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
open scoped Classical
namespace DARCIV
namespace Menu

structure Rig (α : Type) where
  src : Reference
  target : Pose
  task : Trial → α
  error : Detector → ℝ
  nonneg : ∀ d, 0 ≤ error d

namespace Rig
variable {α : Type} (r : Rig α)

def predicted (v : Trial) (d : Detector) :=
  d.pose.footprint (carry r.target.axes (v.image r.src))

def margin (v w : Trial) (d : Detector) :=
  gap (r.predicted v d) (r.predicted w d) - 2 * r.error d

def fits (ds : List Detector) (v : Trial) (obs : Detector → Cov2) :=
  ∀ d ∈ ds, close (r.error d) (r.predicted v d) (obs d)

def covers (xs : List Trial) (ds : List Detector) :=
  ∀ v ∈ xs, ∀ w ∈ xs, r.task v ≠ r.task w → ∃ d ∈ ds, 0 < r.margin v w d

def correct (xs : List Trial) (ds : List Detector)
    (rule : (Detector → Cov2) → Option α) :=
  ∀ v ∈ xs, ∀ obs, r.fits ds v obs → rule obs = some (r.task v)

/-- If two differently labelled trials overlap at every pose, the table of
midpoints is compatible with both. No adaptive use of that table can help. -/
theorem necessary {xs : List Trial} {ds : List Detector}
    {rule : (Detector → Cov2) → Option α} (ok : r.correct xs ds rule) : r.covers xs ds := by
  intro v hv w hw ne
  by_contra h
  let obs := fun d => mid (r.predicted v d) (r.predicted w d)
  have both (d) (hd : d ∈ ds) :
      close (r.error d) (r.predicted v d) (obs d) ∧
      close (r.error d) (r.predicted w d) (obs d) := by
    apply shared
    exact sub_nonpos.mp (le_of_not_gt fun pos => h ⟨d,hd,pos⟩)
  exact ne (Option.some.inj ((ok v hv obs (fun d hd => (both d hd).1)).symm.trans
    (ok w hw obs (fun d hd => (both d hd).2))))

/-- Ordered pairs of candidates whose answers differ. Each unordered pair
contributes twice, with no effect on the choice of detector. -/
def conflicts (xs : List Trial) :=
  xs.flatMap fun v => (xs.filter fun w => decide (r.task v ≠ r.task w)).map fun w => (v,w)

def cuts (xs : List Trial) (d : Detector) :=
  (r.conflicts xs).filter fun p => decide (0 < r.margin p.1 p.2 d)

def count (xs : List Trial) (d : Detector) : ℝ := ((r.cuts xs d).length : ℝ)

def worst (xs : List Trial) (d : Detector) : ℝ :=
  ((r.conflicts xs).map (fun p => r.margin p.1 p.2 d)).min?.getD 0

theorem mem_cuts {xs : List Trial} {d : Detector} {v w : Trial} :
    (v,w) ∈ r.cuts xs d ↔ v ∈ xs ∧ w ∈ xs ∧ r.task v ≠ r.task w ∧ 0 < r.margin v w d := by
  simp only [cuts,conflicts,List.mem_filter,List.mem_flatMap,List.mem_map,Prod.mk.injEq,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨_,hv,_,⟨hw,ne⟩,rfl,rfl⟩,pos⟩
    exact ⟨hv,hw,ne,pos⟩
  · rintro ⟨hv,hw,ne,pos⟩
    exact ⟨⟨v,hv,w,⟨hw,ne⟩,rfl,rfl⟩,pos⟩

theorem count_pos {xs : List Trial} {d : Detector} :
    0 < r.count xs d ↔
      ∃ v ∈ xs, ∃ w ∈ xs, r.task v ≠ r.task w ∧ 0 < r.margin v w d := by
  rw [count,Nat.cast_pos,List.length_pos_iff_exists_mem]
  constructor
  · rintro ⟨⟨v,w⟩,h⟩
    obtain ⟨hv,hw,ne,pos⟩ := r.mem_cuts.mp h
    exact ⟨v,hv,w,hw,ne,pos⟩
  · rintro ⟨v,hv,w,hw,ne,pos⟩
    exact ⟨(v,w), r.mem_cuts.mpr ⟨hv,hw,ne,pos⟩⟩

/-- First maximise the number of cross-answer pairs separated. Break ties by
the smallest signed margin across all cross-answer pairs, then menu order. -/
def choose (xs : List Trial) (d : Detector) (ds : List Detector) :=
  let leader := pick (r.count xs) d ds
  pick (r.worst xs) leader ((d :: ds).filter fun e => decide (r.count xs e = r.count xs leader))

theorem chosen (xs : List Trial) (d : Detector) (ds : List Detector) :
    let b := r.choose xs d ds
    b ∈ d :: ds ∧ ∀ e ∈ d :: ds, r.count xs e ≤ r.count xs b ∧
      (r.count xs e = r.count xs b → r.worst xs e ≤ r.worst xs b) := by
  let a := pick (r.count xs) d ds
  let l := (d :: ds).filter fun e => decide (r.count xs e = r.count xs a)
  let b := r.choose xs d ds
  have ha : a ∈ d :: ds ∧ ∀ e ∈ d :: ds, r.count xs e ≤ r.count xs a :=
    pick_correct _ _ _
  have hb : b ∈ a :: l ∧ ∀ e ∈ a :: l, r.worst xs e ≤ r.worst xs b :=
    pick_correct _ _ _
  have eq : b ∈ d :: ds ∧ r.count xs b = r.count xs a := by
    rcases List.mem_cons.mp hb.1 with e|e
    · rw [e]
      exact ⟨ha.1,rfl⟩
    · obtain ⟨mem,yes⟩ := List.mem_filter.mp e
      exact ⟨mem,of_decide_eq_true yes⟩
  refine ⟨eq.1,fun e he => ⟨(ha.2 e he).trans_eq eq.2.symm,fun same => hb.2 e ?_⟩⟩
  have h := same.trans eq.2
  exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨he,decide_eq_true h⟩)

def keep (xs : List Trial) (d : Detector) (x : Cov2) :=
  xs.filter fun v => decide (close (r.error d) (r.predicted v d) x)

def dropPose (ds : List Detector) (d : Detector) :=
  ds.filter fun e => decide (e ≠ d)

theorem keep_iff {xs : List Trial} {d : Detector} {x : Cov2} {v : Trial} :
    v ∈ r.keep xs d x ↔ v ∈ xs ∧ close (r.error d) (r.predicted v d) x := by
  simp only [keep,List.mem_filter,decide_eq_true_eq]

theorem drop_iff {ds : List Detector} {d e : Detector} :
    e ∈ dropPose ds d ↔ e ∈ ds ∧ e ≠ d := by
  simp only [dropPose,List.mem_filter,decide_eq_true_eq]

theorem no_joint_fit {v w : Trial} {d : Detector} {x : Cov2}
    (a : close (r.error d) (r.predicted v d) x)
    (b : close (r.error d) (r.predicted w d) x) : ¬ 0 < r.margin v w d :=
  not_lt_of_ge (sub_nonpos.mpr (triangle a b))

/-- An informative pose removes at least one trial whatever value is read. -/
theorem shrinks {xs : List Trial} {d : Detector} (pos : 0 < r.count xs d) (x : Cov2) :
    (r.keep xs d x).length < xs.length := by
  obtain ⟨v,hv,w,hw,_,sep⟩ := r.count_pos.mp pos
  apply List.length_filter_lt_length_iff_exists.mpr
  by_cases h : close (r.error d) (r.predicted v d) x
  · exact ⟨w,hw,fun hw' => r.no_joint_fit h (of_decide_eq_true hw') sep⟩
  · exact ⟨v,hv,fun hv' => h (of_decide_eq_true hv')⟩

theorem consumes {ds : List Detector} {d : Detector} (hd : d ∈ ds) :
    (dropPose ds d).length < ds.length := by
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨d,hd,fun h => (of_decide_eq_true h) rfl⟩

/-- A previously observed footprint cannot separate two survivors. All
still-disputed pairs retain a separating detector in the remaining menu. -/
theorem residual {xs : List Trial} {ds : List Detector}
    (h : r.covers xs ds) (d : Detector) (x : Cov2) :
    r.covers (r.keep xs d x) (dropPose ds d) := by
  intro v hv w hw ne
  obtain ⟨mv,fv⟩ := r.keep_iff.mp hv
  obtain ⟨mw,fw⟩ := r.keep_iff.mp hw
  obtain ⟨e,he,pos⟩ := h v mv w mw ne
  refine ⟨e,drop_iff.mpr ⟨he,?_⟩,pos⟩
  rintro rfl
  exact r.no_joint_fit fv fw pos

/-- Each recursive call requests exactly one new footprint. Abstain on
inconsistency, exhausted budget, or unresolved disagreement with no cut. -/
def run (obs : Detector → Cov2) (n : ℕ) : List Trial → List Detector → Option α :=
  Nat.rec (motive := fun _ => List Trial → List Detector → Option α)
    (fun xs _ => match xs with
      | [] => none
      | v :: vs => if ∀ w ∈ v :: vs, r.task v = r.task w then some (r.task v) else none)
    (fun _ next xs ds => match xs with
      | [] => none
      | v :: vs =>
        if ∀ w ∈ v :: vs, r.task v = r.task w then some (r.task v)
        else match ds with
          | [] => none
          | d :: rest =>
            let b := r.choose (v :: vs) d rest
            if 0 < r.count (v :: vs) b then
              next (r.keep (v :: vs) b (obs b)) (dropPose (d :: rest) b)
            else none)
    n

private theorem run_zero (obs : Detector → Cov2) (v : Trial) (vs : List Trial)
    (ds : List Detector) :
    r.run obs 0 (v :: vs) ds =
      if ∀ w ∈ v :: vs, r.task v = r.task w then some (r.task v) else none := rfl

private theorem run_succ (obs : Detector → Cov2) (n : ℕ) (v : Trial) (vs : List Trial)
    (ds : List Detector) :
    r.run obs (n+1) (v :: vs) ds =
      if ∀ w ∈ v :: vs, r.task v = r.task w then some (r.task v)
      else match ds with
        | [] => none
        | d :: rest =>
          let b := r.choose (v :: vs) d rest
          if 0 < r.count (v :: vs) b then
            r.run obs n (r.keep (v :: vs) b (obs b)) (dropPose (d :: rest) b)
          else none := rfl

def budget (xs : List Trial) (ds : List Detector) :=
  min ds.length (xs.length - 1)

/-- An exhaustive, covered bank needs at most the smaller of the number of
poses and the number of trials minus one. This bound need not be optimal. -/
theorem run_correct {xs : List Trial} {ds : List Detector} {n : ℕ}
    (h : r.covers xs ds) (enough : budget xs ds ≤ n) :
    r.correct xs ds (fun obs => r.run obs n xs ds) := by
  induction n generalizing xs ds with
  | zero =>
    intro u hu obs _
    cases xs with
    | nil => exact (List.not_mem_nil hu).elim
    | cons v vs =>
      have all : ∀ w ∈ v :: vs, r.task v = r.task w := by
        intro w hw
        by_contra ne
        obtain ⟨d,hd,_⟩ := h v List.mem_cons_self w hw ne
        have dp := List.length_pos_iff_exists_mem.mpr ⟨d,hd⟩
        have wp : 0 < vs.length := by
          rcases List.mem_cons.mp hw with eq|mem
          · exact (ne (congrArg r.task eq.symm)).elim
          · exact List.length_pos_iff_exists_mem.mpr ⟨w,mem⟩
        simp only [budget,List.length_cons] at enough
        omega
      simp only [run_zero,if_pos all]
      exact congrArg some (all u hu)
  | succ n ih =>
    intro u hu obs fit
    cases xs with
    | nil => exact (List.not_mem_nil hu).elim
    | cons v vs =>
      by_cases all : ∀ w ∈ v :: vs, r.task v = r.task w
      · cases ds <;> simp only [run_succ,if_pos all] <;> exact congrArg some (all u hu)
      push_neg at all
      obtain ⟨w,hw,ne⟩ := all
      obtain ⟨e,he,sep⟩ := h v List.mem_cons_self w hw ne
      cases ds with
      | nil => exact (List.not_mem_nil he).elim
      | cons d rest =>
        let b := r.choose (v :: vs) d rest
        have sel := r.chosen (v :: vs) d rest
        have good : 0 < r.count (v :: vs) b :=
          lt_of_lt_of_le (r.count_pos.mpr ⟨v,List.mem_cons_self,w,hw,ne,sep⟩) (sel.2 e he).1
        have budget' : budget (r.keep (v :: vs) b (obs b)) (dropPose (d :: rest) b) ≤ n := by
          have fewer := r.shrinks good (obs b)
          have left : (dropPose (d :: rest) b).length < (d :: rest).length := consumes sel.1
          unfold budget at *
          omega
        have hu' : u ∈ r.keep (v :: vs) b (obs b) := r.keep_iff.mpr ⟨hu,fit b sel.1⟩
        have fit' : r.fits (dropPose (d :: rest) b) u obs :=
          fun f hf => fit f (drop_iff.mp hf).1
        have disagree : ¬ ∀ a ∈ v :: vs, r.task v = r.task a := fun t => ne (t w hw)
        unfold b at good
        simp only [run_succ,if_neg disagree,if_pos good]
        exact ih (r.residual h b (obs b)) budget' u hu' obs fit'

/-- The greedy acquisition rule succeeds uniformly exactly when every
cross-answer pair has a separating pose. Different pairs may use different
poses. The equivalence concerns correctness, not minimum acquisition cost. -/
theorem greedy_iff (xs : List Trial) (ds : List Detector) :
    r.correct xs ds (fun obs => r.run obs (budget xs ds) xs ds) ↔ r.covers xs ds :=
  ⟨fun ok => r.necessary ok,fun h => r.run_correct h le_rfl⟩

theorem policy_iff (xs : List Trial) (ds : List Detector) :
    (∃ rule, r.correct xs ds rule) ↔ r.covers xs ds :=
  ⟨fun ⟨_,ok⟩ => r.necessary ok,fun h => ⟨_,(r.greedy_iff xs ds).mpr h⟩⟩

/-- A test of a *single* observed footprint at a specified pose. -/
def decidesAt (xs : List Trial) (d : Detector) :=
  ∃ read : Cov2 → Option α, ∀ v ∈ xs, ∀ x, close (r.error d) (r.predicted v d) x →
    read x = some (r.task v)

theorem single_iff (xs : List Trial) (d : Detector) :
    r.decidesAt xs d ↔ r.covers xs [d] := by
  rw [← r.policy_iff]
  constructor
  · rintro ⟨read,h⟩
    exact ⟨fun obs => read (obs d),fun v hv obs ht => h v hv (obs d) (ht d List.mem_cons_self)⟩
  · rintro ⟨rule,h⟩
    refine ⟨fun x => rule (fun _ => x),fun v hv x hx => h v hv _ ?_⟩
    intro e he
    rw [List.mem_singleton.mp he]
    exact hx

theorem full_count_iff (xs : List Trial) (d : Detector) :
    r.decidesAt xs d ↔ (r.cuts xs d).length = (r.conflicts xs).length := by
  rw [r.single_iff,cuts,List.length_filter_eq_length_iff]
  constructor
  · intro h vw hm
    obtain ⟨v,w⟩ := vw
    simp only [conflicts,List.mem_flatMap,List.mem_map,List.mem_filter,
      Prod.mk.injEq,decide_eq_true_eq] at hm
    obtain ⟨i,hv,j,⟨hw,ne⟩,rfl,rfl⟩ := hm
    obtain ⟨e,he,pos⟩ := h _ hv _ hw ne
    rw [List.mem_singleton.mp he] at pos
    exact decide_eq_true pos
  · intro h v hv w hw ne
    have hm : (v,w) ∈ r.conflicts xs := by
      simp only [conflicts,List.mem_flatMap,List.mem_map,List.mem_filter,
        Prod.mk.injEq,decide_eq_true_eq]
      exact ⟨v,hv,w,⟨hw,ne⟩,rfl,rfl⟩
    exact ⟨d,List.mem_cons_self,of_decide_eq_true (h (v,w) hm)⟩

/-- The greedy criterion never overlooks a pose which would settle the
decision uniformly in a single measurement. -/
theorem one_pose_iff (xs : List Trial) (d : Detector) (ds : List Detector) :
    r.decidesAt xs (r.choose xs d ds) ↔ ∃ e ∈ d :: ds, r.decidesAt xs e := by
  have h := r.chosen xs d ds
  refine ⟨fun ok => ⟨_,h.1,ok⟩,?_⟩
  rintro ⟨e,he,ok⟩
  rw [r.full_count_iff] at ok ⊢
  have le : (r.cuts xs e).length ≤ (r.cuts xs (r.choose xs d ds)).length :=
    Nat.cast_le (α := ℝ) |>.mp (h.2 e he).1
  rw [ok] at le
  exact le_antisymm (List.length_filter_le _ _) le

/-- Even without uniform separation and with an arbitrary request budget,
any returned answer agrees with every hypothesis that fits the data. -/
theorem sound {xs : List Trial} {ds : List Detector} {v : Trial} {obs : Detector → Cov2}
    {answer : α} {n : ℕ} (hv : v ∈ xs) (hf : r.fits ds v obs)
    (h : r.run obs n xs ds = some answer) : answer = r.task v := by
  induction n generalizing xs ds with
  | zero =>
    cases xs with
    | nil => exact (List.not_mem_nil hv).elim
    | cons w ws =>
      simp only [run_zero] at h
      split at h
      · rename_i all
        exact (Option.some.inj h).symm.trans (all v hv)
      · contradiction
  | succ n ih =>
    cases xs with
    | nil => exact (List.not_mem_nil hv).elim
    | cons w ws =>
      cases ds with
      | nil =>
        simp only [run_succ] at h
        split at h
        · rename_i all
          exact (Option.some.inj h).symm.trans (all v hv)
        · contradiction
      | cons d ds =>
        simp only [run_succ] at h
        split at h
        · rename_i all
          exact (Option.some.inj h).symm.trans (all v hv)
        · split at h
          · have mem := (r.chosen (w :: ws) d ds).1
            exact ih (r.keep_iff.mpr ⟨hv,hf _ mem⟩) (fun e he => hf e (drop_iff.mp he).1) h
          · contradiction

end Rig
end Menu
end DARCIV
