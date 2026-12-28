import DARCIVContinuum.Exact

/-! The plan depends on the supplied reference, registered raw front snapshots,
label and permitted poses. Only the simulated camera response depends on the
unobserved target trial. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
open scoped Classical
namespace DARCIV
namespace Continuum

open Acquisition

theorem support_same {α : Type} (r : Menu.Rig α) (f : Front)
    (h : f.C = front r.src.S) : sameFront r {v | f.supports v} := by
  intro v hv w hw
  have a : spread v.M f.C = f.D := hv.2.2.1
  have b : spread w.M f.C = f.D := hw.2.2.1
  rw [Trial.image,Trial.image,front_advance,front_advance,← h,a,b]

variable {α : Type} (r : Menu.Rig α)

/-- The smallest number of detectors sufficient for a task, truncated at
two. None means no certificate of this form. Tests are over sets. -/
def design (X : Set Trial) (V : Set Detector) : Option (List Detector) :=
  if consensus r X then some [] else
  if h : ∃ d ∈ V, covers r X {d} then some [h.choose] else
  if h : basis r X V 2 then some h.choose else none

theorem design_spec {X : Set Trial} {V : Set Detector} {ds : List Detector}
    (h : design r X V = some ds) :
    ds.length ≤ 2 ∧ menu ds ⊆ V ∧ covers r X (menu ds) := by
  unfold design at h
  split at h
  · rename_i c
    cases h
    exact ⟨by simp,fun _ a => (List.not_mem_nil a).elim,
      fun v hv w hw ne => (ne (c v hv w hw)).elim⟩
  · split at h
    · rename_i one
      cases h
      have eq : menu [one.choose] = {one.choose} := by ext i; simp [menu]
      rw [eq]
      exact ⟨by simp,Set.singleton_subset_iff.mpr one.choose_spec.1,one.choose_spec.2⟩
    · split at h
      · rename_i two
        cases h
        exact two.choose_spec
      · contradiction

theorem available_iff {X : Set Trial} {V : Set Detector}
    (reg : regular X) (fronts : sameFront r X) (z : exactOn r V) :
    (∃ ds, design r X V = some ds) ↔ covers r X V := by
  constructor
  · rintro ⟨ds,h⟩
    obtain ⟨_,sub,cv⟩ := design_spec r h
    exact mono r cv (Set.Subset.refl _) sub
  · intro cv
    have two := (two_iff r reg fronts z).mp ((policy_iff r X V).mpr cv)
    unfold design
    split
    · exact ⟨_,rfl⟩
    · split
      · exact ⟨_,rfl⟩
      · exact ⟨_,rfl⟩

theorem design_minimal {X : Set Trial} {V : Set Detector} {ds : List Detector}
    (h : design r X V = some ds) {ls : List Detector}
    (sub : menu ls ⊆ V) (ok : covers r X (menu ls)) : ds.length ≤ ls.length := by
  have le := (design_spec r h).1
  cases ls with
  | nil =>
    have c := (zero_iff r X V).mp ⟨[],le_rfl,sub,ok⟩
    rw [design,if_pos c] at h
    cases h
    exact le_rfl
  | cons d dl =>
    cases dl with
    | nil =>
      have eq : menu [d] = {d} := by ext i; simp [menu]
      have one : ∃ e ∈ V, covers r X {e} :=
        ⟨d,sub List.mem_cons_self,by rwa [← eq]⟩
      unfold design at h
      split at h
      · cases h; simp
      · cases h
        exact le_rfl
    | cons e es => simp only [List.length_cons]; omega

namespace Sensor
variable {α : Type}

def rig (g : Device) (p : Reference) (task : Trial → α) : Menu.Rig α :=
  ⟨p,g.after.pose,task,fun _ => 0,fun _ => le_rfl⟩

def pool (g : Device) (u : Raw) := {v | (process g u).supports v}

def schedule (g : Device) (p : Reference) (task : Trial → α) (u : Raw)
    (V : Set Detector) := design (rig g p task) (pool g u) V

def captureTable (g : Device) (p : Reference) (v : Trial) (weight : ℝ) (y : V3) :=
  fun d : Detector => d.raw weight (carry g.after.pose.axes (v.image p)) y

def read (g : Device) (p : Reference) (task : Trial → α) (u : Raw)
    (ds : List Detector) (table : Detector → Samples) :=
  run (rig g p task) (fun d => d.read (table d)) ds.length (pool g u) ds

theorem actual_pool (g : Device) (a : State) (x y : V3) {v : Trial} (hv : v.regular) :
    pool g (take g a v x y) =
      {w | w.regular ∧ take g a w x y = take g a v x y} := by
  ext w
  simp only [pool,Set.mem_setOf_eq,calibrated g a x y hv,raw_iff g a x y hv w]

theorem schedule_iff (g : Device) (p : Reference) (task : Trial → α) (u : Raw)
    (V : Set Detector) (h : (process g u).C = front p.S) :
    (∃ ds, schedule g p task u V = some ds) ↔
    covers (rig g p task) (pool g u) V :=
  available_iff _ (fun _ hv => hv.1) (support_same _ _ h) (fun _ _ => rfl)

theorem read_local (g : Device) (p : Reference) (task : Trial → α) (u : Raw)
    (ds : List Detector) {a b : Detector → Samples} (h : ∀ d ∈ ds, a d = b d) :
    read g p task u ds a = read g p task u ds b :=
  local_read _ (fun d hd => congrArg d.read (h d hd)) _ _

theorem read_correct (g : Device) (p : Reference) (task : Trial → α) (u : Raw)
    {V : Set Detector} {ds : List Detector} (sel : schedule g p task u V = some ds)
    {v : Trial} (hv : v ∈ pool g u) {weight : ℝ} (hw : 0 < weight) (y : V3) :
    ds.length ≤ 2 ∧ menu ds ⊆ V ∧
      read g p task u ds (captureTable g p v weight y) = some (task v) := by
  obtain ⟨len,sub,h⟩ := design_spec (rig g p task) sel
  refine ⟨len,sub,run_correct _ h le_rfl v hv _ ?_⟩
  intro d _
  have pd := carry_pd (Trial.pd hv.1 p) (show 0 < g.after.pose.axes.det by
    rw [g.after.pose.oriented]; norm_num)
  change Menu.close 0 _ (d.read (d.raw weight _ y))
  rw [d.exact pd hw y]
  intro i j
  simp [Menu.Rig.predicted,rig]

/-- An actual record and arbitrary hidden regular trial. The chosen list
is a function only of the record and the supplied design inputs. -/
theorem from_snapshots (g : Device) (a : State) (task : Trial → α) (V : Set Detector)
    (x y : V3) {v : Trial} (hv : v.regular)
    (cv : covers (rig g a.ref task) (pool g (take g a v x y)) V) :
    let u := take g a v x y
    ∃ ds, schedule g a.ref task u V = some ds ∧ ds.length ≤ 2 ∧ menu ds ⊆ V ∧
      ∀ w : Trial, w.regular → take g a w x y = u →
        read g a.ref task u ds (captureTable g a.ref w a.weight y) = some (task w) := by
  obtain ⟨ds,sel⟩ := (schedule_iff g a.ref task _ V (process_valid g a x y hv).2.1).mpr cv
  obtain ⟨le,sub,_⟩ := design_spec _ sel
  refine ⟨ds,sel,le,sub,fun w hw eq => ?_⟩
  have mem : w ∈ pool g (take g a v x y) := by
    rw [actual_pool g a x y hv]
    exact ⟨hw,eq⟩
  exact (read_correct g a.ref task _ sel mem a.ext y).2.2

end Sensor

end Continuum
end DARCIV
