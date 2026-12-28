import DARCIV.Design

/-! Exact decision separation over arbitrary sets of trials and detectors. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
open scoped Classical
namespace DARCIV
namespace Continuum

variable {α : Type} (r : Menu.Rig α)

def fits (V : Set Detector) (v : Trial) (g : Detector → Cov2) : Prop :=
  ∀ d ∈ V, Menu.close (r.error d) (r.predicted v d) (g d)

def covers (X : Set Trial) (V : Set Detector) : Prop :=
  ∀ v ∈ X, ∀ w ∈ X, r.task v ≠ r.task w → ∃ d ∈ V, 0 < r.margin v w d

def correct (X : Set Trial) (V : Set Detector)
    (rule : (Detector → Cov2) → Option α) : Prop :=
  ∀ v ∈ X, ∀ g, fits r V v g → rule g = some (r.task v)

def consensus (X : Set Trial) : Prop :=
  ∀ v ∈ X, ∀ w ∈ X, r.task v = r.task w

def report (X : Set Trial) : Option α :=
  if h : X.Nonempty ∧ consensus r X then some (r.task h.1.choose) else none

def retain (X : Set Trial) (d : Detector) (y : Cov2) : Set Trial :=
  {v | v ∈ X ∧ Menu.close (r.error d) (r.predicted v d) y}

def posterior (X : Set Trial) (V : Set Detector) (g : Detector → Cov2) : Set Trial :=
  {v | v ∈ X ∧ fits r V v g}

def menu (ds : List Detector) : Set Detector := {d | d ∈ ds}

def basis (X : Set Trial) (V : Set Detector) (n : ℕ) : Prop :=
  ∃ ds : List Detector, ds.length ≤ n ∧ menu ds ⊆ V ∧ covers r X (menu ds)

def sameFront (X : Set Trial) : Prop :=
  ∀ v ∈ X, ∀ w ∈ X, front (v.image r.src) = front (w.image r.src)

theorem report_of_consensus {X : Set Trial} {v : Trial} (hv : v ∈ X) (c : consensus r X) :
    report r X = some (r.task v) := by
  have h : X.Nonempty ∧ consensus r X := ⟨⟨v,hv⟩,c⟩
  rw [report,dif_pos h]
  exact congrArg some (c _ h.1.choose_spec _ hv)

theorem report_sound {X : Set Trial} {v : Trial} {a : α}
    (hv : v ∈ X) (h : report r X = some a) : a = r.task v := by
  unfold report at h
  split at h
  · rename_i he
    exact (Option.some.inj h).symm.trans (he.2 _ he.1.choose_spec _ hv)
  · contradiction

theorem necessary {X : Set Trial} {V : Set Detector} {rule : (Detector → Cov2) → Option α}
    (ok : correct r X V rule) : covers r X V := by
  intro v hv w hw ne
  by_contra h
  let g := fun d => Menu.mid (r.predicted v d) (r.predicted w d)
  have both (d) (hd : d ∈ V) :
      Menu.close (r.error d) (r.predicted v d) (g d) ∧
      Menu.close (r.error d) (r.predicted w d) (g d) := by
    apply Menu.shared
    exact sub_nonpos.mp (le_of_not_gt fun pos => h ⟨d,hd,pos⟩)
  exact ne (Option.some.inj ((ok v hv g (fun d hd => (both d hd).1)).symm.trans
    (ok w hw g (fun d hd => (both d hd).2))))

theorem common_reading {X : Set Trial} {V : Set Detector}
    (h : covers r X V) (g : Detector → Cov2) : consensus r (posterior r X V g) := by
  intro v hv w hw
  by_contra ne
  obtain ⟨d,hd,pos⟩ := h v hv.1 w hw.1 ne
  exact r.no_joint_fit (hv.2 d hd) (hw.2 d hd) pos

theorem table_correct {X : Set Trial} {V : Set Detector} (h : covers r X V) :
    correct r X V (fun g => report r (posterior r X V g)) := by
  intro v hv g hg
  exact report_of_consensus r ⟨hv,hg⟩ (common_reading r h g)

/-- A complete observation table can determine a decision precisely when
each pair of conflicting answers has at least one strictly separating pose.
There is no cardinality or topological assumption on either set. -/
theorem policy_iff (X : Set Trial) (V : Set Detector) :
    (∃ rule, correct r X V rule) ↔ covers r X V :=
  ⟨fun ⟨_,ok⟩ => necessary r ok,fun h => ⟨_,table_correct r h⟩⟩

theorem mono {X Y : Set Trial} {V W : Set Detector} (h : covers r X V)
    (sub : Y ⊆ X) (more : V ⊆ W) : covers r Y W := by
  intro v hv w hw ne
  obtain ⟨d,hd,m⟩ := h v (sub hv) w (sub hw) ne
  exact ⟨d,more hd,m⟩

theorem basis_covers {X : Set Trial} {V : Set Detector} {n : ℕ}
    (h : basis r X V n) : covers r X V := by
  obtain ⟨_,_,sub,ok⟩ := h
  exact mono r ok (Set.Subset.refl X) sub

theorem zero_iff (X : Set Trial) (V : Set Detector) :
    basis r X V 0 ↔ consensus r X := by
  constructor
  · rintro ⟨ds,len,_,ok⟩ v hv w hw
    have e : ds = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
    subst ds
    by_contra ne
    obtain ⟨d,hd,_⟩ := ok v hv w hw ne
    exact (List.not_mem_nil hd).elim
  · intro h
    exact ⟨[],le_rfl,fun _ h' => (List.not_mem_nil h').elim,
      fun v hv w hw ne => (ne (h v hv w hw)).elim⟩

theorem singleton (X : Set Trial) (d : Detector) :
    (∃ read : Cov2 → Option α, ∀ v ∈ X, ∀ y,
      Menu.close (r.error d) (r.predicted v d) y → read y = some (r.task v)) ↔
      covers r X {d} := by
  rw [← policy_iff]
  constructor
  · rintro ⟨read,h⟩
    exact ⟨fun g => read (g d),fun v hv g hg => h v hv (g d) (hg d rfl)⟩
  · rintro ⟨rule,h⟩
    refine ⟨fun y => rule (fun _ => y),fun v hv y hy => h v hv _ ?_⟩
    intro e he
    rw [Set.mem_singleton_iff.mp he]
    exact hy

theorem restrict_list (xs : List Trial) (ds : List Detector) :
    covers r {v | v ∈ xs} (menu ds) ↔ r.covers xs ds := Iff.rfl

theorem exact_margin {v w : Trial} {d : Detector} (z : r.error d = 0) :
    0 < r.margin v w d ↔ r.predicted v d ≠ r.predicted w d := by
  rw [Menu.Rig.margin,z,mul_zero,sub_zero,← not_le,Menu.zero_iff]

end Continuum
end DARCIV
