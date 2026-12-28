import DARCIVContinuum.Projection
import DARCIVContinuum.Adaptive
import DARCIV.Initial

/-! Exact cameras after a common front. No restriction on cardinalities. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
open scoped Classical
namespace DARCIV
namespace Continuum

open Geometry
variable {α : Type} (r : Menu.Rig α)

def localPose (d : Detector) : Pose := relative r.target d.pose

def exactOn (V : Set Detector) := ∀ d ∈ V, r.error d = 0
def regular (X : Set Trial) := ∀ v ∈ X, v.regular

theorem viewed (v : Trial) (d : Detector) :
    r.predicted v d = (localPose r d).footprint (v.image r.src) :=
  relative_view r.target d.pose _

theorem image_injective {v w : Trial} (hv : v.regular) (hw : w.regular)
    (eq : v.image r.src = w.image r.src) : v = w :=
  (r.src.inverse_image hv).symm.trans
    ((congrArg r.src.inverse eq).trans (r.src.inverse_image hw))

theorem informative {X : Set Trial} (reg : regular X) (fronts : sameFront r X)
    {d : Detector} (h : cuts r X d) : obliqueToFront (localPose r d) := by
  obtain ⟨v,hv,w,hw,_,m⟩ := h
  intro z
  have eq : r.predicted v d = r.predicted w d := by
    rw [viewed,viewed]
    exact (footprint_iff (Trial.pd (reg v hv) _) (Trial.pd (reg w hw) _)
      (fronts v hv w hw) _).mpr (.inl z)
  have le := (Menu.zero_iff _ _).mpr eq
  have nn := r.nonneg d
  unfold Menu.Rig.margin at m
  linarith

theorem two_views_injective {X : Set Trial} (reg : regular X) (fronts : sameFront r X)
    {d e : Detector} (nd : obliqueToFront (localPose r d)) (ne : obliqueToFront (localPose r e))
    (dif : transverse (localPose r d) (localPose r e)) {v w : Trial} (hv : v ∈ X) (hw : w ∈ X)
    (hd : r.predicted v d = r.predicted w d) (he : r.predicted v e = r.predicted w e) :
    v = w := by
  rw [viewed,viewed] at hd he
  exact image_injective r (reg v hv) (reg w hw)
    (two_planes (Trial.pd (reg v hv) _) (Trial.pd (reg w hw) _) (fronts v hv w hw)
      nd ne dif hd he)

/-- A second detector which distinguishes one pair missed by an informative
first detector separates *all* distinct trials missed by the first. -/
theorem second_direction {X : Set Trial} (reg : regular X) (fronts : sameFront r X)
    {d e : Detector} (nd : obliqueToFront (localPose r d))
    {v w : Trial} (hv : v ∈ X) (hw : w ∈ X) (hvw : v ≠ w)
    (hd : r.predicted v d = r.predicted w d) (he : r.predicted v e ≠ r.predicted w e) :
    obliqueToFront (localPose r e) ∧ transverse (localPose r d) (localPose r e) := by
  rw [viewed,viewed] at hd he
  have neq := mt (image_injective r (reg v hv) (reg w hw)) hvw
  exact (remaining_line (Trial.pd (reg v hv) _) (Trial.pd (reg w hw) _)
    (fronts v hv w hw) neq nd hd _).mp he

theorem pair_covers {X : Set Trial} (reg : regular X) (fronts : sameFront r X)
    {d e : Detector} (zd : r.error d = 0) (ze : r.error e = 0)
    (nd : obliqueToFront (localPose r d)) (ne : obliqueToFront (localPose r e))
    (dif : transverse (localPose r d) (localPose r e)) :
    covers r X {d,e} := by
  intro v hv w hw disagree
  by_cases a : r.predicted v d = r.predicted w d
  · have b : r.predicted v e ≠ r.predicted w e := fun eq =>
      disagree (congrArg r.task (two_views_injective r reg fronts nd ne dif hv hw a eq))
    exact ⟨e,Set.mem_insert_of_mem _ rfl,(exact_margin r ze).mpr b⟩
  · exact ⟨d,Set.mem_insert _ _,(exact_margin r zd).mpr a⟩

theorem missed {X : Set Trial} {d : Detector} (z : r.error d = 0)
    (h : ¬covers r X {d}) :
    ∃ v ∈ X, ∃ w ∈ X, r.task v ≠ r.task w ∧ r.predicted v d = r.predicted w d := by
  unfold covers at h
  push_neg at h
  obtain ⟨v,hv,w,hw,ne,m⟩ := h
  exact ⟨v,hv,w,hw,ne,Classical.byContradiction fun e => not_lt_of_ge (m d rfl) ((exact_margin r z).mpr e)⟩

theorem extend_first {X : Set Trial} {V : Set Detector}
    (reg : regular X) (fronts : sameFront r X) (z : exactOn r V) (cv : covers r X V)
    {d : Detector} (hd : d ∈ V) (use : cuts r X d) (miss : ¬covers r X {d}) :
    ∃ e ∈ V, obliqueToFront (localPose r e) ∧ transverse (localPose r d) (localPose r e) ∧
      covers r X {d,e} := by
  obtain ⟨v,hv,w,hw,ne,eq⟩ := missed r (z d hd) miss
  obtain ⟨e,he,pos⟩ := cv v hv w hw ne
  have nd := informative r reg fronts use
  have uneq : v ≠ w := fun h => ne (congrArg r.task h)
  obtain ⟨ee,df⟩ := second_direction r reg fronts nd hv hw uneq eq ((exact_margin r (z e he)).mp pos)
  exact ⟨e,he,ee,df,pair_covers r reg fronts (z d hd) (z e he) nd ee df⟩

/-- Any solvable exact problem has a fixed list of at most two further
detectors from the stated reachable set. Both sets can be infinite. -/
theorem two_iff {X : Set Trial} {V : Set Detector}
    (reg : regular X) (fronts : sameFront r X) (z : exactOn r V) :
    (∃ rule, correct r X V rule) ↔ basis r X V 2 := by
  rw [policy_iff]
  refine ⟨fun cv => ?_,basis_covers r⟩
  by_cases c : consensus r X
  · obtain ⟨ds,len,sub,eq⟩ := (zero_iff r X V).mpr c
    exact ⟨ds,by omega,sub,eq⟩
  unfold consensus at c
  push_neg at c
  obtain ⟨v,hv,w,hw,ne⟩ := c
  obtain ⟨d,hd,pos⟩ := cv v hv w hw ne
  by_cases one : covers r X {d}
  · have e : menu [d] = {d} := by ext i; simp [menu]
    exact ⟨[d],by simp,by rw [e]; exact Set.singleton_subset_iff.mpr hd,by rwa [e]⟩
  obtain ⟨e,he,_,_,both⟩ := extend_first r reg fronts z cv hd ⟨v,hv,w,hw,ne,pos⟩ one
  have eq : menu [d,e] = {d,e} := by ext i; simp [menu]
  refine ⟨[d,e],by simp,?_,by rwa [eq]⟩
  rw [eq]
  exact Set.insert_subset hd (Set.singleton_subset_iff.mpr he)

/-- One more view always suffices on a residual set with a single-pose
certificate. The logical selector finds such a pose when present. -/
theorem run_one {X : Set Trial} {ds : List Detector}
    (one : ∃ d ∈ ds, covers r X {d}) :
    correct r X (menu ds) (fun g => run r g 1 X ds) := by
  cases ds with
  | nil =>
    obtain ⟨_,h,_⟩ := one
    exact (List.not_mem_nil h).elim
  | cons d ds =>
    intro v hv g hg
    let b := choose r X d ds
    have mem : b ∈ d :: ds := (legal r X d ds).1
    have ok : covers r X {b} := first_if_possible r one
    by_cases c : consensus r X
    · simp only [run_cons,if_pos c]
      exact report_of_consensus r hv c
    have use := useful r (mono r ok (Set.Subset.refl X)
      (show ({b} : Set Detector) ⊆ menu (d :: ds) from Set.singleton_subset_iff.mpr mem)) c
    have cr : consensus r (retain r X b (g b)) := by
      intro u hu w hw
      by_contra ne
      obtain ⟨e,he,p⟩ := ok u hu.1 w hw.1 ne
      rw [Set.mem_singleton_iff.mp he] at p
      exact r.no_joint_fit hu.2 hw.2 p
    simp only [run_cons,if_neg c,if_pos use,run_zero]
    exact report_of_consensus r ⟨hv,hg b mem⟩ cr

theorem residual_single {X : Set Trial} {ds : List Detector}
    (reg : regular X) (fronts : sameFront r X) (z : exactOn r (menu ds))
    (cv : covers r X (menu ds)) {b : Detector} (mem : b ∈ ds) (use : cuts r X b)
    (y : Cov2) (dispute : ¬ consensus r (retain r X b y)) :
    ∃ e ∈ Menu.Rig.dropPose ds b, covers r (retain r X b y) {e} := by
  unfold consensus at dispute
  push_neg at dispute
  obtain ⟨v,hv,w,hw,ne⟩ := dispute
  have miss : ¬ covers r X {b} := by
    intro ok
    obtain ⟨f,hf,m⟩ := ok v hv.1 w hw.1 ne
    rw [Set.mem_singleton_iff.mp hf] at m
    exact r.no_joint_fit hv.2 hw.2 m
  obtain ⟨e,he,_,_,two⟩ := extend_first r reg fronts z cv mem use miss
  have diff : e ≠ b := by rintro rfl; exact miss (by simpa using two)
  refine ⟨e,Menu.Rig.drop_iff.mpr ⟨he,diff⟩,?_⟩
  intro i hi j hj conflict
  obtain ⟨k,hk,m⟩ := two i hi.1 j hj.1 conflict
  rcases Set.mem_insert_iff.mp hk with k0|k1
  · subst k
    exact (r.no_joint_fit hi.2 hj.2 m).elim
  · exact ⟨k,k1,m⟩

/-- This is the actual set-valued selector on the original list of poses.
It never needs more than two requests in the exact common-front regime. -/
theorem run_two_iff {X : Set Trial} {ds : List Detector}
    (reg : regular X) (fronts : sameFront r X) (z : exactOn r (menu ds)) :
    correct r X (menu ds) (fun g => run r g 2 X ds) ↔ covers r X (menu ds) := by
  refine ⟨fun h => necessary r h,fun cv => ?_⟩
  cases ds with
  | nil => exact run_correct r cv (by simp)
  | cons d ds =>
    intro v hv g hg
    by_cases c : consensus r X
    · simp only [run_cons,if_pos c]
      exact report_of_consensus r hv c
    let b := choose r X d ds
    have mem : b ∈ d :: ds := (legal r X d ds).1
    have use := useful r cv c
    let Y := retain r X b (g b)
    have hy : v ∈ Y := ⟨hv,hg b mem⟩
    simp only [run_cons,if_neg c,if_pos use]
    by_cases s : consensus r Y
    · have ready (ys : List Detector) : run r g 1 Y ys = some (r.task v) := by
        cases ys with
        | nil => simp only [run_nil,if_pos s]; exact report_of_consensus r hy s
        | cons f fs => simp only [run_cons,if_pos s]; exact report_of_consensus r hy s
      exact ready _
    · have one := residual_single r reg fronts z cv mem use (g b) s
      exact run_one r one v hy g (fun e he => hg e (Menu.Rig.drop_iff.mp he).1)

/-- A geometric design needing no search over the unknown true motion. -/
theorem transverse_pair {X : Set Trial} (reg : regular X) (fronts : sameFront r X)
    {d e : Detector} (zd : r.error d = 0) (ze : r.error e = 0)
    (nd : obliqueToFront (localPose r d)) (ne : obliqueToFront (localPose r e))
    (dif : transverse (localPose r d) (localPose r e)) :
    correct r X (menu [d,e]) (fun g => run r g 2 X [d,e]) := by
  have eq : menu [d,e] = {d,e} := by ext i; simp [menu]
  apply run_correct r _ (by simp)
  rw [eq]
  exact pair_covers r reg fronts zd ze nd ne dif

end Continuum
end DARCIV
