import DARCIVContinuum.Instrument

/-! A two-pass geometric scan of a finite menu. Neither the trial set nor
the decision predicate occurs in the executable list algorithm. -/
namespace DARCIV.Continuum

def scan {β : Type} (away : β → Bool) (other : β → β → Bool) (ds : List β) : List β :=
  match ds.find? away with
  | none => []
  | some d =>
    match ds.find? (fun e => away e && other d e) with
    | none => [d]
    | some e => [d,e]

end DARCIV.Continuum

noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
open scoped Classical
namespace DARCIV
namespace Continuum

open Geometry
variable {α : Type} (r : Menu.Rig α)

theorem scan_spec {X : Set Trial} {ds : List Detector}
    (reg : regular X) (fr : sameFront r X) (z : exactOn r (menu ds))
    (away : Detector → Bool) (other : Detector → Detector → Bool)
    (test : ∀ d ∈ ds, away d = true ↔ obliqueToFront (localPose r d))
    (diff : ∀ d ∈ ds, ∀ e ∈ ds,
      other d e = true ↔ transverse (localPose r d) (localPose r e)) :
    let plan := scan away other ds
    plan.length ≤ 2 ∧ menu plan ⊆ menu ds ∧
      (covers r X (menu plan) ↔ covers r X (menu ds)) := by
  dsimp only [scan]
  split
  · rename_i none
    have bad := List.find?_eq_none.mp none
    have sub : menu [] ⊆ menu ds := fun _ h => (List.not_mem_nil h).elim
    refine ⟨by simp,sub,fun cv => mono r cv (Set.Subset.refl _) sub,?_⟩
    intro cv v hv w hw ne
    obtain ⟨d,hd,m⟩ := cv v hv w hw ne
    exact (bad d hd ((test d hd).mpr
      (informative r reg fr ⟨v,hv,w,hw,ne,m⟩))).elim
  · rename_i d found
    have hd := List.mem_of_find?_eq_some found
    have nd := (test d hd).mp (List.find?_some found)
    split
    · rename_i none
      have sub : menu [d] ⊆ menu ds :=
        fun _ h => (List.mem_singleton.mp h).symm ▸ hd
      refine ⟨by simp,sub,fun cv => mono r cv (Set.Subset.refl _) sub,?_⟩
      intro cv v hv w hw ne
      refine ⟨d,List.mem_cons_self,(exact_margin r (z d hd)).mpr ?_⟩
      intro eq
      obtain ⟨e,he,m⟩ := cv v hv w hw ne
      obtain ⟨n,t⟩ := second_direction r reg fr nd hv hw
        (fun a => ne (congrArg r.task a)) eq ((exact_margin r (z e he)).mp m)
      exact List.find?_eq_none.mp none e he (Bool.and_eq_true_iff.mpr
        ⟨(test e he).mpr n,(diff d hd e he).mpr t⟩)
    · rename_i e next
      have he := List.mem_of_find?_eq_some next
      have both := List.find?_some next
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp both
      have ok := pair_covers r reg fr (z d hd) (z e he) nd
        ((test e he).mp a) ((diff d hd e he).mp b)
      have eq : menu [d,e] = {d,e} := by ext i; simp [menu]
      have sub : menu [d,e] ⊆ menu ds := by
        rw [eq]; exact Set.insert_subset hd (Set.singleton_subset_iff.mpr he)
      exact ⟨by simp,sub,fun cv => mono r cv (Set.Subset.refl _) sub,fun _ => eq.symm ▸ ok⟩

end Continuum
end DARCIV
