import DARCIVContinuum.Guard
import DARCIVContinuum.Scan

/-! The two-detector worst case and a strictly cheaper decision on the
same unrestricted family, using the same known reference. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
open scoped Classical
namespace DARCIV
namespace Continuum

namespace Optima
open Geometry Boundary Set

def pool : Set Trial := {v | Example.forms.supports v}
def ideal {α : Type} (task : Trial → α) : Menu.Rig α :=
  ⟨Example.src, Sharp.straight.pose, task, fun _ => 0, fun _ => le_rfl⟩

theorem prediction {α : Type} (task : Trial → α) (d : Detector) (v : Trial) :
    (ideal task).predicted v d = d.pose.footprint (v.image Example.src) := by
  change d.pose.footprint (carry 1 (v.image Example.src)) = _
  simp [carry]

def xSide : Detector := ⟨Side.lateral ⟨1,0,by norm_num⟩, 1, one_pos⟩
def ySide : Detector := ⟨Side.lateral ⟨0,1,by norm_num⟩, 1, one_pos⟩

theorem right_angles :
    obliqueToFront (localPose (ideal Trial.M) xSide) ∧
    obliqueToFront (localPose (ideal Trial.M) ySide) ∧
    transverse (localPose (ideal Trial.M) xSide) (localPose (ideal Trial.M) ySide) := by
  refine ⟨?_,?_,?_⟩
  all_goals
    intro h
    have z := congrFun h 1
    have y := congrFun h 0
    first
    | solve | norm_num [localPose,ideal,relative,Sharp.straight,shadow,sight,normal,axes,
        xSide,ySide,Side.lateral,mulVec,dotProduct,Fin.sum_univ_succ] at z
    | norm_num [localPose,ideal,relative,Sharp.straight,shadow,sight,normal,axes,
        xSide,ySide,Side.lateral,mulVec,dotProduct,Fin.sum_univ_succ] at y

theorem motion_two : basis (ideal Trial.M) pool univ 2 := by
  refine ⟨[xSide,ySide],by simp,subset_univ _,?_⟩
  rw [show menu [xSide,ySide] = {xSide,ySide} by ext d; simp [menu]]
  exact pair_covers _ (fun _ h => h.1) (support_same (ideal Trial.M) Example.forms Example.initial.symm)
    rfl rfl right_angles.1 right_angles.2.1 right_angles.2.2

theorem motion_not_one : ¬ basis (ideal Trial.M) pool univ 1 := by
  rintro ⟨ds,len,_,cv⟩
  obtain ⟨d,sub⟩ : ∃ d : Detector, menu ds ⊆ {d} := by
    cases ds with
    | nil => exact ⟨xSide,fun _ h => (List.not_mem_nil h).elim⟩
    | cons d ds =>
      have empty : ds = [] := by simpa using len
      exact ⟨d,by rw [empty]; intro e h; exact List.mem_singleton.mp h⟩
  obtain ⟨v,w,hv,hw,ne,_,eq⟩ :=
    Sharp.every_detector Example.valid Example.proportional
      (show Example.forms.C = front Example.src.S from Example.initial.symm) d
  obtain ⟨e,he,m⟩ := cv v hv w hw ne
  rw [mem_singleton_iff.mp (sub he)] at m
  apply (exact_margin _ (show (ideal Trial.M).error d = 0 from rfl)).mp m
  rw [prediction,prediction,eq]

theorem energy_one : basis (ideal (answer 4)) pool univ 1 := by
  let d := Guard.obliqueSide
  refine ⟨[d],by simp,subset_univ _,?_⟩
  intro v hv w hw ne
  refine ⟨d,List.mem_cons_self,(exact_margin _ rfl).mpr ?_⟩
  rw [prediction,prediction]
  intro e
  change plate v = plate w at e
  apply ne
  change (energy v ≤ 4) = (energy w ≤ 4)
  rw [plate_energy hv,plate_energy hw,e]

theorem energy_not_zero : ¬ basis (ideal (answer 4)) pool univ 0 := by
  rw [zero_iff]
  intro c
  exact Guard.zero_impossible (fun v hv w hw => c v hv.1 w hw.1)

theorem costs :
    (basis (ideal Trial.M) pool univ 2 ∧ ¬ basis (ideal Trial.M) pool univ 1) ∧
    (basis (ideal (answer 4)) pool univ 1 ∧ ¬ basis (ideal (answer 4)) pool univ 0) :=
  ⟨⟨motion_two,motion_not_one⟩,energy_one,energy_not_zero⟩

end Optima

end Continuum
end DARCIV
