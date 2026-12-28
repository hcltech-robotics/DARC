import DARCIV.Controller
import DARCIV.Limits

/-! A single fixed initial record exhibits all three behaviours: an
edge-on reading settles the task, a strict tilt may need its fallback,
and no single additional projection uniformly recovers signed motion. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
namespace DARCIV

open DARC.Optics.Symmetry

namespace Example

def forms : Front := ⟨1,1,!![4,0;0,1],!![4,0;0,1],2⟩
def material := liftMap Blind.reference Blind.reference_valid.2.2.2

theorem fits : forms.supports left ∧ forms.supports right := by
  have e : forms.fits left.M := by
    refine ⟨?_,?_,?_⟩
    · norm_num [forms,left,Blind.along,det_fin_two]
    all_goals
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [forms,spread,left,Blind.along,mul_apply,Fin.sum_univ_two]
  have det : right.M.det = left.M.det := by
    rw [right,left,Blind.across,det_mul,Blind.spin_det,mul_one]
  have r : spread right.M 1 = spread left.M 1 := by
    rw [right,left,Blind.across,←spread_compose,Blind.spin_round]
  exact ⟨⟨regular.1,e⟩,regular.2,det.trans e.1,r.trans e.2.1,r.trans e.2.2⟩

theorem valid : forms.valid :=
  (Front.supported_iff forms PosDef.one PosDef.one).mp ⟨_,fits.1⟩

theorem proportional : ¬ forms.independent := by
  apply not_ne_iff.mpr
  apply (singular_iff valid.1 valid.2.1).mpr
  exact ⟨1,one_pos,(one_smul ℝ (1 : Cov2)).symm⟩

theorem energies :
    Front.price material left = 0 ∧ Front.price material right = 153/16 := by
  rw [Front.price,Front.price,material,mat_lift]
  exact Blind.endpoint_costs

theorem inside :
    (forms.interval material).lo < 4 ∧ 4 < (forms.interval material).hi := by
  have e := (Front.interval_exact valid material _).mp ⟨_,fits.1,energies.1⟩
  have g := (Front.interval_exact valid material _).mp ⟨_,fits.2,energies.2⟩
  exact ⟨lt_of_le_of_lt e.1 (by norm_num),lt_of_lt_of_le (by norm_num) g.2⟩

theorem requires_fallback (d : Detector) :
    ∃ k, z.continueWith d fortyFive.opposite forms.supports (Front.passes material 4) =
      .take (d.atTilt fortyFive.opposite) k := by
  rw [z.third_iff]
  refine ⟨left,right,⟨both_fit.1,fits.1⟩,⟨both_fit.2,fits.2⟩,?_⟩
  norm_num [Front.passes,energies.1,energies.2]

theorem no_strict_tilt (u : Axis) (a : Tilt) :
    ¬Oblique.solves u a src forms (Oblique.pass material 4) :=
  Oblique.interior u a material 4 valid proportional initial.symm inside.1 inside.2

theorem side_reading (w : ℝ) (hw : 0 < w) (y : V3) :
    let d := Side.request forms src material Sharp.straight
    (∀ v, forms.supports v →
      Side.membrane (Side.fromSide forms src material
        (d.read (d.raw w (v.image src) y))) = Front.price material v) ∧
    (∃ v t, forms.supports v ∧ forms.supports t ∧ v.M ≠ t.M ∧
      d.raw w (v.image src) y = d.raw w (t.image src) y) := by
  have h := Sharp.task_gap valid (show forms.C = front src.S from initial.symm)
    proportional material hw y
  exact ⟨fun v hv => (congrArg Side.membrane (h.1 v hv)).trans (Side.value_eq material v),h.2⟩

end Example
end DARCIV
