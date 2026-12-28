import DARCIII.Response

/-! Residual symmetries of complete registered observations. The task and
material reference are external. No intensity-based rule can remove a
symmetry of the whole optical response. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
namespace DARCIV

open DARC.Optics.Symmetry MulAction
namespace Intrinsic

variable {α : Type} {d : Evidence} {g : Motion}

def H (d : Evidence) (v : Validated d.i d.j d.k d.r d.t) : Subgroup Motion :=
  stabilizer Motion v.source ⊓ stabilizer Motion (Arrow.mk (tag d.i d.r))

def fixed (d : Evidence) (f : Motion → α) :=
  ∃! a, ∃ n, d.fits n ∧ f n = a

theorem orbit (h : d.fits g) (n : Motion) :
    d.fits n ↔ ∃ q ∈ H d (Evidence.validated h), g*q = n := by
  change n ∈ {u | FitsReading d.p d.q d.i d.j d.k d.x d.y d.r d.t u} ↔ _
  rw [(Evidence.validated h).optical_fibre h]
  rfl

theorem fixed_iff (h : d.fits g) (f : Motion → α) :
    fixed d f ↔ ∀ q ∈ H d (Evidence.validated h), f (g*q) = f g := by
  constructor
  · rintro ⟨a,_,unique⟩ q hq
    exact (unique _ ⟨g*q,(orbit h _).mpr ⟨q,hq,rfl⟩,rfl⟩).trans
      (unique _ ⟨g,h,rfl⟩).symm
  · intro hu
    refine ⟨f g,⟨g,h,rfl⟩,?_⟩
    rintro a ⟨n,hn,rfl⟩
    obtain ⟨q,hq,rfl⟩ := (orbit h n).mp hn
    exact hu q hq

theorem residual_change (h : d.fits g) (f : Motion → α) :
    (∃ q ∈ H d (Evidence.validated h), f (g*q) ≠ f g) ↔ ¬ fixed d f := by
  rw [fixed_iff h]
  push_neg
  rfl

/-- Even granting a decoder the full response is insufficient on this fibre.
Any camera stream or adaptive transcript which factors through that response
can be substituted as the function 'look'. -/
theorem impossible {β : Type} (h : d.fits g) (f : Motion → α)
    {q : Motion} (hq : q ∈ H d (Evidence.validated h)) (diff : f (g*q) ≠ f g)
    (look : Response → β) :
    ¬ ∃ rule : β → α, ∀ n c, d.Predicts n c → rule (look c) = f n := by
  rintro ⟨rule,ok⟩
  have hn := (orbit h (g*q)).mpr ⟨q,hq,rfl⟩
  exact diff ((ok _ _ (Evidence.predicts_readout hn)).symm.trans
    (ok _ _ (Evidence.predicts_readout h)))

/-- This is a class criterion, not a material identification procedure.
Both discriminants refer to the named membrane law and supplied reference. -/
theorem membrane_change (h : d.fits g) (A : Motion) :
    (∃ q ∈ H d (Evidence.validated h), work A (g*q) ≠ work A g) ↔
      d.b = 0 ∧ ¬d.independent ∧ (stats (d.material A)).disc ≠ 0 ∧
        (stats d.D).disc ≠ 0 := by
  have hd := d.exists_iff.mp ⟨_,h⟩
  rw [residual_change h,fixed,d.unique_cost_iff]
  simp only [hd,true_and,Evidence.exactCost,not_or,ne_eq,not_not]

theorem budget_split (hv : d.valid) (A : Motion) (τ : ℝ) :
    (∃ g n, d.fits g ∧ d.fits n ∧ work A g ≤ τ ∧ τ < work A n) ↔
      (d.bounds A).lo ≤ τ ∧ τ < (d.bounds A).hi := by
  constructor
  · rintro ⟨v,w,hv',hw,hle,hlt⟩
    exact ⟨le_trans (Evidence.contains_cost hv' A).1 hle,
      lt_of_lt_of_le hlt (Evidence.contains_cost hw A).2⟩
  · rintro ⟨hx,hy⟩
    have h := Evidence.ordered hv A
    obtain ⟨v,hv',ev⟩ := (d.raw_costs_iff A (d.bounds A).lo).mpr ⟨hv,le_rfl,h⟩
    obtain ⟨w,hw,ew⟩ := (d.raw_costs_iff A (d.bounds A).hi).mpr ⟨hv,h,le_rfl⟩
    exact ⟨v,w,hv',hw,ev.symm ▸ hx,ew.symm ▸ hy⟩

/-- At a fixed signed motion, the same observations are compatible with any
nonnegative value if the initial material map is left unspecified. -/
theorem reference_matters (h : d.fits g) {τ : ℝ} (ht : 0 ≤ τ) :
    ∃ A B : Motion, work A g ≤ τ ∧ τ < work B g := by
  obtain ⟨A,_,ea⟩ := (d.no_reference_iff g 0).mpr ⟨h,le_rfl⟩
  obtain ⟨B,_,eb⟩ := (d.no_reference_iff g (τ+1)).mpr ⟨h,by linarith⟩
  exact ⟨A,B,by rw [ea]; exact ht, by rw [eb]; linarith⟩

end Intrinsic
end DARCIV
