import DARCIV.Oblique
import DARCIV.Initial

/-! Exact view requirements for a membrane threshold. Distinguish a
strict oblique detector from the edge-on detector in Side. The lower
bound is uniform before the new reading, not a claim about every run. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
namespace DARCIV

open DARC.Optics.Symmetry

namespace Oblique
variable {f : Front} {p : Reference} (u : Axis) (a : Tilt) (A : Motion) (τ : ℝ)
def pass (A : Motion) (τ : ℝ) (M : Cov2) := cost (M * mat A) ≤ τ

theorem even_cost (M : Cov2) : cost (-M * mat A) = cost (M * mat A) := by
  simp [cost]

theorem even_pass (M : Cov2) : pass A τ (-M) = pass A τ M := by
  simp only [pass,even_cost]

/-- Two different attainable energy values cannot both occur solely
on the exceptional line. -/
theorem off_axis (p : Reference) (hf : f.valid) {l h : ℝ}
    (lo : (f.interval A).lo ≤ l) (sep : l < h) (hi : h ≤ (f.interval A).hi) :
    ∃ v, f.supports v ∧ Y u p v.M ≠ 0 ∧ l ≤ Front.price A v ∧ Front.price A v ≤ h := by
  obtain ⟨v,hv,ev⟩ := (Front.interval_exact hf A l).mpr ⟨lo,sep.le.trans hi⟩
  obtain ⟨w,hw,ew⟩ := (Front.interval_exact hf A h).mpr ⟨lo.trans sep.le,hi⟩
  by_cases z : Y u p v.M = 0
  · refine ⟨w,hw,?_,by rw [ew];exact sep.le,ew.le⟩
    intro zn
    have eq : Front.price A v = Front.price A w := by
      unfold Front.price
      rcases axis_line u p hf hv.2 hw.2 z zn with e|e
      · rw [e]
      · rw [e,even_cost]
    exact sep.ne (ev.symm.trans (eq.trans ew))
  · exact ⟨v,hv,z,ev.ge,by rw [ev];exact sep.le⟩

/-- For a nontrivial split, only an exact minimum-level test can be
uniformly correct with a single strict tilt. All minimisers must lie
on the detector's exceptional line. -/
theorem threshold_exact (hf : f.valid) (hi : ¬f.independent) (hc : f.C = front p.S)
    (lo : (f.interval A).lo ≤ τ) (up : τ < (f.interval A).hi) :
    solves u a p f (pass A τ) ↔
      τ = (f.interval A).lo ∧
      ∀ v, f.supports v → Front.price A v = (f.interval A).lo → Y u p v.M = 0 := by
  rw [iff_flat u a _ hf hi hc (even_pass A τ)]
  constructor
  · intro ok
    let m := (τ+(f.interval A).hi)/2
    have hm : τ < m := by unfold m;linarith
    have hhi : m < (f.interval A).hi := by unfold m;linarith
    obtain ⟨w,hw,nw,low,_⟩ := off_axis u A p hf (lo.trans hm.le) hhi le_rfl
    have bound (v : Trial) (hv : f.supports v) (nv : Y u p v.M ≠ 0) : τ < Front.price A v := by
      by_contra! le
      have yes : pass A τ v.M := le
      have same := ok _ _ hv.2 hw.2 nv nw
      have fail : ¬pass A τ w.M := not_le.mpr (lt_of_lt_of_le hm low)
      exact fail (same ▸ yes)
    constructor
    · apply le_antisymm _ lo
      by_contra! lt
      obtain ⟨v,hv,nv,_,b⟩ := off_axis u A p hf le_rfl lt up.le
      exact (bound v hv nv).not_ge b
    · intro v hv e
      by_contra ne
      exact (bound v hv ne).not_ge (e.le.trans lo)
  · rintro ⟨eq,all⟩
    have fail (M : Cov2) (h : f.fits M) (n : Y u p M ≠ 0) : ¬pass A τ M := by
      intro yes
      let v : Trial := ⟨M,1⟩
      have hv : f.supports v := ⟨⟨det_pos h hf,one_pos⟩,h⟩
      have b := (Front.interval_exact hf A _).mp ⟨v,hv,rfl⟩
      have le : Front.price A v ≤ τ := yes
      exact n (all v hv (le_antisymm (le.trans eq.le) b.1))
    exact fun M N h g m n => propext (iff_of_false (fail M h m) (fail N g n))

theorem interior (hf : f.valid) (hi : ¬f.independent) (hc : f.C = front p.S)
    (lo : (f.interval A).lo < τ) (up : τ < (f.interval A).hi) :
    ¬solves u a p f (pass A τ) :=
  fun ok => lo.ne ((threshold_exact u a A τ hf hi hc lo.le up).mp ok).1.symm

/-- Even all four absolute opacity samples at that pose cannot do better.
Conversely the fitted footprint can always be read on generated data. -/
theorem samples_iff {α : Type} (p : Reference) (f : Front) (E : Cov2 → α)
    {δ w : ℝ} (hd : 0 < δ) (hw : 0 < w) (y : V3) :
    (∃ rule : Samples → α, ∀ v, f.supports v →
      rule (sample (oblique u.pose a) δ w (v.image p) y) = E v.M) ↔ solves u a p f E := by
  constructor
  · rintro ⟨rule,ok⟩
    refine ⟨fun F => rule (ideal δ w F),fun v hv => ?_⟩
    have e := ok _ hv
    rw [sample_ideal _ _ _ (Trial.pd hv.1 p),oblique_footprint] at e
    exact e
  · rintro ⟨rule,ok⟩
    refine ⟨fun r => rule (readFootprint δ r),fun v hv => ?_⟩
    dsimp only
    rw [sample_decode _ hd hw (Trial.pd hv.1 p),oblique_footprint]
    exact ok v hv

/-- For an interior threshold, the two-round upper bound is sharp in
the calibrated strictly oblique family (arbitrary azimuth and pitch). -/
theorem strict_tilts (hf : f.valid) (hi : ¬f.independent) (hc : f.C = front p.S)
    (lo : (f.interval A).lo < τ) (up : τ < (f.interval A).hi)
    {w : ℝ} (hw : 0 < w) (y : V3) :
    (∀ v, f.supports v → (f.budgetPlan p Sharp.straight fortyFive A τ).run
      (fun d => d.raw w (v.image p) y) = some (Front.passes A τ v)) ∧
    (∀ (b : Axis) (t : Tilt) (δ : ℝ), 0 < δ → ¬ ∃ rule : Samples → Prop,
       ∀ v, f.supports v → rule (sample (oblique b.pose t) δ w (v.image p) y) =
         pass A τ v.M) := by
  constructor
  · intro v hv
    rw [← Sharp.local_scene]
    exact Front.budget_correct _ _ _ _ hf hc hv hw _
  · intro b t δ hd
    rw [samples_iff b t p f _ hd hw]
    exact interior b t A τ hf hi hc lo up

end Oblique
end DARCIV
