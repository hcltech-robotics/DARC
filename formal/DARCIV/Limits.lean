import DARCIV.Unknown

/-! Three different obstacles. A front history may hide the coupling.
When both references are possible a repeated view cannot uniformly recover
the sign. A later state need not tell us which earlier state was present. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
namespace DARCIV

namespace Blind

theorem initial_cost : cost (along 0 * reference) = 9/16 := by
  rw [common_start.1,one_mul]
  norm_num [cost,density,reference,trace_fin_two,det_fin_two,mul_apply,Fin.sum_univ_two]

theorem changes :
    cost (along 1 * reference) - cost (along 0 * reference) = -9/16 ∧
    cost (across 1 * reference) - cost (across 0 * reference) = 9 := by
  rw [endpoint_costs.1,endpoint_costs.2,← common_start.1.trans common_start.2.symm,
    initial_cost]
  norm_num

end Blind

namespace Unknown

/-- The same kinematic movie may run on either hidden reference. The
angular measurement is independent of the mixed column. -/
def history (M : ℝ → Cov2) (s h : ℝ → ℝ) (P : Cov2) (S : Cov3) (t : ℝ) :=
  (front (advanceCov (M t) (s t) S),roughness (M t) (h t) P)

theorem front_history_blind (M : ℝ → Cov2) (s h : ℝ → ℝ) (P : Cov2) :
    ¬ ∃ classify : (ℝ → Cov2 × Cov2) → Prop, ∀ S : Cov3, S.PosDef →
      (classify (history M s h P S) ↔ mixedColumn S ≠ 0) := by
  rintro ⟨rule,ok⟩
  have e : history M s h P (slab (1/2) 0 1) = history M s h P (slab 0 0 1) := by
    funext t
    simp only [history,front_advance,slab_front]
  have good := (ok _ (slab_pd (by norm_num : (1/2 : ℝ)^2 + 0^2 < 1))).mpr
    (slab_live (by norm_num) _ _)
  rw [e] at good
  have empty : mixedColumn (slab 0 0 1) = 0 := by
    ext i; fin_cases i <;> rfl
  exact (ok _ (slab_pd (by norm_num : (0 : ℝ)^2 + 0^2 < 1))).mp good empty

def extra (choice : Axis × Tilt) (d w : ℝ) (x y : V3) (S : Cov3) (M : Cov2) :=
  let c := oblique choice.1.pose choice.2
  (sample c d w S x, sample c d w (advanceCov M 1 S) y)

private theorem raw_side (choice : Axis × Tilt) (d w : ℝ) (x y : V3)
    {S : Cov3} (hS : S.PosDef) {M : Cov2} (hm : 0 < M.det) :
    extra choice d w x y S M =
    (ideal d w (side choice S M).1,ideal d w (side choice S M).2) := by
  simp only [extra,side,sample_ideal _ _ _ hS,sample_ideal _ _ _ (advance_pd hm one_pos hS),
    oblique_footprint]

/-- The algorithm may use the entire calibrated start record to pick a roll,
tilt and detector pitch. Even access to all four absolute rays at both
states does not give a uniform sign decoder in this protocol. -/
theorem no_picker (choose : Start → Axis × Tilt) (pitch : Start → ℝ)
    (w : ℝ) (x y : V3) :
    ¬ ∃ rule : Start → Samples × Samples → Cov2,
      ∀ (S : Cov3) (M : Cov2), S.PosDef → mixedColumn S ≠ 0 → 0 < M.det →
        let f := frontData S M
        rule f (extra (choose f) (pitch f) w x y S M) = M := by
  rintro ⟨rule,ok⟩
  obtain ⟨S,T,hs,ht,bs,bt,_,fs,ft,side_eq,ne⟩ := repeated_pose_lower_bound choose
  have hp : 0 < (zoom 2).det := by rw [zoom_det];norm_num
  have hn : 0 < (zoom (-2)).det := by rw [zoom_det];norm_num
  have ep := ok _ _ hs bs hp
  have en := ok _ _ ht bt hn
  dsimp only at ep en
  rw [fs,raw_side _ _ _ _ _ hs hp,side_eq] at ep
  rw [ft,raw_side _ _ _ _ _ ht hn] at en
  exact ne (ep.symm.trans en)

end Unknown

namespace Example

def prefixReading (v : Trial) :=
  (front (v.image src),tilted fortyFive (v.image src),roughness v.M 1 1,v.M.det)

theorem same_prefix : prefixReading left = prefixReading right := by
  have hd : left.M.det = right.M.det := by
    change (Blind.along 1).det = (Blind.along 1 * Blind.spin _).det
    rw [det_mul,Blind.spin_det,mul_one]
  have e : front (left.image src) = front (right.image src) :=
    both_fit.1.2.1.trans both_fit.2.2.1.symm
  have f : tilted fortyFive (left.image src) = tilted fortyFive (right.image src) :=
    both_fit.1.2.2.trans both_fit.2.2.2.symm
  rw [prefixReading,prefixReading,e,f,joint_angle,hd]

/-- No transition constraint is imposed here. Both earlier alternatives
can be followed by the same full future state, even if the future is
revealed to the algorithm without any measurement error. -/
theorem unlinked_future {τ : ℝ} (lo : 0 ≤ τ) (hi : τ < 153/16)
    (later : ℕ → Trial) :
    ¬ ∃ rule : (Cov2 × Cov2 × Cov2 × ℝ) → (ℕ → Trial) → Prop,
      ∀ v, z.fits v → (rule (prefixReading v) later ↔ budget τ v) := by
  rintro ⟨rule,ok⟩
  have a := ok _ both_fit.1
  rw [same_prefix] at a
  exact (budget_diff τ).mpr ⟨lo,hi⟩ (propext (a.symm.trans (ok _ both_fit.2)))

end Example
end DARCIV
