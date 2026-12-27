import DARC.Contact
import DARC.Bending
import DARC.Residual
import DARC.Conditioning

noncomputable section
open Matrix
namespace DARC
variable {N I L P : Type} [Fintype N]

-- Each patch has fixed material offsets and a continuous current-offset map.
structure Patch (N I : Type) [Fintype N] where
  μ : Measure N
  X : Cloud 2 N
  lin : InverseAt μ X
  quad : InverseAt μ (liftChart X)
  Y : StateVec I → Cloud 3 N
  cont : Continuous Y
  rest : V3
  k : ℝ
  γ : ℝ
  b : ℝ
  h : ℝ
  params : 0 ≤ k ∧ 0 ≤ γ ∧ 0 ≤ b ∧ 0 < h

namespace Patch
variable (p : Patch N I)
def linearFit (z : StateVec I) := fit p.μ p.X (p.Y z) p.lin.B
def jet (z : StateVec I) := fit p.μ (liftChart p.X) (p.Y z) p.quad.B
def axis (z : StateVec I) := (p.jet z).col 0 ⨯₃ (p.jet z).col 1
def jacSq (z : StateVec I) := p.axis z ⬝ᵥ p.axis z
def linearAxis (z : StateVec I) := (p.linearFit z).col 0 ⨯₃ (p.linearFit z).col 1
def quality (z : StateVec I) := min (p.jacSq z) (p.linearAxis z ⬝ᵥ p.linearAxis z)
def density (z : StateVec I) :=
  elastic p.k (fit p.μ p.X (p.Y z) p.lin.B) +
  stabilise p.μ p.X (p.Y z) p.lin.B p.γ +
  bend p.b p.h p.rest (secondForm (p.jet z))

theorem density_nonneg (z : StateVec I) : 0 ≤ p.density z := by
  obtain ⟨hk,hg,hb,hh⟩ := p.params
  exact add_nonneg (add_nonneg (elastic_nonneg _ hk _)
    (stabilise_nonneg _ _ _ _ hg)) (bend_nonneg hb hh.le _ _)

theorem jet_cont : Continuous p.jet :=
  (p.cont.matrix_mul continuous_const).matrix_mul continuous_const

theorem jet_entry (a : Fin 3) (b : Fin 5) : Continuous (fun z => p.jet z a b) :=
  (continuous_apply b).comp ((continuous_apply a).comp p.jet_cont)

theorem axis_cont : Continuous p.axis := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [axis, cross_apply] <;>
    exact ((p.jet_entry _ _).mul (p.jet_entry _ _)).sub ((p.jet_entry _ _).mul (p.jet_entry _ _))

theorem jac_cont : Continuous p.jacSq := p.axis_cont.dotProduct p.axis_cont

theorem quality_cont : Continuous p.quality := by
  have hf : Continuous p.linearFit :=
    (p.cont.matrix_mul continuous_const).matrix_mul continuous_const
  have he (a : Fin 3) (b : Fin 2) : Continuous (fun z => p.linearFit z a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp hf)
  have hl : Continuous p.linearAxis := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [linearAxis, cross_apply] <;>
      exact ((he _ _).mul (he _ _)).sub ((he _ _).mul (he _ _))
  exact p.jac_cont.min (hl.dotProduct hl)

theorem quality_tangents (z : StateVec I) (hq : 0 < p.quality z) :
    LinearIndependent ℝ ![(p.linearFit z).col 0, (p.linearFit z).col 1] ∧
    LinearIndependent ℝ ![(p.jet z).col 0, (p.jet z).col 1] := by
  obtain ⟨hqj,hql⟩ := lt_min_iff.mp hq
  constructor
  · apply crossProduct_ne_zero_iff_linearIndependent.mp
    intro hz
    change p.linearAxis z = 0 at hz
    rw [hz,zero_dotProduct] at hql
    exact lt_irrefl _ hql
  · apply crossProduct_ne_zero_iff_linearIndependent.mp
    intro hz
    change p.axis z = 0 at hz
    unfold jacSq at hqj
    rw [hz,zero_dotProduct] at hqj
    exact lt_irrefl _ hqj

theorem density_cont (S : Set (StateVec I)) (hs : ∀ z ∈ S, 0 < p.jacSq z) :
    ContinuousOn p.density S := by
  have hc : ContinuousOn (fun z => (Real.sqrt (p.jacSq z))⁻¹) S :=
    p.jac_cont.continuousOn.sqrt.inv₀ fun z hz => (Real.sqrt_pos.mpr (hs z hz)).ne'
  have hn : ContinuousOn (fun z => director ((p.jet z).col 0) ((p.jet z).col 1)) S :=
    hc.smul p.axis_cont.continuousOn
  have hsecond (j : Fin 3) : ContinuousOn (fun z => secondForm (p.jet z) j) S := by
    unfold secondForm dotProduct
    apply continuousOn_finset_sum
    intro i _
    exact (continuousOn_pi.mp hn i).mul (p.jet_entry i _).continuousOn
  have hy := p.cont
  unfold density
  apply ContinuousOn.add
  · apply Continuous.continuousOn
    unfold elastic strain stabilise residualSq fit
    fun_prop
  · unfold bend
    fun_prop
end Patch

variable [Fintype L] [Fintype I]
def stored (area : Measure L) (p : L → Patch N I) (z : StateVec I) :=
  integrate area (fun i => (p i).density z)

theorem shell_minimum (area : Measure L) (p : L → Patch N I)
    (sep : P → StateVec I → Space3) (r : P → ℝ) (hs : ∀ a, Continuous (sep a))
    (δ : ℝ) (hd : 0 < δ) (m : I → ℝ) (c m₀ : ℝ)
    (hc : 0 < c) (hm₀ : 0 < m₀) (hm : ∀ i, m₀ ≤ m i)
    (hne : (feasible sep r ∩ ⋂ i, {z | δ ≤ (p i).quality z}).Nonempty) :
    ∃ z ∈ feasible sep r ∩ ⋂ i, {z | δ ≤ (p i).quality z},
      IsMinOn (stepEnergy m c (stored area p))
        (feasible sep r ∩ ⋂ i, {z | δ ≤ (p i).quality z}) z := by
  apply step_exists m c m₀ _ hc hm₀ hm _
    ((feasible_closed sep r hs).inter
      (isClosed_iInter fun i => isClosed_le continuous_const (p i).quality_cont)) hne
  · exact fun z _ => integrate_nonneg area _ (fun i => (p i).density_nonneg z)
  · unfold stored integrate
    apply continuousOn_finset_sum
    intro i _
    exact continuousOn_const.mul ((p i).density_cont _ fun z hz =>
      hd.trans_le (le_min_iff.mp (Set.mem_iInter.mp hz.2 i)).1)
open Filter Topology
-- For strictly regular patches the area floor persists for all sufficiently small steps.
theorem shell_step [Finite P] (area : Measure L) (p : L → Patch N I)
    (sep : P → StateVec I → Space3) (r : P → ℝ) (v : P → Space3)
    (z u : StateVec I) (m : I → ℝ) (c δ g σ β : ℝ)
    (hpath : ∀ a (t : ℝ), sep a (z + t • u) = sep a z + t • v a)
    (had : ∀ a, Admissible (sep a z) (v a) (r a))
    (hq : ∀ i, δ < (p i).quality z)
    (hf : HasDerivAt (fun t : ℝ => stepEnergy m c (stored area p) (z + t • u)) g 0)
    (hg : g < 0) (hs : 0 < σ) (hs1 : σ < 1) (hb : 0 < β) (hb1 : β < 1) :
    let G := stepEnergy m c (stored area p)
    ∃ n : ℕ, 0 < β^n ∧ G (z + β^n • u) ≤ G z + β^n * (σ*g) ∧ G (z + β^n • u) < G z ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ β^n →
        z + t • u ∈ feasible sep r ∧ ∀ i, δ < (p i).quality (z + t • u) := by
  have reg : ∀ᶠ n : ℕ in atTop, ∀ i, ∀ t : ℝ, 0 ≤ t → t ≤ β^n →
      δ < (p i).quality (z + t • u) := by
    rw [eventually_all]
    intro i
    have hc : Continuous (fun t : ℝ => (p i).quality (z + t • u)) :=
      (p i).quality_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
    have he : ∀ᶠ t : ℝ in 𝓝 0, δ < (p i).quality (z + t • u) :=
      (hc.tendsto 0).eventually_const_lt (by simpa using hq i)
    obtain ⟨ε,heps,hball⟩ := Metric.mem_nhds_iff.mp he
    filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one hb.le hb1).eventually_lt_const heps]
      with n hn
    intro t ht ht'
    apply hball
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg ht] using ht'.trans_lt hn
  obtain ⟨n,⟨hp,ha,hd,hc⟩,hn⟩ := ((eventual_safe_backtracking (fun a => sep a z)
    v r had _ _ _ _ hf hg hs hs1 hb hb1).and reg).exists
  simp only [zero_smul, add_zero] at ha hd
  refine ⟨n,hp,ha,hd,fun t ht ht' => ⟨Set.mem_iInter.mpr ?_, fun i => hn i t ht ht'⟩⟩
  intro a
  change r a ≤ ‖sep a (z + t • u)‖
  rw [hpath]
  exact hc a t ht ht'

end DARC
