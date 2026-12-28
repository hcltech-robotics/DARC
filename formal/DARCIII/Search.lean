import DARCIII.Decision
import DARCIII.Path

/-!
# Backtracking with a one-sided optical certificate

The derivative and the affine relative displacements are mechanical inputs.
Only trials which pass the geometric test need a calibrated observation.
-/

noncomputable section
open Filter
namespace DARC.Optimisation.Proposal

variable {L N I P : Type} [Fintype N] [Fintype I] [Fintype L]
variable (p : Proposal L N I P)

def affine (v : P → Space3) : Prop :=
  ∀ a (t : ℝ), p.sep a (p.state t) = p.sep a p.x + t • v a

def admissible (v : P → Space3) : Prop :=
  (∀ a, Admissible (p.sep a p.x) (v a) (p.radius a)) ∧
  ∀ i, p.δ < (p.sys.patch i).quality p.x

def passes (t : ℝ) (z : L → Sample) : Prop :=
  p.certifies t z ∧ p.accepts t ∧ p.objective t < p.objective 0

variable {p} {v : P → Space3} {β κ t : ℝ} {z : L → Sample}

omit [Fintype L] in
theorem must_start (hp : p.affine v) (ht : 0 < t) (hs : p.swept t) : p.admissible v := by
  constructor
  · intro a
    apply (admissible_iff_segment _ _ _).mpr
    refine ⟨t,ht,fun s h₀ h₁ => ?_⟩
    rw [← hp a s]
    exact Set.mem_iInter.mp (hs s h₀ h₁).1 a
  · intro i
    simpa using (hs 0 le_rfl ht.le).2 i

theorem start_of_pass (hp : p.affine v) (hc : p.certifies t z) : p.admissible v :=
  must_start hp hc.1 hc.2.1

/-- A single geometric cap from Part I supplies the entire tail of
sweeps. A strictly negative slope supplies the true energy decrease. -/
theorem mechanical_tail [Finite P] (hp : p.affine v) (hd : p.admissible v)
    (hf : HasDerivAt p.objective p.g 0) (hb : 0 < β) (hb₁ : β < 1) :
    ∀ᶠ n : ℕ in atTop, p.accepts (β^n) ∧ p.objective (β^n) < p.objective 0 := by
  obtain ⟨_,ht,_,_,hs⟩ := shell_step p.sys.area p.sys.patch p.sep p.radius v p.x p.u
    p.sys.m p.sys.c p.δ p.g p.σ β hp hd.1 hd.2 hf p.negative
    p.fraction_pos p.fraction_lt hb hb₁
  filter_upwards [armijo p.objective _ _ β _ hf p.negative p.fraction_pos
    p.fraction_lt hb hb₁ ht] with n hn
  have he := hn.2.2.1
  rw [p.initial] at he
  exact ⟨⟨hn.1,he,fun a h₀ h₁ => hs a h₀ (h₁.trans hn.2.1)⟩,hn.2.2.2⟩

/-- Exact geometric obstruction to eventual certification, assuming the
width along tested trials fits strictly inside the first-order margin.
No interval is requested on a geometrically rejected trial. -/
theorem backtracking_iff [Finite P] (hp : p.affine v)
    (hf : HasDerivAt p.objective p.g 0) (hb : 0 < β) (hb₁ : β < 1)
    (hk : κ < p.σ * p.g - p.g) (Z : ℕ → L → Sample)
    (hz : ∀ᶠ n : ℕ in atTop, p.swept (β^n) →
      p.registered (β^n) (Z n) ∧
      (p.estimate (β^n) (Z n)).hi - (p.estimate (β^n) (Z n)).lo ≤ κ * β^n) :
    p.admissible v ↔ ∀ᶠ n : ℕ in atTop, p.passes (β^n) (Z n) := by
  constructor
  · intro hd
    filter_upwards [mechanical_tail hp hd hf hb hb₁, eventual_margin hf hb hb₁ hk, hz]
      with n hn he hr
    obtain ⟨hr,hw⟩ := hr hn.1.2.2
    refine ⟨⟨hn.1.1,hn.1.2.2,valid_of_registered hr,?_⟩,hn⟩
    rw [budget_eq hr]
    linarith only [he,hw,(enclosed hr).1]
  · intro h
    obtain ⟨_,hn⟩ := h.exists
    exact start_of_pass hp hn.1

/-- A lower bound on the *actual upper excess* above the threshold rules
out every sufficiently small certificate, even for a descent direction.
No conclusion at equality follows from a first derivative alone. -/
theorem eventual_refusal (hf : HasDerivAt p.objective p.g 0)
    (hb : 0 < β) (hb₁ : β < 1) (hk : p.σ * p.g - p.g < κ)
    (Z : ℕ → L → Sample)
    (hz : ∀ᶠ n : ℕ in atTop, p.swept (β^n) →
      p.registered (β^n) (Z n) ∧
      κ * β^n ≤ (p.estimate (β^n) (Z n)).hi - p.objective (β^n)) :
    ∀ᶠ n : ℕ in atTop, ¬ p.certifies (β^n) (Z n) := by
  filter_upwards [eventual_shortfall hf hb hb₁ hk,hz] with n he h
  intro hc
  obtain ⟨hr,hw⟩ := h hc.2.1
  have ha := hc.2.2.2
  rw [budget_eq hr] at ha
  linarith only [he,hw,ha]

/-- If only the cost is determined on all active patches, signed motion
need not be. In this case no small-step error estimate is needed. -/
theorem precise_backtracking [Finite P] (hp : p.affine v)
    (hf : HasDerivAt p.objective p.g 0) (hb : 0 < β) (hb₁ : β < 1)
    (Z : ℕ → L → Sample)
    (hz : ∀ᶠ n : ℕ in atTop, p.swept (β^n) →
      p.registered (β^n) (Z n) ∧ (p.batch (Z n)).precise) :
    p.admissible v ↔ ∀ᶠ n : ℕ in atTop, p.passes (β^n) (Z n) := by
  apply backtracking_iff hp hf hb hb₁ (κ := 0) _ Z
  · filter_upwards [hz] with n h
    intro hs
    obtain ⟨hr,he⟩ := h hs
    exact ⟨hr,by rw [(exact_iff hr).mpr he,sub_self,zero_mul]⟩
  · nlinarith [p.negative,p.fraction_lt]

end DARC.Optimisation.Proposal
