import DARCOptics.Bounds

/-!
# An optical certificate for DARC's line search

The mechanical remainder (inertia, residual and bending) and directional
derivative remain physical inputs. Both ends of the step are bounded.
The caller must check swept contact and patch quality independently.
-/

noncomputable section
open Matrix
namespace DARC.Optics

/-- A measured reference and current pair after removing normal variance. -/
structure Reading where
  rest : Stats
  now : Stats

def Reading.lo (r : Reading) := lower r.rest r.now
def Reading.hi (r : Reading) := upper r.rest r.now
def Reading.round (r : Reading) : Prop := r.rest.disc = 0 ∨ r.now.disc = 0

/-- The condition on a reading is geometrical. No energy estimate is assumed. -/
def Reading.matches (r : Reading) (F : ShellGradient) : Prop :=
  ∃ B : Cov2, B.PosDef ∧ r.rest = stats B ∧ r.now = stats (B * gram F)

structure Splat where
  chart : Chart
  tangent : Cov2
  normalVar : ℝ
  tangent_pd : tangent.PosDef
  normal_pos : 0 < normalVar

namespace Splat
variable (q : Splat)

def source := reference q.chart q.tangent q.normalVar
def target (F : ShellGradient) (s : ℝ) := transported q.chart q.tangent q.normalVar F s

theorem source_pd : q.source.PosDef := reference_pd q.chart q.tangent_pd q.normal_pos

theorem target_pd {F : ShellGradient} (hf : Regular F) {s : ℝ} (hs : 0 < s) :
    (q.target F s).PosDef := transported_pd q.chart q.tangent_pd q.normal_pos hf hs

def read (F : ShellGradient) (s : ℝ) : Reading :=
  ⟨readout (views q.source) q.normalVar, readout (views (q.target F s)) (q.normalVar * s^2)⟩

theorem read_matches {F : ShellGradient} (hf : Regular F) (s : ℝ) :
    (q.read F s).matches F :=
  ⟨q.tangent, q.tangent_pd, read_reference _ _ _, read_transport _ _ _ hf _⟩

end Splat

theorem Reading.encloses {r : Reading} {F : ShellGradient} (h : r.matches F) :
    r.lo ≤ elastic 1 F ∧ elastic 1 F ≤ r.hi := by
  obtain ⟨B,hb,h₀,h₁⟩ := h
  rw [Reading.lo, Reading.hi, h₀, h₁]
  exact energy_interval hb F

theorem Reading.area {r : Reading} {F : ShellGradient} (h : r.matches F) :
    areaRatioSq r.rest r.now = (Fᵀ * F).det := by
  obtain ⟨B,hb,h₀,h₁⟩ := h
  rw [h₀, h₁, ratio_exact hb, gram]

theorem Reading.exact {r : Reading} {F : ShellGradient} (h : r.matches F)
    (hr : r.round) : r.lo = r.hi := by
  obtain ⟨B,hb,h₀,h₁⟩ := h
  rw [Reading.round, h₀, h₁] at hr
  rw [Reading.lo, Reading.hi, h₀, h₁]
  obtain ⟨hl,hu⟩ := exact_of_round hb F hr
  exact hl.trans hu.symm

variable {N I L P : Type} [Fintype N] [Fintype I] [Fintype L]

/-- The original energy and its parameters, without any choice of proposal algorithm. -/
structure System (L N I : Type) [Fintype N] where
  area : Measure L
  patch : L → Patch N I
  m : I → ℝ
  c : ℝ

namespace System
variable (S : System L N I)

def energy := stepEnergy S.m S.c (stored S.area S.patch)

def consistent (z : StateVec I) (r : L → Reading) : Prop :=
  ∀ i, (r i).matches ((S.patch i).linearFit z)

def read (q : L → Splat) (s : L → ℝ) (z : StateVec I) : L → Reading :=
  fun i => (q i).read ((S.patch i).linearFit z) (s i)

omit [Fintype I] [Fintype L] in
theorem read_matches (q : L → Splat) (s : L → ℝ) (z : StateVec I)
    (hq : ∀ i, 0 < (S.patch i).quality z) :
    S.consistent z (S.read q s z) :=
  fun i => (q i).read_matches ((S.patch i).quality_tangents z (hq i)).1 _

def remainder (z : StateVec I) :=
  S.c * (∑ i, S.m i * (z i)^2) + integrate S.area fun i =>
    let p := S.patch i
    stabilise p.μ p.X (p.Y z) p.lin.B p.γ + bend p.b p.h p.rest (secondForm (p.jet z))

def total (z : StateVec I) (r : L → Reading) (f : Reading → ℝ) :=
  S.remainder z + integrate S.area (fun i => (S.patch i).k * f (r i))

theorem decompose (z : StateVec I) : S.energy z =
    S.remainder z + integrate S.area
      (fun i => (S.patch i).k * elastic 1 ((S.patch i).linearFit z)) := by
  unfold energy stepEnergy stored remainder integrate
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold Patch.density Patch.linearFit elastic
  ring

theorem enclosure {z : StateVec I} {r : L → Reading} (h : S.consistent z r) :
    S.total z r Reading.lo ≤ S.energy z ∧ S.energy z ≤ S.total z r Reading.hi := by
  rw [decompose]
  constructor
  · exact add_le_add_left (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Reading.encloses (h i)).1
        (S.patch i).params.1) (S.area.nonneg i)) _
  · exact add_le_add_left (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Reading.encloses (h i)).2
        (S.patch i).params.1) (S.area.nonneg i)) _

theorem exact_total {z : StateVec I} {r : L → Reading} (h : S.consistent z r)
    (hr : ∀ i, (r i).round) : S.total z r Reading.lo = S.energy z := by
  have he : S.total z r Reading.hi = S.total z r Reading.lo := by
    unfold total
    simp_rw [fun i => Reading.exact (h i) (hr i)]
  exact le_antisymm (S.enclosure h).1 ((S.enclosure h).2.trans_eq he)

/-- Compare both endpoints. A failed necessary inequality rules out acceptance.
The sufficient inequality certifies just the Armijo comparison. -/
theorem armijo_sandwich {x y : StateVec I} {a b : L → Reading}
    (hx : S.consistent x a) (hy : S.consistent y b) (margin : ℝ) :
    (S.total y b Reading.hi ≤ S.total x a Reading.lo + margin →
      S.energy y ≤ S.energy x + margin) ∧
    (S.energy y ≤ S.energy x + margin →
      S.total y b Reading.lo ≤ S.total x a Reading.hi + margin) := by
  obtain ⟨hx₁,hx₂⟩ := S.enclosure hx
  obtain ⟨hy₁,hy₂⟩ := S.enclosure hy
  constructor
  · intro h
    exact hy₂.trans (h.trans (add_le_add_right hx₁ _))
  · intro h
    exact hy₁.trans (h.trans (add_le_add_right hx₂ _))

theorem armijo_iff {x y : StateVec I} {a b : L → Reading}
    (hx : S.consistent x a) (hy : S.consistent y b) (ha : ∀ i, (a i).round)
    (hb : ∀ i, (b i).round) (margin : ℝ) :
    S.energy y ≤ S.energy x + margin ↔
      S.total y b Reading.lo ≤ S.total x a Reading.lo + margin := by
  rw [S.exact_total hx ha, S.exact_total hy hb]

/-- The path predicate from `shell_step`. Endpoint evidence alone cannot establish it. -/
def swept (sep : P → StateVec I → Space3) (r : P → ℝ)
    (x u : StateVec I) (δ t : ℝ) : Prop :=
  ∀ a : ℝ, 0 ≤ a → a ≤ t →
    x + a • u ∈ feasible sep r ∧ ∀ i, δ < (S.patch i).quality (x + a • u)

def accepts (sep : P → StateVec I → Space3) (r : P → ℝ)
    (x u : StateVec I) (δ t σ g : ℝ) : Prop :=
  0 < t ∧ S.energy (x + t • u) ≤ S.energy x + t * (σ * g) ∧
    S.swept sep r x u δ t

/-- Every passing step has the necessary optical certificate, regardless of proposal source. -/
theorem accepted_bounds {sep : P → StateVec I → Space3} {r : P → ℝ}
    {x u : StateVec I} {δ t σ g : ℝ} (hd : 0 < δ)
    (ha : S.accepts sep r x u δ t σ g) (q : L → Splat) (s₀ s₁ : L → ℝ) :
    S.total (x + t • u) (S.read q s₁ (x + t • u)) Reading.lo ≤
      S.total x (S.read q s₀ x) Reading.hi + t * (σ * g) := by
  have hx : ∀ i, 0 < (S.patch i).quality x := by
    intro i
    simpa using hd.trans ((ha.2.2 0 le_rfl ha.1.le).2 i)
  have hy := fun i => hd.trans ((ha.2.2 t ha.1.le le_rfl).2 i)
  exact (S.armijo_sandwich (S.read_matches q s₀ x hx) (S.read_matches q s₁ _ hy) _).2 ha.2.1

/-- Non-vacuity for admissible proposals. The original `shell_step` supplies
a feasible, strictly decreasing power of β, and the optical inequality holds
for every calibrated splat family at that step. -/
theorem exists_certified_step [Finite P] (sep : P → StateVec I → Space3)
    (r : P → ℝ) (v : P → Space3) (x u : StateVec I) (δ g σ β : ℝ)
    (hd : 0 < δ)
    (hpath : ∀ a (t : ℝ), sep a (x + t • u) = sep a x + t • v a)
    (had : ∀ a, Admissible (sep a x) (v a) (r a))
    (hq : ∀ i, δ < (S.patch i).quality x)
    (hf : HasDerivAt (fun t : ℝ => S.energy (x + t • u)) g 0)
    (hg : g < 0) (hs : 0 < σ) (hs1 : σ < 1) (hb : 0 < β) (hb1 : β < 1) :
    ∃ n : ℕ, S.accepts sep r x u δ (β^n) σ g ∧ S.energy (x + β^n • u) < S.energy x ∧
      ∀ (q : L → Splat) (s₀ s₁ : L → ℝ),
        S.total (x + β^n • u) (S.read q s₁ (x + β^n • u)) Reading.lo ≤
          S.total x (S.read q s₀ x) Reading.hi + β^n * (σ * g) := by
  obtain ⟨n,ht,ha,hdec,hgeo⟩ := shell_step S.area S.patch sep r v x u S.m S.c δ g σ β
    hpath had hq hf hg hs hs1 hb hb1
  have h : S.accepts sep r x u δ (β^n) σ g := ⟨ht,ha,hgeo⟩
  exact ⟨n, h, hdec, S.accepted_bounds hd h⟩

end System
end DARC.Optics
