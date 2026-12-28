import DARCIV.Policy

/-! Finite camera menu. A view is an actual orthographic detector in world
coordinates. Errors are bounds on each entry of the *recovered footprint*.
The two hypotheses are exact. There is no probability or independence model. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
namespace DARCIV


namespace Menu

def gap (A B : Cov2) :=
  max (max |A 0 0-B 0 0| |A 0 1-B 0 1|)
    (max |A 1 0-B 1 0| |A 1 1-B 1 1|)

def close (ε : ℝ) (A G : Cov2) := ∀ i j, |A i j-G i j| ≤ ε

def mid (A B : Cov2) : Cov2 := Matrix.of fun i j => (A i j+B i j)/2

theorem gap_iff {A B : Cov2} {x : ℝ} :
    gap A B ≤ x ↔ ∀ i j, |A i j-B i j| ≤ x := by
  simp only [gap,max_le_iff]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩ i j
    fin_cases i <;> fin_cases j <;> assumption
  · exact fun h => ⟨⟨h _ _,h _ _⟩,h _ _,h _ _⟩

theorem triangle {A B G : Cov2} {ε : ℝ} (a : close ε A G) (b : close ε B G) :
    gap A B ≤ 2*ε := by
  apply gap_iff.mpr
  intro i j
  obtain ⟨la,ha⟩ := abs_le.mp (a i j)
  obtain ⟨lb,hb⟩ := abs_le.mp (b i j)
  rw [abs_le]
  constructor <;> linarith

theorem shared {A B : Cov2} {ε : ℝ} (h : gap A B ≤ 2*ε) :
    close ε A (mid A B) ∧ close ε B (mid A B) := by
  constructor <;> intro i j <;>
    obtain ⟨a,b⟩ := abs_le.mp (gap_iff.mp h i j) <;>
    simp only [mid,of_apply,abs_le] <;> constructor <;> linarith

theorem zero_iff (A B : Cov2) : gap A B ≤ 0 ↔ A = B := by
  rw [gap_iff]
  constructor
  · intro h
    ext i j
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (h i j))
  · rintro rfl i j
    simp

/-- A finite nonempty menu explicitly supplies the reachable poses. Ties go
to the first maximiser. The entrywise error allowance can depend on the camera. -/
structure Choices where
  first : Detector
  others : List Detector
  noise : Detector → ℝ
  nonnegative : ∀ d, 0 ≤ noise d

def pick (score : Detector → ℝ) (d : Detector) (l : List Detector) : Detector :=
  l.foldr (fun e (next : Detector → Detector) current =>
    let best := next e
    if score best ≤ score current then current else best) id d

private theorem pick_cons (score : Detector → ℝ) (d e : Detector) (l : List Detector) :
    pick score d (e :: l) = if score (pick score e l) ≤ score d then d else pick score e l :=
  rfl

theorem pick_correct (score : Detector → ℝ) (d : Detector) (l : List Detector) :
    pick score d l ∈ d :: l ∧ ∀ e ∈ d :: l, score e ≤ score (pick score d l) := by
  induction l generalizing d with
  | nil => simp [pick]
  | cons e l ih =>
    obtain ⟨mem,hi⟩ := ih e
    by_cases h : score (pick score e l) ≤ score d
    · simp only [pick_cons,if_pos h]
      refine ⟨List.mem_cons_self,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|k
      · exact le_rfl
      · exact (hi a k).trans h
    · simp only [pick_cons,if_neg h]
      refine ⟨List.mem_cons_of_mem _ mem,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|k
      · exact (lt_of_not_ge h).le
      · exact hi _ k

structure Pair where
  src : Reference
  target : Pose
  v : Trial
  w : Trial

namespace Pair
variable (p : Pair) (m : Choices)

def world (u : Trial) := carry p.target.axes (u.image p.src)
def predicted (u : Trial) (d : Detector) := d.pose.footprint (p.world u)
def score (d : Detector) :=
  gap (p.predicted p.v d) (p.predicted p.w d) - 2*m.noise d
def best := pick (p.score m) m.first m.others
def allows (u : Trial) (obs : Detector → Cov2) :=
  ∀ d ∈ m.first :: m.others, close (m.noise d) (p.predicted u d) (obs d)

theorem selected :
    p.best m ∈ m.first :: m.others ∧
    ∀ d ∈ m.first :: m.others, p.score m d ≤ p.score m (p.best m) :=
  pick_correct _ _ _

theorem no_separation (h : p.score m (p.best m) ≤ 0) :
    ∃ obs, p.allows m p.v obs ∧ p.allows m p.w obs := by
  let obs := fun d => mid (p.predicted p.v d) (p.predicted p.w d)
  have common (d : Detector) (hd : d ∈ m.first :: m.others) :=
    shared (sub_nonpos.mp (((p.selected m).2 d hd).trans h))
  exact ⟨obs,fun d hd => (common d hd).1,fun d hd => (common d hd).2⟩

variable {α : Type}

def readOne (task : Trial → α) (X : Cov2) : Option α := by
  classical
  let d := p.best m
  exact if close (m.noise d) (p.predicted p.v d) X then some (task p.v)
    else if close (m.noise d) (p.predicted p.w d) X then some (task p.w) else none

theorem best_correct (task : Trial → α) (h : 0 < p.score m (p.best m))
    {u : Trial} (hu : u = p.v ∨ u = p.w)
    {X : Cov2} (hx : close (m.noise (p.best m)) (p.predicted u (p.best m)) X) :
    p.readOne m task X = some (task u) := by
  rcases hu with rfl|rfl
  · simp [readOne,hx]
  · have hn : ¬close (m.noise (p.best m)) (p.predicted p.v (p.best m)) X := by
      intro e
      exact not_le.mpr h (sub_nonpos.mpr (triangle e hx))
    simp [readOne,hx,hn]

/-- Exact worst-case decision criterion. Even the whole table of available
views is insufficient when the best signed margin is nonpositive.
The negative direction allows an arbitrary function of the table, including
adaptive strategies that repeatedly access the same fixed table. -/
theorem policy_iff (task : Trial → α) (hne : task p.v ≠ task p.w) :
    (∃ rule : (Detector → Cov2) → Option α,
      ∀ u, (u = p.v ∨ u = p.w) → ∀ obs, p.allows m u obs → rule obs = some (task u))
      ↔ 0 < p.score m (p.best m) := by
  constructor
  · rintro ⟨rule,ok⟩
    by_contra! h
    obtain ⟨obs,a,b⟩ := p.no_separation m h
    exact hne (Option.some.inj ((ok _ (.inl rfl) obs a).symm.trans (ok _ (.inr rfl) obs b)))
  · intro h
    exact ⟨fun obs => p.readOne m task (obs (p.best m)), fun _ hu _ hx =>
      p.best_correct m task h hu (hx _ (p.selected m).1)⟩

theorem raw_correct (task : Trial → α) (h : 0 < p.score m (p.best m))
    {u : Trial} (hu : u = p.v ∨ u = p.w) (hr : u.regular)
    {w : ℝ} (hw : 0 < w) (y : V3) :
    let cam := p.best m
    p.readOne m task (cam.read (cam.raw w (p.world u) y)) = some (task u) := by
  have pd : (p.world u).PosDef :=
    carry_pd (Trial.pd hr _) (by rw [p.target.oriented];norm_num)
  apply p.best_correct m task h hu
  rw [(p.best m).exact pd hw]
  intro i j
  simpa [predicted] using m.nonnegative (p.best m)

/-- Rig-independent link to the named fallback pose. -/
theorem normalised (u : Trial) (a : Tilt) (δ : ℝ) (hδ : 0 < δ) :
    p.predicted u ⟨oblique p.target a,δ,hδ⟩ = tilted a (u.image p.src) := by
  change (oblique p.target a).footprint (carry p.target.axes _) = _
  rw [oblique_footprint,local_world]

end Pair
end Menu
end DARCIV
