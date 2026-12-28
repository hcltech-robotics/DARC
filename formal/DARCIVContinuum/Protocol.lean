import DARCIVContinuum.Compact

/-! General deterministic active sensing. A strategy may have arbitrary state.
A successful run has finitely many queries, with no a priori common bound.
Only feasible tables have to terminate. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
open scoped Classical
namespace DARCIV
namespace Continuum

open Set
namespace Protocol

abbrev Table := Detector → Cov2
abbrev Step (σ α : Type) := σ → Option α ⊕ (Detector × (Cov2 → σ))

inductive Finishes {σ α : Type} (step : Step σ α) (V : Set Detector) (g : Table) :
    σ → α → Prop where
  | done {s a} (eq : step s = Sum.inl (some a)) : Finishes step V g s a
  | ask {s a d next} (eq : step s = Sum.inr (d,next)) (hd : d ∈ V)
      (tail : Finishes step V g (next (g d)) a) : Finishes step V g s a

variable {α σ : Type} {step : Step σ α} {V : Set Detector} {g : Table} {s : σ} {a : α}

theorem unique (ok : Finishes step V g s a) {b : α}
    (other : Finishes step V g s b) : a = b := by
  induction ok generalizing b with
  | done eq =>
    cases other with
    | done eq' => exact Option.some.inj (Sum.inl.inj (eq.symm.trans eq'))
    | ask eq' _ _ => rw [eq] at eq'; contradiction
  | ask eq _ _ ih =>
    cases other with
    | done eq' => rw [eq] at eq'; contradiction
    | ask eq' _ tail =>
      have h := Sum.inr.inj (eq.symm.trans eq')
      cases h
      exact ih tail

theorem transcript (ok : Finishes step V g s a) :
    ∃ ds : List Detector, menu ds ⊆ V ∧ ∀ h : Table, (∀ d ∈ ds, h d = g d) →
      Finishes step V h s a := by
  induction ok with
  | done eq => exact ⟨[],fun _ h => (List.not_mem_nil h).elim,fun _ _ => .done eq⟩
  | @ask s a d next eq hd _ ih =>
    obtain ⟨ds,sub,rep⟩ := ih
    refine ⟨d :: ds,?_,?_⟩
    · intro e he
      rcases List.mem_cons.mp he with e|e
      · exact e.symm ▸ hd
      · exact sub e
    · intro h same
      apply Finishes.ask eq hd
      rw [same d List.mem_cons_self]
      exact rep h (fun e he => same e (List.mem_cons_of_mem d he))

variable (r : Menu.Rig α)

def attainable (X : Set Trial) (W : Set Detector) : Prop :=
  ∃ (σ : Type) (start : σ) (next : Step σ α),
    ∀ v ∈ X, ∀ g, fits r W v g → Finishes next W g start (r.task v)

theorem centre_fits (v : Trial) (W : Set Detector) : fits r W v (r.predicted v) := by
  intro d _ i j
  simp only [sub_self,abs_zero]
  exact r.nonneg d

/-- A successful strategy supplies a finite, possibly state-specific
certificate even for the error-free reading of each true trial. -/
theorem finite_witness {X : Set Trial} {W : Set Detector} (h : attainable r X W)
    {v : Trial} (hv : v ∈ X) :
    ∃ ds, menu ds ⊆ W ∧ ∀ w ∈ X, fits r (menu ds) w (r.predicted v) →
      r.task v = r.task w := by
  obtain ⟨σ,s,next,ok⟩ := h
  obtain ⟨ds,sub,cert⟩ := transcript (ok v hv _ (centre_fits r v W))
  refine ⟨ds,sub,fun w hw fit => ?_⟩
  let h : Table := fun d => if d ∈ ds then r.predicted v d else r.predicted w d
  have tr := cert h (by intro d hd; simp [h,hd])
  apply unique tr
  apply ok w hw
  intro d hd
  by_cases m : d ∈ ds
  · simpa only [h,if_pos m] using fit d m
  · simpa only [h,if_neg m] using centre_fits r w W d hd

theorem separates {X : Set Trial} {W : Set Detector} (h : attainable r X W) :
    covers r X W := by
  obtain ⟨σ,s,next,ok⟩ := h
  intro v hv w hw ne
  by_contra no
  let y := fun d => Menu.mid (r.predicted v d) (r.predicted w d)
  have common (d) (hd : d ∈ W) :
      Menu.close (r.error d) (r.predicted v d) (y d) ∧
      Menu.close (r.error d) (r.predicted w d) (y d) :=
    Menu.shared (sub_nonpos.mp (le_of_not_gt fun pos => no ⟨d,hd,pos⟩))
  exact ne (unique (ok v hv y fun d hd => (common d hd).1)
    (ok w hw y fun d hd => (common d hd).2))

def sweep (finish : Table → Option α) : Step (List Detector × Table) α :=
  fun state => match state.1 with
    | [] => Sum.inl (finish state.2)
    | d :: ds => Sum.inr (d,fun y => (ds,Function.update state.2 d y))

theorem sweep_result {finish : Table → Option α} (ds : List Detector) (acc : Table)
    (sub : menu ds ⊆ V) (last : ∀ h : Table, (∀ d ∈ ds, h d = g d) →
        (∀ d ∉ ds, h d = acc d) → finish h = some a) :
    Finishes (sweep finish) V g (ds,acc) a := by
  induction ds generalizing acc with
  | nil =>
    apply Finishes.done
    exact congrArg Sum.inl (last acc (fun _ h => (List.not_mem_nil h).elim) (fun _ _ => rfl))
  | cons d ds ih =>
    apply Finishes.ask (next := fun y => (ds,Function.update acc d y))
      (d := d) rfl (sub List.mem_cons_self)
    refine ih _ (fun _ h => sub (List.mem_cons_of_mem d h)) ?_
    intro h mem outside
    apply last h
    · intro e he
      rcases List.mem_cons.mp he with rfl|hin
      · by_cases h' : e ∈ ds
        · exact mem e h'
        · rw [outside e h',Function.update_self]
      · exact mem _ hin
    · intro e he
      have h' : e ∉ ds := fun k => he (List.mem_cons_of_mem d k)
      have diff : e ≠ d := fun eq => he (List.mem_cons.mpr (.inl eq))
      rw [outside e h',Function.update_of_ne diff]

theorem from_basis {X : Set Trial} {W : Set Detector} {n : ℕ}
    (h : basis r X W n) : attainable r X W := by
  obtain ⟨ds,_,sub,cv⟩ := h
  refine ⟨List Detector × Table,(ds,0),
    sweep (fun g => report r (posterior r X (menu ds) g)),?_⟩
  intro v hv y hy
  apply sweep_result ds 0 sub
  intro g eq _
  refine table_correct r cv v hv g ?_
  intro d hd
  rw [eq d hd]
  exact hy d (sub hd)

theorem exact_strategy_iff {X : Set Trial} {W : Set Detector}
    (reg : regular X) (fr : sameFront r X) (z : exactOn r W) :
    attainable r X W ↔ basis r X W 2 :=
  ⟨fun h => (two_iff r reg fr z).mp ((policy_iff r X W).mpr (separates r h)),
    fun h => from_basis r h⟩

theorem finite_strategy_iff (X : Set Trial) (ds : List Detector) :
    attainable r X (menu ds) ↔ covers r X (menu ds) :=
  ⟨separates r,fun h => from_basis r (n := ds.length) ⟨ds,le_rfl,Subset.rfl,h⟩⟩

end Protocol

end Continuum
end DARCIV
