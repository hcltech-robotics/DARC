import DARCIVContinuum.Protocol

/-! Pointwise finite stopping on an enumerable menu. The length and
membership of a sufficient transcript may depend on the observed errors. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
open scoped Classical
namespace DARCIV
namespace Continuum

open Set
namespace Protocol
variable {α : Type} (r : Menu.Rig α)

def certificates (X : Set Trial) (V : Set Detector) :=
  ∀ v ∈ X, ∀ g, fits r V v g → ∃ ds : List Detector, menu ds ⊆ V ∧
    ∀ w ∈ X, fits r (menu ds) w g → r.task v = r.task w

theorem certifies {X : Set Trial} {V : Set Detector} (ok : attainable r X V) :
    certificates r X V := by
  obtain ⟨σ,s,next,run⟩ := ok
  intro v hv g hg
  obtain ⟨ds,sub,cert⟩ := transcript (run v hv g hg)
  refine ⟨ds,sub,fun w hw fit => ?_⟩
  let h : Table := fun d => if d ∈ ds then g d else r.predicted w d
  apply unique (cert h (by intro d hd; simp [h,hd]))
  apply run w hw
  intro d hd
  by_cases m : d ∈ ds
  · simpa only [h,if_pos m] using fit d m
  · simpa only [h,if_neg m] using centre_fits r w V d hd

def seen (q : ℕ → Detector) (n : ℕ) : Set Detector :=
  {d | ∃ k < n, q k = d}

theorem includes {q : ℕ → Detector} {ds : List Detector} (sub : menu ds ⊆ range q) :
    ∃ n, menu ds ⊆ seen q n := by
  induction ds with
  | nil => exact ⟨0,fun d hd => (List.not_mem_nil hd).elim⟩
  | cons d ds ih =>
    obtain ⟨k,hk⟩ := sub (show d ∈ menu (d::ds) from List.mem_cons_self)
    obtain ⟨n,hn⟩ := ih (fun _ h => sub (List.mem_cons_of_mem d h))
    refine ⟨n+k+1,?_⟩
    intro e he
    rcases List.mem_cons.mp he with eq|mem
    · exact ⟨k,by omega,hk.trans eq.symm⟩
    · obtain ⟨i,hi,rfl⟩ := hn mem
      exact ⟨i,by omega,rfl⟩

def advance (X : Set Trial) (q : ℕ → Detector) : Step (ℕ × Table) α :=
  fun s =>
    let Y := posterior r X (seen q s.1) s.2
    if consensus r Y then .inl (report r Y)
    else .inr (q s.1,fun y => (s.1+1,Function.update s.2 (q s.1) y))

theorem run_prefix {v : Trial} {X : Set Trial} {g : Table} {q : ℕ → Detector}
    (hv : v ∈ X) (hg : fits r (range q) v g)
    (m n : ℕ) (acc : Table) (agree : ∀ d ∈ seen q n, acc d = g d)
    (enough : ∀ w ∈ X, fits r (seen q (n+m)) w g → r.task v = r.task w) :
    Finishes (advance r X q) (range q) g (n,acc) (r.task v) := by
  induction m generalizing n acc with
  | zero =>
    have ct : ∀ w ∈ posterior r X (seen q n) acc, r.task v = r.task w := by
      intro w hw
      apply enough w hw.1
      intro d hd
      rw [← agree d hd]
      exact hw.2 d hd
    have c : consensus r (posterior r X (seen q n) acc) :=
      fun w hw u hu => (ct w hw).symm.trans (ct u hu)
    have mem : v ∈ posterior r X (seen q n) acc := by
      refine ⟨hv,?_⟩
      rintro d ⟨i,hi,rfl⟩
      rw [agree (q i) ⟨i,hi,rfl⟩]
      exact hg _ (mem_range_self i)
    apply Finishes.done
    simp only [advance, if_pos c, report_of_consensus r mem c]
  | succ m ih =>
    by_cases c : consensus r (posterior r X (seen q n) acc)
    · have mem : v ∈ posterior r X (seen q n) acc := by
        refine ⟨hv,?_⟩
        rintro d ⟨i,hi,rfl⟩
        rw [agree (q i) ⟨i,hi,rfl⟩]
        exact hg _ (mem_range_self i)
      apply Finishes.done
      simp only [advance, if_pos c, report_of_consensus r mem c]
    · apply Finishes.ask (d := q n)
        (next := fun y => (n+1,Function.update acc (q n) y))
        (by simp only [advance, if_neg c]) (mem_range_self n)
      apply ih
      · intro d hd
        by_cases e : d = q n
        · rw [e, Function.update_self]
        rw [Function.update_of_ne e]
        obtain ⟨i,hi,h⟩ := hd
        have ne : i ≠ n := fun eq => e (h.symm.trans (congrArg q eq))
        exact agree _ ⟨i,by omega,h⟩
      · rw [show n+1+m = n+m.succ by omega]
        exact enough

theorem enumerate_iff (X : Set Trial) (q : ℕ → Detector) :
    attainable r X (range q) ↔ certificates r X (range q) := by
  refine ⟨certifies r, fun ok => ⟨ℕ × Table,(0,0),advance r X q,?_⟩⟩
  intro v hv g hg
  obtain ⟨ds,sub,enough⟩ := ok v hv g hg
  obtain ⟨n,hn⟩ := includes sub
  apply run_prefix r hv hg n
  · rintro d ⟨i,hi,_⟩
    omega
  · rw [zero_add]
    exact fun w hw fit => enough w hw (fun d hd => fit d (hn hd))

end Protocol

end Continuum
end DARCIV
