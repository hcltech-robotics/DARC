import DARCIV.Policy
import DARCIV.Blind

/-! A known positive reference for which the extra measurement is genuinely
necessary for some decisions and redundant for others. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
namespace DARCIV


def slab (x y v : ℝ) : Cov3 := !![1,0,x;0,1,y;x,y,v]

theorem slab_pd {x y v : ℝ} (h : x^2+y^2 < v) : (slab x y v).PosDef := by
  let A : Cov3 := !![1,0,0;0,1,0;x,y,1]
  have ha : 0 < A.det := by
    have hh : A.det = 1 := by simp [A,det_fin_three]
    rw [hh]; norm_num
  have e : carry A (block 1 (v-(x^2+y^2))) = slab x y v := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [carry, A, block, slab, mul_apply, Fin.sum_univ_succ]
    ring
  rw [← e]
  exact carry_pd (block_pd PosDef.one (sub_pos.mpr h)) ha

theorem slab_front (x y v : ℝ) : front (slab x y v) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem slab_live {x : ℝ} (hx : x ≠ 0) (y v : ℝ) :
    mixedColumn (slab x y v) ≠ 0 :=
  fun e => hx (congrFun e 0)

namespace Example

def src : Reference := ⟨slab (3/20) (3/10) 1, slab_pd (by norm_num),
  slab_live (by norm_num) _ _⟩

def left : Trial := ⟨Blind.along 1,1⟩
def right : Trial := ⟨Blind.across 1,2⟩
def z : Record := ⟨src,fortyFive,front (left.image src),tilted fortyFive (left.image src)⟩

theorem initial : front src.S = 1 := slab_front _ _ _

theorem images :
    left.image src = !![4,0,3/10;0,1,3/10;3/10,3/10,1] ∧
    right.image src = !![4,0,-6/5;0,1,3/10;-6/5,3/10,4] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [left,right,Trial.image,src,Blind.along,Blind.across,Blind.spin,advanceCov,
      block,slab,carry,mul_apply,Fin.sum_univ_succ]

theorem joint_angle : roughness left.M 1 1 = roughness right.M 1 1 :=
  congrArg Prod.snd (congrFun Blind.histories_equal 1)

theorem regular : left.regular ∧ right.regular :=
  ⟨⟨(Blind.paths_regular _).1,one_pos⟩,⟨(Blind.paths_regular _).2,by change (0:ℝ) < 2; norm_num⟩⟩

private theorem tilt_alias (a : Tilt) (hc : a.c = a.t) :
    tilted a !![4,0,-6/5;0,1,3/10;-6/5,3/10,4] =
    tilted a !![4,0,3/10;0,1,3/10;3/10,3/10,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [tilted,front,views,axes,Tilt.axes,mul_apply,Fin.sum_univ_succ,hc]
  ring

private theorem observations (p : Reference) (a : Tilt) (v w : Trial)
    (hv : v.regular) (hw : w.regular) (S T : Cov3)
    (e : v.image p = S) (f : w.image p = T)
    (h : front T = front S) (k : tilted a T = tilted a S) :
    let obs : Record := ⟨p,a,front (v.image p),tilted a (v.image p)⟩
    obs.fits v ∧ obs.fits w := by
  dsimp only [Record.fits]
  exact ⟨⟨hv,rfl,rfl⟩,hw,by rw [e,f,h],by rw [e,f,k]⟩

private theorem same_front (x y d v w : ℝ) :
    front !![4,0,x;0,1,d;x,d,v] =
    front !![4,0,y;0,1,d;y,d,w] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [front,views,axes]

theorem both_fit : z.fits left ∧ z.fits right :=
  observations src fortyFive left right regular.1 regular.2 _ _ images.1 images.2
    (same_front _ _ _ _ _) (tilt_alias fortyFive rfl)

theorem distinct : left ≠ right := by
  intro e
  have h := congrArg Trial.s e
  norm_num [left,right] at h

theorem from_two {α : Type} {v a b l r : α} (h : l ≠ r) (x : l = a ∨ l = b)
    (y : r = a ∨ r = b) (z : v = a ∨ v = b) : v = l ∨ v = r := by
  grind

theorem possibilities (v : Trial) : z.fits v ↔ v = left ∨ v = right := by
  constructor
  · intro hv
    exact from_two distinct (Record.two_lifts both_fit.1)
      (Record.two_lifts both_fit.2) (Record.two_lifts hv)
  · rintro (rfl|rfl)
    · exact both_fit.1
    · exact both_fit.2

def budget (τ : ℝ) (v : Trial) : Prop := cost (v.M * Blind.reference) ≤ τ

theorem budget_diff (τ : ℝ) : budget τ left ≠ budget τ right ↔ 0 ≤ τ ∧ τ < 153/16 := by
  have e : budget τ left = (0 ≤ τ) := by unfold budget left; rw [Blind.endpoint_costs.1]
  have f : budget τ right = (153/16 ≤ τ) := by unfold budget right; rw [Blind.endpoint_costs.2]
  rw [e,f,ne_eq,eq_iff_iff]
  constructor
  · intro h
    constructor
    · by_contra! k
      exact h (iff_of_false (not_le.mpr k) (by linarith))
    · by_contra! k
      exact h (iff_of_true (by linarith) k)
  · exact fun ⟨a,b⟩ c => (not_le.mpr b) (c.mp a)

private theorem disagreement {A B : Type} (P : A → Prop) (g : A → B) (x y : A)
    (e : ∀ v, P v ↔ v = x ∨ v = y) :
    (∃ v w, (P v ∧ True) ∧ (P w ∧ True) ∧ g v ≠ g w) ↔ g x ≠ g y := by
  constructor
  · rintro ⟨v,w,hv,hw,hn⟩
    rcases (e v).mp hv.1 with rfl|rfl <;> rcases (e w).mp hw.1 with rfl|rfl <;>
      first | contradiction | exact hn | exact Ne.symm hn
  · exact fun h => ⟨x,y,⟨(e _).mpr (.inl rfl),trivial⟩,⟨(e _).mpr (.inr rfl),trivial⟩,h⟩

/-- The question whether the known energy is at most τ changes its answer
across the two lifts exactly on the stated half-open interval. -/
theorem need_iff (τ : ℝ) :
    (z.decide (fun _ => True) (budget τ)).needsView ↔ 0 ≤ τ ∧ τ < 153/16 := by
  rw [Record.ask_iff,← budget_diff]
  exact disagreement z.fits (budget τ) left right possibilities

theorem fallback_gap :
    z.prediction fortyFive.opposite right 0 0 -
      z.prediction fortyFive.opposite left 0 0 = 3 := by
  have h := Record.opposite_contrast both_fit.2 both_fit.1
  change _ = -diagGain fortyFive * (right.image src 0 2-left.image src 0 2) at h
  refine h.trans ?_
  rw [gain_45,images.1,images.2]
  change -(2:ℝ) * (-6/5-3/10) = 3
  norm_num

end Example
end DARCIV
