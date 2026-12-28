import DARCIV.Collision

/-! Why a strictly oblique view and an edge-on view have different
decision power. This theorem concerns uniform correctness over every
positive bulk stretch and a task that depends only on the unsigned map.
It makes no such restriction on a decision after a particular reading. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
namespace DARCIV

namespace Oblique
open DARC.Optics.Symmetry
variable {f : Front} {p : Reference} {M N : Cov2} {α : Type}
variable (u : Axis) (a : Tilt) (E : Cov2 → α)

def line (u : Axis) (r : ℝ) : Vec 2 := ![u.x+r*u.y,u.y-r*u.x]

theorem transverse (r : ℝ) : u.component (line u r) = 1 := by
  simp [line,Axis.component]
  linear_combination u.unit

theorem some_other {D : Cov2} (hd : D.PosDef) (R : ℝ) :
    ∃ t : ℝ, radiusSq D (line u t) ≠ R := by
  by_contra! h
  have nz : (![u.y,-u.x] : Vec 2) ≠ 0 := by
    intro e
    have p : u.y = 0 := congrFun e 0
    have q : -u.x = 0 := congrFun e 1
    nlinarith [u.unit]
  have eq : radiusSq D (line u 1) + radiusSq D (line u (-1)) -
      2*radiusSq D (line u 0) = 2 * radiusSq D ![u.y,-u.x] := by
    simp [radius_formula hd,line,dotProduct,mulVec,Fin.sum_univ_two]
    ring
  rw [h 1,h (-1),h 0] at eq
  linarith [radius_pos hd nz]

theorem third (p : Reference) (hf : f.valid) (hi : ¬f.independent)
    {r : ℝ} (hr : r ≠ 0) :
    ∃ T, f.fits T ∧ Y u p T ≠ 0 ∧ Y u p T ^ 2 ≠ r := by
  obtain ⟨t,ht⟩ := some_other u hf.2.2.1 (radiusSq f.C (mixedColumn p.S)/r)
  have ne : line u t ≠ 0 := by
    intro eq
    have h := transverse u t
    rw [eq] at h
    simp [Axis.component] at h
  obtain ⟨T,k,g,hk,et⟩ := Sharp.place p hf hi ne
  have e : Y u p T = k := by
    rw [Y,et]
    have l (b : Vec 2) : u.component (k • b) = k*u.component b := by
      simp [Axis.component];ring
    rw [l,transverse,mul_one]
  refine ⟨T,g,e.symm ▸ hk.ne',?_⟩
  intro bad
  rw [e] at bad
  have a := radius f (mixedColumn p.S) hf g
  rw [et,Sharp.scaled,bad,mul_comm] at a
  exact ht ((eq_div_iff hr).mpr a)

def flat (u : Axis) (p : Reference) (f : Front) (E : Cov2 → α) :=
  ∀ M N, f.fits M → f.fits N → Y u p M ≠ 0 → Y u p N ≠ 0 → E M = E N

theorem necessary (hf : f.valid) (hi : ¬f.independent) (hc : f.C = front p.S)
    (even : ∀ T, E (-T) = E T) (ok : solves u a p f E) :
    flat u p f E := by
  intro M N h g hm hn
  by_cases diff : Y u p M ^ 2 = Y u p N ^ 2
  · obtain ⟨T,w,ht,bad⟩ := third u p hf hi (pow_ne_zero 2 hm)
    exact (same_when_different u a E hf hc even ok w h ht hm bad).symm.trans
      (same_when_different u a E hf hc even ok w g ht hn (diff ▸ bad))
  · exact same_when_different u a E hf hc even ok h g hm hn diff

/-- Predict the map on any specified line, up to sign. -/
def onLine (p : Reference) (f : Front) (x : Vec 2) :=
  let b := mixedColumn p.S
  let k := √(radiusSq f.C b / radiusSq f.D x)
  decode f.C f.D b (k • x)

theorem on_line (p : Reference) (hf : f.valid) (hi : ¬f.independent)
    {x : Vec 2} (hx : x ≠ 0) :
    f.fits (onLine p f x) ∧
    (Y u p (onLine p f x) = 0 ↔ u.component x = 0) := by
  obtain ⟨T,k,g,hk,et⟩ := Sharp.place p hf hi hx
  have q := radius f (mixedColumn p.S) hf g
  rw [et,Sharp.scaled] at q
  have e : onLine p f x = T := by
    simp only [onLine,←q,mul_div_cancel_right₀ _ (radius_pos hf.2.2.1 hx).ne',
      Real.sqrt_sq hk.le]
    exact decode_of_fit hf.1 (det_pos g hf) p.live g.2.1 et
  rw [e]
  refine ⟨g,?_⟩
  have l (b : Vec 2) : u.component (k • b) = k*u.component b := by
    simp [Axis.component];ring
  rw [Y,et,l,mul_eq_zero,or_iff_right hk.ne']

def test (u : Axis) (a : Tilt) (p : Reference) (f : Front) (E : Cov2 → α) (F : Cov2) :=
  if u.residual a f.D F = 0 then E (onLine p f ![u.y,-u.x])
  else E (onLine p f (line u 0))

theorem test_correct (hf : f.valid) (hi : ¬f.independent) (hc : f.C = front p.S)
    (even : ∀ T, E (-T) = E T) (ok : flat u p f E)
    {v : Trial} (hv : f.supports v) :
    test u a p f E (u.observe a p v.M v.s) = E v.M := by
  have y : u.residual a f.D (u.observe a p v.M v.s) = a.t*v.s*Y u p v.M := by
    have h := u.transported a p hv.1
    rw [show front (v.image p) = f.D from
      (front_advance _ _ _).trans (by rw [←hc,hv.2.2.1])] at h
    exact h
  unfold test
  simp [y,a.sin_ne,hv.1.2.ne']
  split
  · rename_i zero
    have nz : (![u.y,-u.x] : Vec 2) ≠ 0 := by
      intro e
      have b : u.y = 0 := congrFun e 0
      have c : -u.x = 0 := congrFun e 1
      nlinarith [u.unit]
    have z := on_line u p hf hi nz
    have e := (z.2).mpr (by simp [Axis.component];ring)
    rcases axis_line u p hf z.1 hv.2 e zero with eq|eq
    · rw [eq]
    · rw [eq,even]
  · rename_i nz
    have ne : line u 0 ≠ 0 := by
      intro eq
      have h := transverse u 0
      rw [eq] at h
      simp [Axis.component] at h
    have z := on_line u p hf hi ne
    exact ok _ _ z.1 hv.2 (fun h => one_ne_zero ((transverse u 0).symm.trans (z.2.mp h))) nz

/-- A uniform unsigned decision from this one strict tilt can use only
whether the transported direction lies on the detector's exceptional line. -/
theorem iff_flat (hf : f.valid) (hi : ¬f.independent) (hc : f.C = front p.S)
    (even : ∀ T, E (-T) = E T) :
    solves u a p f E ↔ flat u p f E :=
  ⟨necessary u a E hf hi hc even,fun h => ⟨test u a p f E,fun _ hv =>
    test_correct u a E hf hi hc even h hv⟩⟩

end Oblique
end DARCIV
