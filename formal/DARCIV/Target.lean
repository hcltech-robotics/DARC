import DARCIV.Line

/-! One calibrated pose for the independent pair with a known nonzero
reference mixed column. The second axis is parallel to the predicted line.
The sign test uses only a measured cross term; bulk stretch is not an input. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
namespace DARCIV


def plannedAxis (m : Cov2) (b : Vec 2) : Axis :=
  if h : m *ᵥ b ≠ 0 then aim _ h else ⟨0,1,by norm_num⟩

theorem aligned {M : Cov2} {b : Vec 2} (hm : 0 < M.det) (hb : b ≠ 0) :
    (plannedAxis M b).component (M *ᵥ b) = len (M *ᵥ b) := by
  rw [plannedAxis,dif_pos (map_nonzero hm hb),Axis.best]

namespace Front

def guess (f : Front) (p : Reference) := f.representative (mixedColumn p.S)
def axis (f : Front) (p : Reference) := plannedAxis (f.guess p) (mixedColumn p.S)
def nextPose (f : Front) (p : Reference) (d : Detector) (a : Tilt) :=
  (f.axis p).detector d a

def test (f : Front) (p : Reference) (a : Tilt) (F : Cov2) :=
  (f.axis p).residual a f.D F / a.t

def signDecode (f : Front) (p : Reference) (a : Tilt) (F : Cov2) :=
  if 0 < f.test p a F then f.guess p else -(f.guess p)

def bulkDecode (f : Front) (p : Reference) (a : Tilt) (F : Cov2) :=
  |f.test p a F| / len (f.guess p *ᵥ mixedColumn p.S)

def recover (f : Front) (p : Reference) (a : Tilt) (F : Cov2) : Trial :=
  ⟨f.signDecode p a F,f.bulkDecode p a F⟩

variable {p : Reference} {f : Front} {v : Trial}

def consistent (f : Front) (p : Reference) (v : Trial) :=
  f.C = front p.S ∧ f.K.PosDef ∧ f.independent ∧ v.regular ∧ f.fits v.M

theorem pair (h : f.consistent p v) :
    v.M = f.guess p ∨ v.M = -f.guess p := by
  have hc : f.C.PosDef := h.1.symm ▸ front_pd p.pd
  rcases representative_correct hc h.2.1 h.2.2.1 h.2.2.2.1.1 h.2.2.2.2 p.live with e|e
  · exact Or.inl e.symm
  · exact Or.inr (by rw [guess,e,neg_neg])

theorem guess_pos (h : f.consistent p v) : 0 < (f.guess p).det := by
  have hp := h.2.2.2.1.1
  rcases pair h with e|e
  · rwa [← e]
  · rw [e,show (-f.guess p).det = (f.guess p).det by simp [det_fin_two]] at hp
    exact hp

theorem contrast (h : f.consistent p v) (a : Tilt) :
    let F := tilted a (localCov (f.axis p).pose (v.image p))
    f.test p a F = v.s * (f.axis p).component (v.M *ᵥ mixedColumn p.S) := by
  have he : front (v.image p) = f.D := by
    rw [Trial.image,front_advance,← h.1]
    exact h.2.2.2.2.2.1
  dsimp only
  have k := (f.axis p).transported a p h.2.2.2.1
  rw [he] at k
  rw [test,k,div_eq_iff a.sin_ne]
  ring

theorem optimal (h : f.consistent p v) (a : Tilt) (u : Axis) (s : ℝ) :
    let d := f.guess p *ᵥ mixedColumn p.S
    |2*a.t*s*u.component d| ≤ |2*a.t*s*(f.axis p).component d| := by
  have hn := map_nonzero (guess_pos h) p.live
  dsimp only
  rw [axis,plannedAxis,dif_pos hn]
  exact u.optimal_separation a s hn

theorem recover_correct (h : f.consistent p v) (a : Tilt) :
    f.recover p a (tilted a (localCov (f.axis p).pose (v.image p))) = v := by
  have hp := guess_pos h
  have hs := h.2.2.2.1.2
  have hl := len_pos (map_nonzero hp p.live)
  have ht := contrast h a
  dsimp only at ht
  have align : (f.axis p).component (f.guess p *ᵥ mixedColumn p.S) =
      len (f.guess p *ᵥ mixedColumn p.S) := aligned hp p.live
  have hneg (u : Axis) (d : Vec 2) : u.component (-d) = -u.component d := by
    simp only [Axis.component,Pi.neg_apply]
    ring
  rcases pair h with e|e
  · rw [e,align] at ht
    apply Trial.ext
    · change f.signDecode _ _ _ = _
      rw [signDecode,ht,if_pos (mul_pos hs hl),← e]
    · change f.bulkDecode _ _ _ = _
      rw [bulkDecode,ht,abs_of_pos (mul_pos hs hl),mul_div_cancel_right₀ _ hl.ne']
  · rw [e,neg_mulVec,hneg,align,mul_neg] at ht
    apply Trial.ext
    · change f.signDecode _ _ _ = _
      rw [signDecode,ht,if_neg (not_lt.mpr (neg_nonpos.mpr (mul_pos hs hl).le)),← e]
    · change f.bulkDecode _ _ _ = _
      rw [bulkDecode,ht,abs_neg,abs_of_pos (mul_pos hs hl),mul_div_cancel_right₀ _ hl.ne']

/-- The pose is a function of the initial measurements and the known reference.
Only the four opacity samples at this selected pose are supplied to the last step. -/
theorem one_more_view (h : f.consistent p v) (d : Detector) (a : Tilt)
    {w : ℝ} (hw : 0 < w) (y : V3) :
    let cam := f.nextPose p d a
    let T := carry d.pose.axes (v.image p)
    f.recover p a (cam.read (cam.raw w T y)) = v := by
  have hdet : 0 < d.pose.axes.det := by rw [d.pose.oriented]; norm_num
  have hp := carry_pd (Trial.pd h.2.2.2.1 p) hdet
  dsimp only
  rw [(f.nextPose p d a).exact hp hw]
  unfold nextPose Axis.detector
  dsimp only
  rw [oblique_footprint,Axis.change_frame,local_world]
  exact recover_correct h a

end Front
end DARCIV
