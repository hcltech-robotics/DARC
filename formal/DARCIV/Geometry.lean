import DARCIV.Foundation

/-! Calibrated orthographic detectors and the two independent channel gains.
The signed local frame of a material patch is supplied. A record consists of
four centred full-line opacity samples. The pitch is in detector coordinates. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
namespace DARCIV


structure Detector where
  pose : Pose
  pitch : ℝ
  pos : 0 < pitch

def Detector.raw (d : Detector) (w : ℝ) (S : Cov3) (y : V3) :=
  sample d.pose d.pitch w S y

def Detector.read (d : Detector) (r : Samples) := readFootprint d.pitch r

def Detector.atTilt (d : Detector) (a : Tilt) : Detector :=
  ⟨oblique d.pose a, d.pitch, d.pos⟩

theorem Detector.exact (d : Detector) {S : Cov3} (hS : S.PosDef)
    {w : ℝ} (hw : 0 < w) (y : V3) :
    d.read (d.raw w S y) = d.pose.footprint S :=
  sample_decode d.pose d.pos hw hS y

theorem Detector.exact_tilt (d : Detector) (a : Tilt) {S : Cov3} (hS : S.PosDef)
    {w : ℝ} (hw : 0 < w) (y : V3) :
    (d.atTilt a).read ((d.atTilt a).raw w S y) = tilted a (localCov d.pose S) :=
  ((d.atTilt a).exact hS hw y).trans (oblique_footprint _ _ _)

/-- Consequence for any initial camera frame, without assuming it faces the
patch. Re-express the reconstructed world covariance in the supplied local frame. -/
def Detector.inFrame (d : Detector) (a : Tilt) (p : Pose) (r : Scan) :=
  localCov p (carry d.pose.axes (fromRays a d.pitch r))

theorem Detector.arbitrary_frame (d : Detector) (a : Tilt) (p : Pose)
    {S : Cov3} (hS : S.PosDef) {w : ℝ} (hw : 0 < w) (y : V3) :
    d.inFrame a p (capture d.pose a d.pitch w S y) = localCov p S := by
  unfold Detector.inFrame
  rw [world_from_rays d.pose a d.pos hw hS]

/-- Each state can start with a different calibrated orthographic camera.
Within each triple the state is fixed. No camera is required to revisit a past state. -/
theorem arbitrary_start_recovery (d e : Detector) (a b : Tilt) (p q : Pose)
    {S : Cov3} (hS : S.PosDef) (hb : mixedColumn (localCov p S) ≠ 0)
    {M : Cov2} (hm : 0 < M.det) {s w w' : ℝ}
    (hs : 0 < s) (hw : 0 < w) (hw' : 0 < w') (x y : V3) :
    let r := capture d.pose a d.pitch w S x
    let t := capture e.pose b e.pitch w' (carry (worldStep p q M s) S) y
    let U := d.inFrame a p r
    let V := e.inFrame b q t
    materialMap U V = M ∧ readStretch U V = s := by
  have hv := carry_pd hS (world_positive p q hm hs)
  have hp : (localCov p S).PosDef := p.rotated_pd hS
  dsimp only
  rw [d.arbitrary_frame a p hS hw, e.arbitrary_frame b q hv hw', world_components]
  exact ⟨decode_covariance hp hb hm hs, stretch_advance hp M hs⟩

def diagGain (a : Tilt) : ℝ := 4*a.c*a.t
def crossGain (a : Tilt) : ℝ := 2*a.t

theorem opposite_contrasts (a : Tilt) {S : Cov3} (h : S.PosDef) :
    tilted a S 0 0 - tilted a.opposite S 0 0 = diagGain a * mixedColumn S 0 ∧
    tilted a S 0 1 - tilted a.opposite S 0 1 = crossGain a * mixedColumn S 1 := by
  obtain ⟨e,f⟩ := tilted_entries a h
  obtain ⟨g,k⟩ := tilted_entries a.opposite h
  rw [e,f,g,k]
  change _ = _ * S 0 2 ∧ _ = _ * S 1 2
  simp only [Tilt.opposite, diagGain, crossGain]
  constructor <;> ring

theorem angle_factor (a : Tilt) (θ : ℝ) (hc : a.c = cos θ) (ht : a.t = sin θ) :
    diagGain a = 2 * sin (2*θ) := by
  rw [diagGain,hc,ht,Real.sin_two_mul]
  ring

theorem gain_identity (a : Tilt) :
    (diagGain a)^2 + 4*(a.c^2-a.t^2)^2 = 4 := by
  unfold diagGain
  calc
    _ = 4 * (a.c^2 + a.t^2)^2 := by ring
    _ = 4 := by rw [a.unit]; norm_num

theorem best_diagonal (a : Tilt) :
    |diagGain a| ≤ 2 ∧ (|diagGain a| = 2 ↔ a.c^2 = a.t^2) := by
  have h := gain_identity a
  have h' : |diagGain a|^2 + 4*(a.c^2-a.t^2)^2 = 4 := by rwa [sq_abs]
  have hn := abs_nonneg (diagGain a)
  refine ⟨by nlinarith [sq_nonneg (a.c^2-a.t^2)], ?_⟩
  constructor
  · intro e
    have eq : (a.c^2-a.t^2)^2 = 0 := by rw [e] at h'; linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp eq)
  · intro e
    rw [e, sub_self] at h'
    nlinarith

theorem gain_45 : diagGain fortyFive = 2 := by
  simp only [diagGain,fortyFive]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

/-- Equal absolute errors in the two recovered diagonal entries, no noise
model for raw intensities. This is the exact largest error for that channel. -/
def contrastError (a : Tilt) (ep em : ℝ) := |(ep-em) / diagGain a|

theorem worst_diagonal (a : Tilt) {ε : ℝ} (he : 0 ≤ ε) :
    (∀ ep em, |ep| ≤ ε → |em| ≤ ε →
      contrastError a ep em ≤ 2*ε / |diagGain a|) ∧
    contrastError a ε (-ε) = 2*ε / |diagGain a| := by
  constructor
  · intro ep em hp hm
    rw [contrastError,abs_div]
    exact div_le_div_of_nonneg_right
      (by linarith [abs_sub ep em]) (abs_nonneg _)
  · rw [contrastError,abs_div,sub_neg_eq_add,← two_mul,abs_of_nonneg (by positivity : 0 ≤ 2*ε)]

theorem diagonal_minimax (a : Tilt) {ε : ℝ} (he : 0 ≤ ε) :
    contrastError fortyFive ε (-ε) ≤ contrastError a ε (-ε) := by
  have h : 0 < |diagGain a| := abs_pos.mpr (mul_ne_zero (mul_ne_zero (by norm_num)
    a.cos_ne) a.sin_ne)
  rw [(worst_diagonal fortyFive he).2,(worst_diagonal a he).2,gain_45,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_left (by positivity) h (best_diagonal a).1

end DARCIV
