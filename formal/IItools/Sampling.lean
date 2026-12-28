import DARCII

/-!
# Reduced spatial acquisition as an external client of DARC II

The data are indexed by Fin 8. Four front samples, two oblique centres
and two offsets from the same oblique detector suffice. The reconstruction
identities are on the image of the model and do not validate omitted rays.
-/

noncomputable section
open Matrix Real
namespace DARC.Optics.Signed.SamplingChecks
open DARC.Optics.Symmetry

abbrev Eight := Fin 8 → ℝ

def eight (r : Scan) : Eight :=
  ![r.centre.centre, r.centre.offsets 0, r.centre.offsets 1, r.centre.offsets 2,
    r.plus.centre, r.minus.centre, r.plus.offsets 1, r.plus.offsets 2]

def face (z : Eight) : Samples := ⟨z 0, ![z 1, z 2, z 3]⟩

private theorem face_eight (r : Scan) : face (eight r) = r.centre := by
  have h : ![r.centre.offsets 0, r.centre.offsets 1, r.centre.offsets 2] =
      r.centre.offsets := by
    funext n
    fin_cases n <;> rfl
  change Samples.mk r.centre.centre _ = r.centre
  exact congrArg (Samples.mk r.centre.centre) h

def centreSum (a : Tilt) (C : Cov2) := 2*a.c*C 0 1

def fromPeak (w peak : ℝ) := (w / (2 * π * attenuation peak))^2

def crossFrom (d e D peak vertical diagonal : ℝ) :=
  let q := fun obs => -2 * log (attenuation obs / attenuation peak)
  (e - D * (q diagonal - q vertical) / d^2) / 2

private theorem peak_det {w : ℝ} (hw : 0 < w) {F : Cov2} (hf : F.PosDef) (d : ℝ) :
    fromPeak w (ideal d w F).centre = F.det := by
  have hp := Real.pi_pos
  have hd := hf.det_pos
  simp only [fromPeak, ideal, attenuation_eq, peakDepth]
  have h : w / (2 * π * (w / (2 * π * √F.det))) = √F.det := by
    field_simp
  rw [h, Real.sq_sqrt hd.le]

private theorem log_depth {w : ℝ} (hw : 0 < w) {F : Cov2} (hf : F.PosDef)
    (d : ℝ) (n : Fin 3) :
    -2 * log (attenuation ((ideal d w F).offsets n) / attenuation (ideal d w F).centre)
      = tilts d n ⬝ᵥ F⁻¹ *ᵥ tilts d n := by
  simp only [ideal, attenuation_eq, depth, mul_div_cancel_left₀ _ (peak_pos hw hf).ne',
    Real.log_exp]
  ring

private theorem cross_eq {d w : ℝ} (hd : 0 < d) (hw : 0 < w) {F : Cov2} (hf : F.PosDef) :
    let r := ideal d w F
    crossFrom d (F 1 1) F.det r.centre (r.offsets 1) (r.offsets 2) = F 0 1 := by
  have hD := hf.det_pos
  dsimp only [crossFrom]
  rw [log_depth hw hf, log_depth hw hf, Matrix.inv_def, Ring.inverse_eq_inv, adjugate_fin_two]
  simp [tilts, dotProduct, mulVec, Fin.sum_univ_two, symmetric₂ hf]
  field_simp
  ring

private theorem tilt_pd (a : Tilt) {S : Cov3} (hs : S.PosDef) : (tilted a S).PosDef := by
  have ha : 0 < a.axesᵀ.det := by rw [det_transpose, axes_det]; norm_num
  apply front_pd
  simpa only [carry, transpose_transpose] using carry_pd hs ha

private theorem fixed22 (a : Tilt) (S : Cov3) : tilted a S 1 1 = front S 1 1 := by
  simp [tilted, front, views, axes, Tilt.axes, mul_apply, Fin.sum_univ_succ]

private theorem sum12 (a : Tilt) {S : Cov3} (hs : S.PosDef) :
    tilted a S 0 1 + tilted a.opposite S 0 1 = centreSum a (front S) := by
  rw [(tilted_entries a hs).2, (tilted_entries a.opposite hs).2]
  simp [centreSum, front, axes, views, Tilt.opposite]
  ring

def fill (e D x : ℝ) : Cov2 := !![(D + x^2)/e, x; x, e]

private theorem fill_eq {F : Cov2} (hf : F.PosDef) :
    fill (F 1 1) F.det (F 0 1) = F := by
  have h : 0 < F 1 1 := by
    simpa [dotProduct, mulVec, Fin.sum_univ_two] using hf.2 ![0,1] (by simp)
  have h0 : (F.det + F 0 1 ^ 2) / F 1 1 = F 0 0 := by
    rw [det_fin_two, symmetric₂ hf, div_eq_iff h.ne']
    ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fill, h0, symmetric₂ hf]

def front8 (i : Rig) (z : Eight) := readFootprint i.step (face z)

def weight8 (i : Rig) (z : Eight) :=
  attenuation (face z).centre * (2 * π * √(front8 i z).det)

def views8 (i : Rig) (z : Eight) : Triple Cov2 :=
  let C := front8 i z
  let e := C 1 1
  let w := weight8 i z
  let U := fromPeak w (z 4)
  let V := fromPeak w (z 5)
  let x := crossFrom i.step e U (z 4) (z 6) (z 7)
  ⟨C, fill e U x, fill e V (centreSum i.tilt C - x)⟩

def cov8 (i : Rig) (z : Eight) := recoverCov i.tilt (views8 i z)

def expand (i : Rig) (z : Eight) := i.project (weight8 i z) (cov8 i z)

variable (i : Rig) {w : ℝ} (hw : 0 < w) {S : Cov3} (hs : S.PosDef)

include hw hs in
private theorem front8_project : front8 i (eight (i.project w S)) = front S := by
  rw [front8, face_eight]
  exact ideal_decode (front_pd hs) i.step_pos hw

include hw hs in
private theorem weight8_project : weight8 i (eight (i.project w S)) = w := by
  unfold weight8
  rw [front8_project i hw hs, face_eight]
  change attenuation (opacity (peakDepth w (front S))) * _ = w
  rw [attenuation_eq, peakDepth, div_mul_cancel₀ _ (by have := (front_pd hs).det_pos; positivity)]

include hw hs in
theorem views8_project : views8 i (eight (i.project w S)) = projections i.tilt S := by
  have hp := tilt_pd i.tilt hs
  have hn := tilt_pd i.tilt.opposite hs
  have cr := cross_eq i.step_pos hw hp
  dsimp only at cr
  rw [fixed22] at cr
  have plus := fill_eq hp
  have minus := fill_eq hn
  rw [fixed22] at plus minus
  have flip : centreSum i.tilt (front S) - tilted i.tilt S 0 1 =
      tilted i.tilt.opposite S 0 1 := by rw [← sum12 i.tilt hs]; ring
  dsimp only [views8]
  rw [front8_project i hw hs, weight8_project i hw hs]
  let P := ideal i.step w (tilted i.tilt S)
  let N := ideal i.step w (tilted i.tilt.opposite S)
  have h4 : eight (i.project w S) 4 = P.centre := rfl
  have h5 : eight (i.project w S) 5 = N.centre := rfl
  have h6 : eight (i.project w S) 6 = P.offsets 1 := rfl
  have h7 : eight (i.project w S) 7 = P.offsets 2 := rfl
  rw [h4, h5, h6, h7]
  unfold P N
  rw [peak_det hw hp, peak_det hw hn, cr, flip, plus, minus]
  rfl

include hw hs in
theorem eight_project : cov8 i (eight (i.project w S)) = S ∧
    weight8 i (eight (i.project w S)) = w := by
  refine ⟨?_, weight8_project i hw hs⟩
  rw [cov8, views8_project i hw hs, recover_cov i.tilt hs]

theorem expand_valid {r : Scan} (hr : i.Valid r) : expand i (eight r) = r := by
  have h := eight_project i hr.2.1 hr.1
  rw [hr.2.2] at h
  rw [expand, h.1, h.2, hr.2.2]


/-- The eight opacities come from the actual registered full-line rays. -/
theorem from_eight (p : Pose) (x : V3) {S : Cov3} (hs : S.PosDef) {w : ℝ} (hw : 0 < w) :
    let z := eight (i.measure p w S x)
    cov8 i z = localCov p S ∧ weight8 i z = w := by
  rw [i.measure_eq p w hs x]
  exact eight_project i hw (p.rotated_pd hs)

def record (r : Reading) : Eight × Glints := (eight r.rays, r.glints)

/-- The missing samples are existentially quantified, never supplied to the observer. -/
def fits8 (p q : Pose) (i j : Rig) (k : SpecMeter) (x y : V3)
    (a b : Eight × Glints) (g : Motion) :=
  ∃ r t : Reading, record r = a ∧ record t = b ∧ FitsReading p q i j k x y r t g

private theorem same_record {r t : Reading} (hr : i.Valid r.rays)
    (ht : i.Valid t.rays) (h : record r = record t) : r = t := by
  have ha : r.rays = t.rays := by
    have he : eight r.rays = eight t.rays := congrArg Prod.fst h
    rw [← expand_valid i hr, ← expand_valid i ht, he]
  have hb : r.glints = t.glints := congrArg Prod.snd h
  cases r
  cases t
  congr

/-- For spatially valid scans, the entire joint solution set survives compression.
This also holds for inconsistent angular data or a non-singleton solution set. -/
theorem same_fibre (p q : Pose) (j : Rig) (k : SpecMeter) (x y : V3)
    {r t : Reading} (hr : i.Valid r.rays) (ht : j.Valid t.rays) (g : Motion) :
    fits8 p q i j k x y (record r) (record t) g ↔ FitsReading p q i j k x y r t g := by
  constructor
  · rintro ⟨a,b,ha,hb,s,h,P,he⟩
    have v := (validated_of_coupled he).spatial
    have e := same_record i v.1 hr ha
    have f := same_record j v.2.1 ht hb
    subst a
    subst b
    exact ⟨s,h,P,he⟩
  · intro h
    exact ⟨r,t,rfl,rfl,h⟩

def motion8 (i j : Rig) (a b : Eight) : Cov2 := materialMap (cov8 i a) (cov8 j b)

theorem signed_eight (p q : Pose) (j : Rig) (k : SpecMeter) (x y : V3)
    {S : Cov3} (hs : S.PosDef) {P M : Cov2} (hp : P.PosDef) (hm : 0 < M.det)
    {w s h : ℝ} (hw : 0 < w) (ht : 0 < s) (hh : 0 < h) :
    let r := record (referenceReading p i k x w S P)
    let t := record (currentReading p q j k y w S P M s h)
    ((∃! g : Motion, fits8 p q i j k x y r t g) ↔ mixedColumn (localCov p S) ≠ 0) ∧
    (mixedColumn (localCov p S) ≠ 0 → motion8 i j r.1 t.1 = M) := by
  have hc := carry_pd hs (world_positive p q hm ht)
  have hr : i.Valid (referenceReading p i k x w S P).rays := i.valid_measure p hw hs x
  have hf : j.Valid (currentReading p q j k y w S P M s h).rays := j.valid_measure q hw hc y
  dsimp only
  constructor
  · have e := (signed_observability p q i j k x y hs hp hm hw ht hh).1
    simp only [ExistsUnique, same_fibre i p q j k x y hr hf, FitsReading]
    exact e
  · intro hb
    change materialMap (cov8 i (eight (i.measure p w S x)))
      (cov8 j (eight (j.measure q w (carry (worldStep p q M s) S) y))) = M
    rw [(from_eight i p x hs hw).1, (from_eight j q y hc hw).1, world_components]
    exact decode_covariance (p.rotated_pd hs) hb hm ht

#print axioms from_eight
#print axioms same_fibre
#print axioms signed_eight


/- The particular six initial values in the review do not always leave
only one further scalar to measure. The following family preserves all six. -/

def family (b : ℝ) : Cov3 := !![1,0,0; 0,1,b; 0,b,1+b^2]
def ellipse (r : ℝ) : Cov2 := !![1+r^2,r; r,1]

private theorem family_pd (b : ℝ) : (family b).PosDef := by
  let A : Cov3 := !![1,0,0; 0,1,0; 0,b,1]
  have ha : 0 < A.det := by simp [A, det_fin_three]
  have he : family b = carry A 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [family, A, carry, mul_apply, Fin.sum_univ_succ]
    ring
  rw [he]
  exact carry_pd PosDef.one ha

private theorem family_view (a : Tilt) (b : ℝ) :
    tilted a (family b) = ellipse (a.t*b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tilted, front, views, axes, Tilt.axes, family, ellipse, mul_apply, Fin.sum_univ_succ]
  · nlinarith only [a.unit]
  · ring

private theorem ellipse_det (r : ℝ) : (ellipse r).det = 1 := by
  simp [ellipse, det_fin_two]
  ring

private theorem ellipse_quad (u : Vec 2) (r : ℝ) :
    u ⬝ᵥ (ellipse r)⁻¹ *ᵥ u = (u 0 - r*u 1)^2 + (u 1)^2 := by
  rw [Matrix.inv_def, ellipse_det, Ring.inverse_eq_inv, adjugate_fin_two]
  simp [dotProduct, mulVec, Fin.sum_univ_two, ellipse]
  ring

private theorem ambiguity (u : Vec 2) :
    ∃ r t : ℝ, r ≠ t ∧ (u 0 - r*u 1)^2 = (u 0 - t*u 1)^2 := by
  by_cases h : u 1 = 0
  · exact ⟨0,1,zero_ne_one, by simp [h]⟩
  refine ⟨u 0 / u 1 + 1, u 0 / u 1 - 1, by linarith, ?_⟩
  field_simp
  ring

abbrev Six := Samples × ℝ × ℝ

def six (r : Scan) : Six := (r.centre, r.plus.centre, r.minus.centre)

private theorem family_six (w b : ℝ) :
    six (i.project w (family b)) = six (i.project w (family 0)) := by
  have eq (c : ℝ) : front (family c) = 1 := by
    ext j k
    fin_cases j <;> fin_cases k <;> rfl
  simp only [six, Rig.project, Triple.map, projections, eq, ideal, peakDepth,
    family_view, ellipse_det]

/-- A deterministic policy uses the six scalars to choose either tilt and any
offset in that detector. The seventh observation is an actual ray integral. -/
def seventh (policy : Six → Bool × Vec 2) (w : ℝ) (S : Cov3) : ℝ :=
  let z := policy (six (i.project w S))
  let a := if z.1 then i.tilt else i.tilt.opposite
  let p := oblique OneTilt.origin a
  p.alpha w S 0 (z.2 + p.screen 0)

/-- Having taken the front and both peaks, even an adaptive seventh ray in
either oblique detector need not identify the scan. No claim is made about
other initial layouts, additional angular information or global minimality. -/
theorem seventh_alias (policy : Six → Bool × Vec 2) {w : ℝ} (hw : 0 < w) :
    ∃ S T : Cov3, S.PosDef ∧ T.PosDef ∧ i.project w S ≠ i.project w T ∧
      six (i.project w S) = six (i.project w T) ∧
      seventh i policy w S = seventh i policy w T := by
  let z := policy (six (i.project w (family 0)))
  let a := if z.1 then i.tilt else i.tilt.opposite
  have step (b : ℝ) : seventh i policy w (family b) =
      opacity (depth w (ellipse (a.t*b)) z.2) := by
    dsimp only [seventh]
    rw [family_six i w b, Pose.alpha_eq _ _ (family_pd b), add_sub_cancel_right,
      oblique_footprint, OneTilt.local_origin, family_view]
  obtain ⟨r,t,ne,e⟩ := ambiguity z.2
  have ht := a.sin_ne
  have hr := family_pd (r/a.t)
  have hs := family_pd (t/a.t)
  refine ⟨_,_,hr,hs,?_,?_,?_⟩
  · intro same
    have h := congrArg i.covariance same
    rw [(i.project_left_inverse hw hr).1, (i.project_left_inverse hw hs).1] at h
    have he : r/a.t = t/a.t := congrArg (fun C : Cov3 => C 1 2) h
    exact ne (div_left_inj' ht |>.mp he)
  · exact (family_six i w _).trans (family_six i w _).symm
  · rw [step, step]
    simp only [mul_div_cancel₀ _ ht, depth, peakDepth, ellipse_det, ellipse_quad, e]

#print axioms seventh_alias

end DARC.Optics.Signed.SamplingChecks
