import DARCIV.Gate

/-! A lower bound for *every* admissible front record with proportional
forms, with a known reference. The detector is selected first. A pair of
alternative motions is then constructed along its viewing direction. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
namespace DARCIV

open DARC.Optics.Symmetry
namespace Sharp

variable {f : Front} {p : Reference}

def ray (d : Pose) : Vec 2 := ![d.axes 0 2,d.axes 1 2]

def channel (d : Pose) (b : Vec 2) (k : ℝ) (i : Fin 3) :=
  b 0*d.axes 0 i + b 1*d.axes 1 i + k*d.axes 2 i

private theorem ortho (d : Pose) (i : Fin 3) (hi : i ≠ 2) :
    channel d (ray d) (d.axes 2 2) i = 0 := by
  have h := congrArg (fun P : Cov3 => P 2 i) d.ortho
  simp [mul_apply,Fin.sum_univ_succ,Ne.symm hi] at h
  simp only [channel,ray,Matrix.cons_val_zero,Matrix.cons_val_one]
  linarith

private theorem frontal {d : Pose} (h : ray d = 0) :
    d.axes 2 0 = 0 ∧ d.axes 2 1 = 0 := by
  have hx : d.axes 0 2 = 0 := congrFun h 0
  have hy : d.axes 1 2 = 0 := congrFun h 1
  have hz := congrArg (fun P : Cov3 => P 2 2) d.ortho
  simp [mul_apply,Fin.sum_univ_succ,hx,hy] at hz
  have nz : d.axes 2 2 ≠ 0 := by intro he; simp [he] at hz
  have z (i : Fin 3) (hi : i ≠ 2) : d.axes 2 i = 0 := by
    have e := ortho d i hi
    simp [channel,h] at e
    exact e.resolve_left nz
  exact ⟨z 0 (by decide),z 1 (by decide)⟩

def volume (D : Cov2) (b : Vec 2) (v s : ℝ) : Cov3 :=
  assemble D (s • b) (s^2*v)

theorem move {M : Cov2} (hm : 0 < M.det)
    (p : Reference) {s : ℝ} (hs : 0 < s) :
    advanceCov M s p.S =
      volume (spread M (front p.S)) (M *ᵥ mixedColumn p.S) (normalVar p.S) s := by
  rw [← reassemble (advance_pd hm hs p.pd),front_advance,mixed_advance,normal_advance]
  rfl

private theorem entry (d : Pose) (D : Cov2) (b : Vec 2) (v s r : ℝ) (i j : Fin 3) :
    (d.axesᵀ * volume D b v s * d.axes) i j -
    (d.axesᵀ * volume D (-b) v r * d.axes) i j =
    (s+r)*(channel d b ((s-r)*v/2) i * d.axes 2 j +
           channel d b ((s-r)*v/2) j * d.axes 2 i) := by
  simp [volume,assemble,channel,mul_apply,Fin.sum_univ_succ]
  ring

theorem invisible (d : Pose) (D : Cov2) (b : Vec 2) (v s r : ℝ)
    (h : (d.axes 2 0 = 0 ∧ d.axes 2 1 = 0) ∨
      (channel d b ((s-r)*v/2) 0 = 0 ∧ channel d b ((s-r)*v/2) 1 = 0)) :
    d.footprint (volume D b v s) = d.footprint (volume D (-b) v r) := by
  have e (i j : Fin 3) (hi : i = 0 ∨ i = 1) (hj : j = 0 ∨ j = 1) :
      (d.axesᵀ * volume D b v s * d.axes) i j =
      (d.axesᵀ * volume D (-b) v r * d.axes) i j := by
    apply sub_eq_zero.mp
    rw [entry]
    rcases h with ⟨x,y⟩|⟨x,y⟩ <;>
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp [x,y]
  ext i j
  apply e (axes 0 i) (axes 0 j)
  · fin_cases i <;> decide
  · fin_cases j <;> decide

theorem scaled (D : Cov2) (b : Vec 2) (k : ℝ) :
    radiusSq D (k • b) = k^2 * radiusSq D b := by
  rw [radiusSq,radiusSq,whiten,mulVec_smul,smul_dotProduct,dotProduct_smul]
  simp only [whiten,smul_eq_mul,pow_two,mul_assoc]

theorem reverse_fit {M : Cov2} (h : f.fits M) : f.fits (-M) := by
  have e : (-M).det = M.det := by simp [det_fin_two]
  exact ⟨e.trans h.1,by simpa [spread] using h.2.1,by simpa [spread] using h.2.2⟩

theorem distinct {M : Cov2} (hm : 0 < M.det) : M ≠ -M := by
  intro e
  have h (i j : Fin 2) : M i j = 0 := by
    have f := congrArg (fun P : Cov2 => P i j) e
    simp only [neg_apply] at f
    linarith
  have z : M = 0 := by ext i j; exact h _ _
  norm_num [z,det_fin_two] at hm

/-- Every tangent line is possible in the proportional branch. Only its
length in the known target metric is fixed. -/
theorem place (p : Reference) (hf : f.valid) (hi : ¬f.independent)
    {x : Vec 2} (hx : x ≠ 0) :
    ∃ (M : Cov2) (k : ℝ), f.fits M ∧ 0 < k ∧ M *ᵥ mixedColumn p.S = k • x := by
  let b := mixedColumn p.S
  have hb : b ≠ 0 := p.live
  have hu := radius_pos hf.1 hb
  have hw := radius_pos hf.2.2.1 hx
  let k := √(radiusSq f.C b / radiusSq f.D x)
  have hk : 0 < k := Real.sqrt_pos.mpr (div_pos hu hw)
  have e : radiusSq f.D (k • x) = radiusSq f.C b := by
    rw [scaled,show k^2 = _ from Real.sq_sqrt (div_pos hu hw).le,div_mul_cancel₀ _ hw.ne']
  obtain ⟨h,hD,hb'⟩ := decode_fits hf.1 hf.2.2.1 hb e
  obtain ⟨v,hv⟩ := (Front.supported_iff f hf.1 hf.2.1).mpr hf
  have fit := Front.supported_round hf hi hv (liftMap _ h) (by rw [mat_lift];exact hD)
  rw [mat_lift] at fit
  exact ⟨_,k,fit.2,hk,hb'⟩


/-- Choose positive stretches only after the ray is known. There is no
bound or constitutive relation on the bulk stretch in this class. -/
theorem align (p : Reference) (hf : f.valid) (hi : ¬f.independent) (d : Pose) :
    ∃ (M : Cov2) (s r : ℝ), f.fits M ∧ 0 < s ∧ 0 < r ∧
      ((d.axes 2 0 = 0 ∧ d.axes 2 1 = 0) ∨
       (channel d (M *ᵥ mixedColumn p.S) ((s-r)*normalVar p.S/2) 0 = 0 ∧
        channel d (M *ᵥ mixedColumn p.S) ((s-r)*normalVar p.S/2) 1 = 0)) := by
  by_cases zero : ray d = 0
  · obtain ⟨v,hv⟩ := (Front.supported_iff f hf.1 hf.2.1).mpr hf
    exact ⟨v.M,1,1,hv.2,one_pos,one_pos,.inl (frontal zero)⟩
  obtain ⟨M,k,hm,_,e⟩ := place p hf hi zero
  let δ := 2*k*d.axes 2 2/normalVar p.S
  let r := 1+|δ|
  let s := r+δ
  have hr : 0 < r := by unfold r;positivity
  have hs : 0 < s := by dsimp [s,r];linarith [neg_le_abs δ]
  have depth : (s-r)*normalVar p.S/2 = k*d.axes 2 2 := by
    rw [show s-r=δ by unfold s;ring,show δ*_ = _ from
      div_mul_cancel₀ (2*k*d.axes 2 2) (normal_positive p.pd).ne']
    ring
  have h (i : Fin 3) (hn : i ≠ 2) :
      channel d (M *ᵥ mixedColumn p.S) ((s-r)*normalVar p.S/2) i = 0 := by
    rw [e,depth]
    have o := ortho d i hn
    unfold channel at o ⊢
    simp only [Pi.smul_apply,smul_eq_mul]
    linear_combination k*o
  exact ⟨M,s,r,hm,hs,hr,.inr ⟨h 0 (by decide),h 1 (by decide)⟩⟩

/-- For every compatible proportional front record there is no uniformly
successful single extra projection, even given the full reference S.
The detector can have arbitrary axes, origin and positive pitch. -/
theorem every_detector (hf : f.valid) (hi : ¬f.independent) (hc : f.C = front p.S)
    (d : Detector) :
    ∃ v w : Trial, f.supports v ∧ f.supports w ∧ v.M ≠ w.M ∧ w.M = -v.M ∧
      d.pose.footprint (v.image p) = d.pose.footprint (w.image p) := by
  obtain ⟨M,s,r,h,hs,hr,aligns⟩ := align p hf hi d.pose
  have hm : 0 < M.det := h.1.symm ▸ hf.2.2.2.2.1
  have hn : 0 < (-M).det := (reverse_fit h).1.symm ▸ hf.2.2.2.2.1
  refine ⟨⟨M,s⟩,⟨-M,r⟩,⟨⟨hm,hs⟩,h⟩,⟨⟨hn,hr⟩,reverse_fit h⟩,distinct hm,rfl,?_⟩
  change d.pose.footprint (advanceCov M s p.S) = d.pose.footprint (advanceCov (-M) r p.S)
  rw [move hm p hs,move hn p hr,← hc,h.2.1,(reverse_fit h).2.1,neg_mulVec]
  exact invisible _ _ _ _ _ _ aligns

theorem one_view_impossible (hf : f.valid) (hi : ¬f.independent) (hc : f.C = front p.S)
    (select : Reference → Front → Detector) (w : ℝ) (y : V3) :
    ¬ ∃ recover : Reference → Front → Samples → Cov2,
      ∀ v, f.supports v →
        recover p f ((select p f).raw w (v.image p) y) = v.M := by
  rintro ⟨recover,ok⟩
  obtain ⟨v,u,hv,hu,ne,_,eq⟩ := every_detector hf hi hc (select p f)
  have a := ok v hv
  have b := ok u hu
  rw [Detector.raw,sample_ideal _ _ _ (Trial.pd hv.1 p),eq] at a
  rw [Detector.raw,sample_ideal _ _ _ (Trial.pd hu.1 p)] at b
  exact ne (a.symm.trans b)

theorem no_front_sign (hf : f.valid) : ¬ ∃ M : Cov2, ∀ v, f.supports v → M = v.M := by
  rintro ⟨M,ok⟩
  obtain ⟨v,hv⟩ := (Front.supported_iff f hf.1 hf.2.1).mpr hf
  have hn : 0 < (-v.M).det := (reverse_fit hv.2).1.symm ▸ hf.2.2.2.2.1
  exact distinct hv.1.1 ((ok _ hv).symm.trans (ok ⟨-v.M,1⟩ ⟨⟨hn,one_pos⟩,reverse_fit hv.2⟩))

end Sharp
end DARCIV
