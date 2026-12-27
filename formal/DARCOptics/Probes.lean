import DARCOptics.Opacity
import Mathlib.Data.Real.StarOrdered

/-!
# Recovering strain from four co-transported opacity probes

A probe returns one scalar, the sum of three projected determinants from
changes in peak log transmittance. The reference splat is the first probe.
Three independently observed variants broaden it along e₁, e₂ and e₁ + e₂.
All four use the same deformation and normal stretch. They need not have
equal weights. The decoder does not take the stretch as input.
-/

noncomputable section
open Matrix
namespace DARC.Optics

theorem gram_det (F : ShellGradient) :
    (gram F).det = (F.col 0 ⨯₃ F.col 1) ⬝ᵥ (F.col 0 ⨯₃ F.col 1) := by
  simp [gram, det_fin_two, mul_apply, col, cross_apply, dotProduct, Fin.sum_univ_succ]
  ring

theorem gram_pos {F : ShellGradient} (hf : Regular F) : 0 < (gram F).det := by
  rw [gram_det]
  exact cross_sq_pos hf

def signal (q : Splat) (w : ℝ) (F : ShellGradient) (s : ℝ) : ℝ :=
  ∑ i, updatedDet (views q.source i).det (peak w q.source i) (peak w (q.target F s) i)

def response (B : Cov2) (J : ℝ) (H : Cov2) := B.det * J + (B * H).trace

/-- A nonlinear optical measurement is linear in J = det G and H = v s² G. -/
theorem signal_eq (q : Splat) {w : ℝ} (hw : 0 < w) {F : ShellGradient} (hf : Regular F)
    {s : ℝ} (hs : 0 < s) :
    signal q w F s =
      response q.tangent (gram F).det ((q.normalVar * s^2) • gram F) := by
  have h := read_transport q.chart q.tangent q.normalVar hf s
  change readout (views (q.target F s)) (q.normalVar * s^2) = _ at h
  have ht := congrArg Stats.tr h
  have hd := congrArg Stats.det h
  dsimp only [readout, stats] at ht hd
  rw [ht, det_mul] at hd
  simp only [signal, updatedDet_eq hw q.source_pd (q.target_pd hf hs), response,
    Matrix.mul_smul, trace_smul, smul_eq_mul]
  exact sub_eq_iff_eq_add.mp hd

def broaden (B : Cov2) (h : ℝ) (u : Vec 2) : Cov2 := B + h • vecMulVec u u

theorem broaden_pd {B : Cov2} (hb : B.PosDef) {h : ℝ} (hh : 0 < h) (u : Vec 2) :
    (broaden B h u).PosDef := by
  have he : star u = u := by ext; simp
  exact hb.add_posSemidef ((he ▸ posSemidef_vecMulVec_self_star u : (vecMulVec u u).PosSemidef).smul hh.le)

def directions : Fin 4 → Vec 2 := ![![0,0], ![1,0], ![0,1], ![1,1]]

def Splat.probe (q : Splat) (h : ℝ) (hh : 0 < h) (i : Fin 4) : Splat :=
  {q with tangent := broaden q.tangent h (directions i)
          tangent_pd := broaden_pd q.tangent_pd hh _}

/-- Only the four sums are passed to the decoder. -/
abbrev Signals := Fin 4 → ℝ

def capture (q : Splat) (h : ℝ) (hh : 0 < h) (w : Fin 4 → ℝ) (F : ShellGradient)
    (s : ℝ) : Signals := fun i => signal (q.probe h hh i) (w i) F s

def design (B : Cov2) (h J : ℝ) (H : Cov2) : Signals :=
  fun i => response (broaden B h (directions i)) J H

theorem capture_eq (q : Splat) (h : ℝ) (hh : 0 < h) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i)
    {F : ShellGradient} (hf : Regular F) {s : ℝ} (hs : 0 < s) :
    capture q h hh w F s = design q.tangent h (gram F).det ((q.normalVar * s^2) • gram F) := by
  funext i
  exact signal_eq _ (hw i) hf hs

/-- Polarisation of the three finite differences. -/
def polarise (h : ℝ) (r : Signals) : Cov2 :=
  let c := (r 3 - r 1 - r 2 + r 0) / (2 * h)
  !![(r 1 - r 0)/h, c; c, (r 2 - r 0)/h]

theorem polarise_eq {B H : Cov2} (hb : B 1 0 = B 0 1) (hs : H 1 0 = H 0 1)
    {h : ℝ} (hh : 0 < h) (J : ℝ) :
    polarise h (design B h J H) = H + J • B.adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [polarise, design, directions, response, broaden, det_fin_two, trace_fin_two,
      adjugate_fin_two, mul_apply, Fin.sum_univ_two, hb, hs] <;> field_simp <;> ring

def decodeJ (B : Cov2) (h : ℝ) (r : Signals) := ((B * polarise h r).trace - r 0) / B.det

def decodeH (B : Cov2) (h : ℝ) (r : Signals) :=
  polarise h r - decodeJ B h r • B.adjugate

theorem decode_linear {B H : Cov2} (hb : B.PosDef) (hs : H 1 0 = H 0 1)
    {h : ℝ} (hh : 0 < h) (J : ℝ) :
    decodeJ B h (design B h J H) = J ∧ decodeH B h (design B h J H) = H := by
  have hz : design B h J H 0 = response B J H := by
    have he : broaden B h (directions 0) = B := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [broaden, directions]
    rw [design, he]
  have hj : decodeJ B h (design B h J H) = J := by
    rw [decodeJ, polarise_eq (symmetric₂ hb) hs hh, hz, response, Matrix.mul_add,
      Matrix.mul_smul, mul_adjugate, trace_add, trace_smul, trace_smul,
      trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
    apply (div_eq_iff hb.det_pos.ne').mpr
    push_cast
    ring
  exact ⟨hj, by rw [decodeH, polarise_eq (symmetric₂ hb) hs hh, hj, add_sub_cancel_right]⟩

/-- Current through-thickness variance, inferred from the optical data. -/
def decodeNormal (B : Cov2) (h : ℝ) (r : Signals) :=
  Real.sqrt ((decodeH B h r).det / decodeJ B h r)

def decodeGram (B : Cov2) (h : ℝ) (r : Signals) :=
  (decodeNormal B h r)⁻¹ • decodeH B h r

/-- Unit-stiffness membrane cost computed without a material fit at the receiver. -/
def decodeEnergy (B : Cov2) (h : ℝ) (r : Signals) :=
  ((decodeGram B h r).trace - 1)^2 + 1 - 2 * decodeJ B h r

/-- Recovery is exact for every regular local deformation. In particular it
does not require an isotropic probe, a known stretch or a known extinction mass. -/
theorem recover (q : Splat) (h : ℝ) (hh : 0 < h) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i)
    {F : ShellGradient} (hf : Regular F) {s : ℝ} (hs : 0 < s) :
    let r := capture q h hh w F s
    decodeJ q.tangent h r = (gram F).det ∧
    decodeNormal q.tangent h r = q.normalVar * s^2 ∧
    decodeGram q.tangent h r = gram F ∧
    decodeEnergy q.tangent h r = elastic 1 F := by
  dsimp only
  rw [capture_eq q h hh hw hf hs]
  let n := q.normalVar * s^2
  have hn : 0 < n := mul_pos q.normal_pos (sq_pos_of_pos hs)
  let r := design q.tangent h (gram F).det (n • gram F)
  have hsym : (n • gram F) 1 0 = (n • gram F) 0 1 := by simp [gram_symm]
  obtain ⟨hj,hH⟩ := decode_linear q.tangent_pd hsym hh (gram F).det
  have hn' : decodeNormal q.tangent h r = n := by
    unfold r
    rw [decodeNormal, hj, hH, det_smul, Fintype.card_fin, mul_div_cancel_right₀ _
      (gram_pos hf).ne', Real.sqrt_sq hn.le]
  have hg : decodeGram q.tangent h r = gram F := by
    rw [decodeGram, hn']
    unfold r
    rw [hH, inv_smul_smul₀ hn.ne']
  refine ⟨hj, hn', hg, ?_⟩
  change decodeEnergy q.tangent h r = _
  rw [decodeEnergy, hg, strain_identity]
  exact congrArg (fun j => ((gram F).trace - 1)^2 + 1 - 2 * j) hj

end DARC.Optics
