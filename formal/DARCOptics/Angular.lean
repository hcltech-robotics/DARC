import DARCOptics.Dual

/-!
# Reading microscopic slopes from paired BRDF measurements

For the same incident direction, compare a co-located detector with a
detector in the macrosurface's mirror direction. The two ray cosines are
identical. Assume a common positive masking factor within each pair, as in
an even, separable Smith model. Masking may vary between pairs and states.
The Fresnel ratio may be calibrated, or cancelled against a reference pair.
-/

noncomputable section
open Matrix Real
namespace DARC.Optics

def cosine (p : Vec 2) := (√(1 + p ⬝ᵥ p))⁻¹
def incline (p : Vec 2) : V3 :=
  ![-p 0 * cosine p, -p 1 * cosine p, cosine p]

theorem tilt_pos (p : Vec 2) : 0 < 1 + p ⬝ᵥ p :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

theorem cosine_pos (p : Vec 2) : 0 < cosine p :=
  inv_pos.mpr (Real.sqrt_pos.mpr (tilt_pos p))

theorem incline_unit (p : Vec 2) : incline p ⬝ᵥ incline p = 1 := by
  have e : incline p ⬝ᵥ incline p = (1 + p ⬝ᵥ p) * (cosine p)^2 := by
    simp [incline, dotProduct, Fin.sum_univ_succ]
    ring
  rw [e, cosine, inv_pow, Real.sq_sqrt (tilt_pos p).le, mul_inv_cancel₀ (tilt_pos p).ne']

theorem paired_directions (p : Vec 2) :
    halfSlope (incline p) (incline p) = p ∧ halfSlope (incline p) (incline (-p)) = 0 ∧
      incline p 2 = cosine p ∧ incline (-p) 2 = cosine p := by
  have hc : cosine (-p) = cosine p := by simp [cosine]
  have h := cosine_pos p
  refine ⟨?_,?_,rfl,hc⟩
  · ext i
    fin_cases i <;> simp [incline, halfSlope] <;> field_simp
  · ext i
    fin_cases i <;> simp [incline, halfSlope, hc]

/-- Positive Fresnel factors at normal incidence and at the oblique
mirror angle, plus an unknown common geometric attenuation. -/
structure Exposure where
  normal : ℝ
  oblique : ℝ
  mask : ℝ
  hn : 0 < normal
  ho : 0 < oblique
  hm : 0 < mask

structure Pair where
  coaxial : ℝ
  mirror : ℝ

def localBRDF (P : Cov2) (f mask : ℝ) (l v : V3) :=
  specular P f mask (l 2) (v 2) (halfSlope l v)

def pairAt (P : Cov2) (p : Vec 2) (e : Exposure) : Pair :=
  ⟨localBRDF P e.normal e.mask (incline p) (incline p),
    localBRDF P e.oblique e.mask (incline p) (incline (-p))⟩

def Pair.ratio (x : Pair) := x.coaxial / x.mirror
def corrected (x : Pair) (p : Vec 2) (fr : ℝ) := x.ratio * fr / (1 + p ⬝ᵥ p)^2

theorem pair_ratio {P : Cov2} (hp : P.PosDef) (p : Vec 2) (e : Exposure) :
    (pairAt P p e).ratio =
      e.normal / e.oblique * (1 + p ⬝ᵥ p)^2 * exp (-quad P p / 2) := by
  obtain ⟨h1,h2,h3,h4⟩ := paired_directions p
  have hn := e.hn
  have ho := e.ho
  have hm := e.hm
  have hc := cosine_pos p
  have hv := peak_pos zero_lt_one hp
  simp only [Pair.ratio, pairAt, localBRDF, h1, h2, h3, h4, specular, ndf,
    zero_dotProduct, add_zero, one_pow, mul_one, slopePDF, depth, neg_zero, zero_div,
    Real.exp_zero, quad]
  field_simp

theorem corrected_eq {P : Cov2} (hp : P.PosDef) (p : Vec 2) (e : Exposure) :
    corrected (pairAt P p e) p (e.oblique / e.normal) = exp (-quad P p / 2) := by
  have hn := e.hn
  have ho := e.ho
  have h := tilt_pos p
  rw [corrected, pair_ratio hp]
  field_simp

/-- The same angular pair before and after deformation. Absolute Fresnel
factors and even their angular ratio cancel if the material is stable. -/
def Pair.change (x y : Pair) := -2 * log (y.ratio / x.ratio)

theorem pair_change {P Q : Cov2} (hp : P.PosDef) (hq : Q.PosDef)
    (p : Vec 2) (e b : Exposure) (hf : b.normal / b.oblique = e.normal / e.oblique) :
    (pairAt P p e).change (pairAt Q p b) = quad Q p - quad P p := by
  have h : 0 < e.normal / e.oblique * (1 + p ⬝ᵥ p)^2 :=
    mul_pos (div_pos e.hn e.ho) (pow_pos (tilt_pos p) _)
  rw [Pair.change, pair_ratio hp, pair_ratio hq, hf, mul_div_mul_left _ _ h.ne',
    Real.log_div (exp_pos _).ne' (exp_pos _).ne', Real.log_exp, Real.log_exp]
  ring

/-- Three slopes with the same coordinate step. The third samples the
diagonal and need not have the same Fresnel ratio as the first two. -/
def tilts (r : ℝ) : Fin 3 → Vec 2 := ![![r,0], ![0,r], ![r,r]]

def angularForm (r : ℝ) (d : V3) : Cov2 :=
  let b := (d 2 - d 0 - d 1) / (2 * r^2)
  !![d 0 / r^2, b; b, d 1 / r^2]

theorem angularForm_eq {r : ℝ} (hr : 0 < r) {K : Cov2} (hk : K 1 0 = K 0 1) :
    angularForm r (fun i => tilts r i ⬝ᵥ K *ᵥ tilts r i) = K := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [angularForm, tilts, dotProduct, mulVec, Fin.sum_univ_two, hk] <;> field_simp <;> ring

def readPrecision (r : ℝ) (x : Fin 3 → Pair) (fr : V3) :=
  angularForm r (fun i => -2 * log (corrected (x i) (tilts r i) (fr i)))

def measurePairs (r : ℝ) (P : Cov2) (e : Fin 3 → Exposure) : Fin 3 → Pair :=
  fun i => pairAt P (tilts r i) (e i)

theorem precision_eq {r : ℝ} (hr : 0 < r) {P : Cov2} (hp : P.PosDef)
    (e : Fin 3 → Exposure) :
    readPrecision r (measurePairs r P e) (fun i => (e i).oblique / (e i).normal) = P⁻¹ := by
  simp only [readPrecision, measurePairs, corrected_eq hp, Real.log_exp]
  refine Eq.trans ?_ (angularForm_eq hr (symmetric₂ hp.inv))
  apply congrArg (angularForm r)
  funext i
  unfold quad
  ring

/-- If the baseline shape is known, no Fresnel calibration is needed. -/
def updatePrecision (r : ℝ) (K : Cov2) (x y : Fin 3 → Pair) :=
  angularForm r (fun i => tilts r i ⬝ᵥ K *ᵥ tilts r i + (x i).change (y i))

theorem update_eq {r : ℝ} (hr : 0 < r) {P Q : Cov2} (hp : P.PosDef) (hq : Q.PosDef)
    (e b : Fin 3 → Exposure)
    (hf : ∀ i, (b i).normal / (b i).oblique = (e i).normal / (e i).oblique) :
    updatePrecision r P⁻¹ (measurePairs r P e) (measurePairs r Q b) = Q⁻¹ := by
  unfold updatePrecision
  refine Eq.trans ?_ (angularForm_eq hr (symmetric₂ hq.inv))
  apply congrArg (angularForm r)
  funext i
  rw [measurePairs, measurePairs, pair_change hp hq _ (e i) (b i) (hf i), quad, quad]
  ring

end DARC.Optics
