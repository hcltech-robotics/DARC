import DARCIV.Target

/-! Stop at the front readings if the answer is already fixed. Angular
data enter as calibrated forms. The material law and initial material map
are supplied independently. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
namespace DARCIV

open DARC.Optics.Symmetry
namespace Front

def valid (f : Front) :=
  f.C.PosDef ∧ f.K.PosDef ∧ f.D.PosDef ∧ f.L.PosDef ∧ 0 < f.area ∧
    Joint.checks f.C f.K f.D f.L f.area

def supports (f : Front) (v : Trial) := v.regular ∧ f.fits v.M

theorem supported_iff (f : Front) (hc : f.C.PosDef) (hk : f.K.PosDef) :
    (∃ v, f.supports v) ↔ f.valid := by
  constructor
  · rintro ⟨v,hr,h⟩
    have hm := hr.1
    exact ⟨hc,hk,h.2.1 ▸ spread_pd hm hc,h.2.2 ▸ spread_pd hm hk,h.1 ▸ hm,
      Joint.checks_of_fit h⟩
  · rintro ⟨_,_,hd,hl,ha,e⟩
    obtain ⟨M,h⟩ := (Joint.compatible_iff hc hk hd hl ha).mpr e
    exact ⟨⟨M,1⟩,⟨h.1.symm ▸ ha,one_pos⟩,h⟩

def pulled (f : Front) (A : Motion) := spread (mat A⁻¹) f.C
def price (A : Motion) (v : Trial) := cost (v.M * mat A)

def interval (f : Front) (A : Motion) : Band := by
  classical
  exact if f.independent then Band.point
    (density ((mat A)ᵀ * metricOfPair f.C f.K f.D f.L f.area * mat A))
  else ⟨lower (stats (f.pulled A)) (stats f.D),upper (stats (f.pulled A)) (stats f.D)⟩

theorem canonical (f : Front) (A g : Motion) :
    spread (mat (g*A)) (f.pulled A) = spread (mat g) f.C := by
  rw [pulled,spread_compose,← mat_mul,mul_inv_cancel_right]

variable {f : Front}

theorem supported_round (hf : f.valid) (hi : ¬f.independent)
    {v : Trial} (hv : f.supports v) (n : Motion)
    (hd : spread (mat n) f.C = f.D) : f.supports ⟨mat n,1⟩ := by
  obtain ⟨s,_,e⟩ := (singular_iff hf.1 hf.2.1).mp (not_ne_iff.mp hi)
  have h : (mat n).det = v.M.det := by
    have q := congrArg Matrix.det (hd.trans hv.2.2.1.symm)
    rw [Joint.determinant,Joint.determinant] at q
    have q' := mul_right_cancel₀ hf.1.det_pos.ne' q
    nlinarith [det_pos n,hv.1.1]
  refine ⟨⟨det_pos n,one_pos⟩,h.trans hv.2.1,hd,?_⟩
  change spread (mat n) f.K = f.L
  rw [← hv.2.2.2,e]
  simp only [spread,Matrix.mul_smul,Matrix.smul_mul]
  exact congrArg (s • ·) (hd.trans hv.2.2.1.symm)

theorem interval_exact (hf : f.valid) (A : Motion) (e : ℝ) :
    (∃ v, f.supports v ∧ price A v = e) ↔ (f.interval A).contains e := by
  obtain ⟨v,hv⟩ := (supported_iff f hf.1 hf.2.1).mpr hf
  by_cases hi : f.independent
  · rw [interval,if_pos hi,Band.point_iff]
    have c {x : Trial} (hx : f.supports x) :
        density ((mat A)ᵀ * metricOfPair f.C f.K f.D f.L f.area * mat A) = price A x := by
      have k := metric_of_pair hx.1.1 hf.1 hf.2.1 hi
      rw [hx.2.2.1,hx.2.2.2,hx.2.1] at k
      rw [k,price,cost,transpose_mul]
      simp only [Matrix.mul_assoc]
    exact ⟨fun ⟨_,hn,he⟩ => (c hn).trans he,fun he => ⟨v,hv,(c hv).symm.trans he⟩⟩
  · rw [interval,if_neg hi]
    have hb : (f.pulled A).PosDef := spread_pd (det_pos A⁻¹) hf.1
    let n := liftMap v.M hv.1.1
    have hd := (f.canonical A n).trans hv.2.2.1
    refine Iff.trans ?_ (oriented_range hb (det_pos (n*A)) hd e)
    constructor
    · rintro ⟨x,hx,he⟩
      let m := liftMap x.M hx.1.1
      exact ⟨mat (m*A),det_pos _,(canonical _ _ _).trans hx.2.2.1,
        by rw [mat_mul]; exact he⟩
    · rintro ⟨M,hm,hD,he⟩
      let m := liftMap M hm * A⁻¹
      have k : mat (m*A) = M := by unfold m;rw [inv_mul_cancel_right,mat_lift]
      refine ⟨⟨mat m,1⟩,supported_round hf hi hv m ?_,?_⟩
      · rwa [← f.canonical A m,k]
      · change cost (mat m * mat A) = e
        rwa [← mat_mul,k]

def passes (A : Motion) (τ : ℝ) (v : Trial) := price A v ≤ τ

/-- none requests more information. Reject inconsistent initial input before use. -/
def early (f : Front) (A : Motion) (τ : ℝ) : Option Prop :=
  if (f.interval A).hi ≤ τ then some True
  else if τ < (f.interval A).lo then some False else none

theorem early_sound (hf : f.valid) (A : Motion) (τ : ℝ) {v : Trial}
    (hv : f.supports v) {b : Prop} (hb : f.early A τ = some b) :
    b = passes A τ v := by
  have e := (interval_exact hf A (price A v)).mp ⟨v,hv,rfl⟩
  unfold early at hb
  split at hb
  · rename_i le
    have h := le_trans e.2 le
    exact (Option.some.inj hb).symm.trans (propext (iff_of_true trivial h))
  · split at hb
    · rename_i lt
      have h := not_le.mpr (lt_of_lt_of_le lt e.1)
      exact (Option.some.inj hb).symm.trans (propext (iff_of_false id h))
    · contradiction

theorem early_iff (hf : f.valid) (A : Motion) (τ : ℝ) :
    f.early A τ = none ↔
      ∃ v w, f.supports v ∧ f.supports w ∧ passes A τ v ∧ ¬passes A τ w := by
  have ord : (f.interval A).lo ≤ (f.interval A).hi := by
    obtain ⟨v,hv⟩ := (supported_iff f hf.1 hf.2.1).mpr hf
    have e := (interval_exact hf A _).mp ⟨v,hv,rfl⟩
    exact le_trans e.1 e.2
  constructor
  · intro h
    unfold early at h
    split at h
    · contradiction
    · rename_i hi
      split at h
      · contradiction
      · rename_i lo
        obtain ⟨v,hv,ev⟩ := (interval_exact hf A (f.interval A).lo).mpr ⟨le_rfl,ord⟩
        obtain ⟨w,hw,ew⟩ := (interval_exact hf A (f.interval A).hi).mpr ⟨ord,le_rfl⟩
        exact ⟨v,w,hv,hw,by rw [passes,ev];exact not_lt.mp lo,by rwa [passes,ew]⟩
  · rintro ⟨v,w,hv,hw,yes,no⟩
    cases h : f.early A τ with
    | none => rfl
    | some b =>
      have e := (early_sound hf A τ hv h).symm.trans (early_sound hf A τ hw h)
      exact (no (e ▸ yes)).elim

end Front
end DARCIV
