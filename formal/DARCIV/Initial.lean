import DARCIV.Reach

/-! Initial data acquisition. The planner sees two front snapshots,
the instrument calibration and the previously measured full reference.
No oblique samples of the target occur in these snapshots. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
namespace DARCIV

open DARC.Optics.Symmetry
namespace Acquisition

structure Device where
  before : Detector
  after : Detector
  k : SpecMeter

structure State where
  ref : Reference
  slope : Cov2
  pd : slope.PosDef
  weight : ℝ
  relief : ℝ
  ext : 0 < weight
  positive : 0 < relief

abbrev Raw := Snapshot × Snapshot

def expose (d : Detector) (k : SpecMeter) (e : Fin 3 → Exposure) (w : ℝ)
    (S : Cov3) (P : Cov2) (x : V3) : Snapshot :=
  let r := d.raw w (carry d.pose.axes S) x
  let g := reflectAt k e P
  ⟨r.centre,r.offsets,g.peak,g.pairs⟩

theorem exposed (d : Detector) (k : SpecMeter) (e : Fin 3 → Exposure) (w : ℝ)
    {S : Cov3} (hs : S.PosDef) (P : Cov2) (x : V3) :
    expose d k e w S P x = recordAt d.pitch k.step w k.fresnel (front S) P e := by
  have h := carry_pd hs (show 0 < d.pose.axes.det by rw [d.pose.oriented];norm_num)
  have eq : d.pose.footprint (carry d.pose.axes S) = front S :=
    congrArg front (local_world d.pose S)
  unfold expose Detector.raw
  rw [sample_ideal _ _ _ h,eq]
  rfl

def take (g : Device) (a : State) (v : Trial) (x y : V3) : Raw :=
  (expose g.before g.k g.k.before a.weight a.ref.S a.slope x,
    expose g.after g.k g.k.after a.weight (v.image a.ref) (roughness v.M a.relief a.slope) y)

def process (g : Device) (r : Raw) : Front :=
  let k := readPrecision g.k.step r.1.pairs
    (fun i => (g.k.before i).oblique / (g.k.before i).normal)
  ⟨readSpatial g.before.pitch r.1,k,readSpatial g.after.pitch r.2,
    heightSq r.1 r.2 • updatePrecision g.k.step k r.1.pairs r.2.pairs,
    opticalArea r.1.centre r.2.centre⟩

def generate (a : State) (v : Trial) : Front :=
  ⟨front a.ref.S,a.slope⁻¹,spread v.M (front a.ref.S),spread v.M a.slope⁻¹,v.M.det⟩

variable (g : Device) (a : State) {v : Trial} (x y : V3)

theorem recorded (hv : v.regular) :
    take g a v x y =
    (recordAt g.before.pitch g.k.step a.weight g.k.fresnel (front a.ref.S) a.slope g.k.before,
     recordAt g.after.pitch g.k.step a.weight g.k.fresnel (spread v.M (front a.ref.S))
       (roughness v.M a.relief a.slope) g.k.after) := by
  rw [take,exposed _ _ _ _ a.ref.pd,exposed _ _ _ _ (Trial.pd hv a.ref)]
  rw [Trial.image,front_advance]

theorem calibrated (hv : v.regular) :
    process g (take g a v x y) = generate a v := by
  have hc := front_pd a.ref.pd
  have hd := spread_pd hv.1 hc
  have hp := roughness_pd hv.1 a.positive a.pd
  rw [recorded g a x y hv]
  simp only [process,spatial_eq g.before.pos a.ext _ _ hc,
    spatial_eq g.after.pos a.ext _ _ hd]
  simp only [heightSq,recordAt,precision_eq g.k.step_pos a.pd,
    update_eq g.k.step_pos a.pd hp g.k.before g.k.after g.k.stable,
    height_from_signals hv.1 hc a.pd a.positive a.ext g.k.fresnel_pos,
    precision_change hv.1 a.positive,generate]
  rw [area_of_peaks hv.1 hc a.ext]

theorem support (hv : v.regular) : (generate a v).supports v := ⟨hv,rfl,rfl,rfl⟩
theorem valid (hv : v.regular) : (generate a v).valid :=
  (Front.supported_iff _ (front_pd a.ref.pd) a.pd.inv).mp ⟨v,support a hv⟩

theorem same_angle {m n : Cov2} (hm : 0 < m.det) (hn : 0 < n.det)
    (eq : spread m a.slope⁻¹ = spread n a.slope⁻¹) :
    roughness m a.relief a.slope = roughness n a.relief a.slope := by
  have e := (precision_change hm a.positive a.slope).trans
    (eq.trans (precision_change hn a.positive a.slope).symm)
  have f := (smul_right_inj (pow_ne_zero 2 a.positive.ne')).mp e
  have xpd := (roughness_pd hm a.positive a.pd).det_pos
  have ypd := (roughness_pd hn a.positive a.pd).det_pos
  rw [← nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr xpd.ne'),f,
      nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr ypd.ne')]

/-- On generated data the calibrated record loses no discriminating
information, even when every absolute reading is available. -/
theorem raw_iff (hv : v.regular) (u : Trial) :
    u.regular ∧ take g a u x y = take g a v x y ↔ (generate a v).supports u := by
  constructor
  · rintro ⟨hu,eq⟩
    rw [← calibrated g a x y hv,←eq,calibrated g a x y hu]
    exact support a hu
  · intro h
    have e : spread u.M (front a.ref.S) = spread v.M (front a.ref.S) := h.2.2.1
    have b := same_angle a h.1.1 hv.1 h.2.2.2
    exact ⟨h.1,by rw [recorded g a x y h.1,recorded g a x y hv,e,b]⟩


theorem process_valid (hv : v.regular) :
    (process g (take g a v x y)).valid ∧
    (process g (take g a v x y)).C = front a.ref.S ∧
    (process g (take g a v x y)).supports v := by
  rw [calibrated g a x y hv]
  exact ⟨valid a hv,rfl,support a hv⟩

/-- An observation-level version of the sharp sign criterion. -/
theorem sign_iff (hv : v.regular) :
    (∃ (d : Detector) (recover : Samples → Cov2),
      ∀ u, u.regular ∧ take g a u x y = take g a v x y →
        recover (d.raw a.weight (u.image a.ref) y) = u.M) ↔
      ¬ ∃ t : ℝ, 0 < t ∧ a.slope⁻¹ = t • front a.ref.S := by
  have hh : (generate a v).C = front a.ref.S := rfl
  simp only [raw_iff g a x y hv]
  rw [Sharp.signed_one_iff (valid a hv) hh a.ext y,←singular_iff (front_pd a.ref.pd) a.pd.inv]
  rfl

/-- The threshold planner requests a new view precisely if the initial
*raw* snapshots admit both answers. -/
theorem threshold_iff (hv : v.regular) (A : Motion) (τ : ℝ) :
    let f := process g (take g a v x y)
    (∃ k, Side.plan f a.ref A τ g.after = .take (Side.request f a.ref A g.after) k) ↔
      ¬ ∃ b : Prop, ∀ u, u.regular ∧ take g a u x y = take g a v x y →
        (b ↔ Front.passes A τ u) := by
  dsimp only
  rw [calibrated g a x y hv]
  simp only [raw_iff g a x y hv]
  exact Side.need_iff A τ g.after (valid a hv) rfl

end Acquisition
end DARCIV
