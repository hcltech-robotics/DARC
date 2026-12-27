import DARCOptics.Identifiability

/-!
# From calibrated measurements to a common orbit and its ambiguity

The orbit uses the measured area. Its fibre contains every feasible
motion, and the pointwise strain test is made on that same fibre.
-/

noncomputable section
open Matrix MulAction
namespace DARC.Optics.Symmetry

private theorem elongated : ¬ ∃ c : ℝ, spread stretchAxis 1 = c • (1 : Cov2) := by
  rintro ⟨c,h⟩
  have h0 := congrArg (fun m : Cov2 => m 0 0) h
  have h1 := congrArg (fun m : Cov2 => m 1 1) h
  norm_num [spread, stretchAxis, mul_apply, Fin.sum_univ_two] at h0 h1
  linarith

private def stretch : Motion := liftMap stretchAxis (by rw [stretchAxis_det]; norm_num)

/-- The kernel of the action on all pairs consists of the two signs.
Additional symmetries of a particular pair need not belong to the kernel. -/
theorem fixes_all_iff (q : Motion) :
    (∀ X : Forms, q • X = X) ↔ q = 1 ∨ q = halfTurn := by
  constructor
  · intro h
    let X : Forms := ⟨1, spread stretchAxis 1, PosDef.one,
      spread_pd (det_pos stretch) PosDef.one⟩
    have hi : ¬Proportional X := fun ⟨c,_,hc⟩ => elongated ⟨c,hc⟩
    exact (independent_stabiliser hi q).mp (mem_stabilizer_iff.mpr (h X))
  · rintro (rfl|rfl) X
    · exact one_smul _ _
    · exact halfTurn_fixes X

/-- Every reference admits an elongated target. This converts the
pointwise strain test into the sharp uniform one. -/
theorem uniform_strain_iff (X : Forms) :
    (∀ g : Motion, Determined X g strain) ↔ ¬Proportional X := by
  constructor
  · intro h hp
    let A := whiteningFrame X
    let g := stretch * A⁻¹
    obtain ⟨c,_,he⟩ := ((strain_iff X g).mp (h g)).resolve_left (not_not.mpr hp)
    have hm : mat g * mat A = stretchAxis := by
      rw [← mat_mul]
      simpa only [g, inv_mul_cancel_right] using (show mat stretch = stretchAxis from rfl)
    change spread (mat g) X.C = c • (1 : Cov2) at he
    rw [← frame_covariance X, spread_compose, hm] at he
    exact elongated ⟨c,he⟩
  · exact fun hi g => (strain_iff X g).mpr (Or.inl hi)

/-- The input consists of the two calibrated forms in each state and
the measured area ratio. No candidate deformation is an input. -/
theorem correspondence (X Y : Forms) (a : ℝ) :
    (0 < a ∧ Joint.checks X.C X.K Y.C Y.K a) ↔
      ∃ g : Motion, g • AreaReading.mk X 1 = AreaReading.mk Y a ∧
        {n : Motion | Joint.fits X.C X.K Y.C Y.K a (mat n)} =
          (fun q : Motion => g*q) '' (stabilizer Motion X : Set Motion) ∧
        (¬Proportional X → ∀ q : Motion, q ∈ stabilizer Motion X ↔ q = 1 ∨ q = halfTurn) ∧
        (Proportional X → stabilizer Motion X =
          rotations.map (MulAut.conj (whiteningFrame X)).toMonoidHom) ∧
        ((∀ n : Motion, Joint.fits X.C X.K Y.C Y.K a (mat n) → strain n = strain g) ↔
          ¬Proportional X ∨ Circular Y) := by
  rw [← orbit_iff_checks]
  constructor
  · rintro ⟨g,hg⟩
    have fit := (fits_iff_action g X Y a).mpr hg
    have eq := (action_eq_iff g X Y).mpr fit.2
    have setEq := measured_fibre (g := g) (X := X) (Y := Y) fit
    refine ⟨g,hg,setEq,independent_stabiliser,proportional_stabiliser,?_⟩
    have transport (n : Motion) :
        Joint.fits X.C X.K Y.C Y.K a (mat n) ↔ n • X = g • X := by
      change n ∈ {m : Motion | Joint.fits X.C X.K Y.C Y.K a (mat m)} ↔ _
      rw [setEq, ← fibre_coset eq, Set.mem_setOf_eq, eq]
    simp only [transport]
    exact (strain_iff X g).trans (by rw [eq])
  · rintro ⟨g,hg,_⟩
    exact ⟨g,hg⟩

/-- An actual normal-tracking scan supplies the two observed channels.
The proof uses the physical measurement equations. No independence,
area or height estimate is assumed for the inverse calculation. -/
theorem observed_orbit (q : Splat) {d r w f : ℝ} (hd : 0 < d) (hr : 0 < r)
    (hw : 0 < w) (hf : 0 < f) {P : Cov2} (hp : P.PosDef) {F : ShellGradient}
    (hg : Regular F) {s h : ℝ} (hs : 0 < s) (hh : 0 < h) (e b : Fin 3 → Exposure)
    (hfr : ∀ i, (b i).normal / (b i).oblique = (e i).normal / (e i).oblique) :
    let x := recordAt d r w f q.tangent P e
    let y := observeAt q d r w f P b F s h
    let K := readPrecision r x.pairs (fun i => (e i).oblique / (e i).normal)
    let L := heightSq x y • updatePrecision r K x.pairs y.pairs
    let a := opticalArea x.centre y.centre
    let X : Forms := ⟨q.tangent, P⁻¹, q.tangent_pd, hp.inv⟩
    ∃ Y : Forms, readSpatial d x = X.C ∧ K = X.K ∧
      readSpatial d y = Y.C ∧ L = Y.K ∧ a = area F ∧ heightSq x y = h^2 ∧
      AreaReading.mk Y a ∈ orbit Motion (AreaReading.mk X 1) ∧
      Joint.fits X.C X.K Y.C Y.K a (planar F) := by
  have hm : 0 < (planar F).det := (planar_det hg).symm ▸ area_pos hg
  let g := liftMap (planar F) hm
  let X : Forms := ⟨q.tangent, P⁻¹, q.tangent_pd, hp.inv⟩
  obtain ⟨ha,hz,hc,hk⟩ := scan_action hd hr hw hf q.tangent_pd hp g hh e b hfr
  dsimp only
  rw [observeAt_eq q d r w f P b hg hs h]
  have he : readPrecision r (recordAt d r w f q.tangent P e).pairs
      (fun i => (e i).oblique / (e i).normal) = P⁻¹ := precision_eq hr hp e
  rw [he]
  refine ⟨g • X, spatial_eq hd hw r f q.tangent_pd P e, rfl, hc, hk,
    ha.trans (planar_det hg), hz, ?_, ⟨ha.symm, rfl, rfl⟩⟩
  exact ⟨g, (fits_iff_action g X (g • X) _).mp ⟨ha.symm,rfl,rfl⟩⟩

/-- The same representation acts on the footprint of a full spatial
covariance and on the corrected precision for a relative shell update. -/
theorem shell_action {F H : ShellGradient} (hf : Regular F) (hg : Regular H)
    (ν : ℝ) (S : VolumeGradient) (o p : V3) (P : Cov2) {h : ℝ} (hh : 0 < h) :
    let M := tangentStep F H
    let C := (facing hf o).footprint S
    let D := (facing hg p).footprint (carry (shellMap F H ν) S)
    let L := h^2 • (roughness M h P)⁻¹
    Joint.fits C P⁻¹ D L (area H / area F) M := by
  exact ⟨tangent_step_det hf hg,(tracked_footprint hf hg ν S o p).symm,
    (precision_change (tangent_step_pos hf hg) hh P).symm⟩

end DARC.Optics.Symmetry
