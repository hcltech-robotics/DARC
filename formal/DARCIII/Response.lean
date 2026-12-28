import DARCIII.Evidence

/-!
# Auditing a proposed optical response, including ambiguous motion

A candidate supplies the two spatial and slope covariances, the conserved
weight and two stretches. Its optical predictions are tested against all
raw samples. The test eliminates hidden parameters without assuming that
the recovered tangent motion is unique.
-/

noncomputable section
open Matrix
namespace DARC.Optimisation
open Optics Optics.Signed Optics.Symmetry

/-- Spatial covariances are in the corresponding local observer frames.
The slope covariances are not precisions. -/
@[ext] structure Response where
  w : ℝ
  s : ℝ
  h : ℝ
  S : Cov3
  T : Cov3
  P : Cov2
  Q : Cov2

namespace Evidence

variable (d : Evidence)

def readout : Response :=
  ⟨d.i.weight d.r.rays, readBulk d.i d.j d.r.rays d.t.rays, readRelief d.r d.t,
    d.i.covariance d.r.rays, d.j.covariance d.t.rays, d.K⁻¹, (finalK d.k d.t)⁻¹⟩

/-- Forward specification for a claimed pair. -/
structure Predicts (d : Evidence) (g : Motion) (c : Response) : Prop where
  weight : 0 < c.w
  bulk : 0 < c.s
  relief : 0 < c.h
  spatial : c.S.PosDef
  angular : c.P.PosDef
  carry : advanceCov (mat g) c.s c.S = c.T
  slopes : roughness (mat g) c.h c.P = c.Q
  rays₀ : d.i.project c.w c.S = d.r.rays
  rays₁ : d.j.project c.w c.T = d.t.rays
  glints₀ : d.r.glints = reflectAt d.k d.k.before c.P
  glints₁ : d.t.glints = reflectAt d.k d.k.after c.Q

/-- Candidate test, in the measured frames. It checks this map rather
than the existence of some map. No unobserved state is quantified over. -/
def checks (g : Motion) (c : Response) : Prop :=
  Validated d.i d.j d.k d.r d.t ∧ Joint.fits d.C d.K d.D d.L d.a (mat g) ∧
  mat g *ᵥ tag d.i d.r = tag d.j d.t ∧ c = d.readout

variable {d} {g : Motion} {c : Response}

private theorem angular_after {s h : ℝ} {P : Cov2}
    (e : Coupled d.p d.q d.i d.j d.k d.x d.y d.r d.t g s h P) :
    (finalK d.k d.t)⁻¹ = roughness (mat g) h P := by
  have hp := roughness_pd (det_pos g) e.2.2.1 e.2.1
  rw [finalK,e.2.2.2.2]
  have hk := precision_eq d.k.step_pos hp d.k.after
  exact (congrArg (fun B : Cov2 => B⁻¹) hk).trans
    (nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne'))

theorem predicts_readout (hg : d.fits g) : d.Predicts g d.readout := by
  obtain ⟨s,h,P,e⟩ := hg
  obtain ⟨⟨hr,ht,hw⟩,hs,he⟩ := (explains_iff _ _ _ _ _ _ _ _ _ _).mp e.1
  obtain ⟨hp,hh,hs'⟩ := optical_parameters e
  have hq := angular_after (d := d) e
  rw [readout,K,hp,hh,hs',hq]
  exact ⟨hr.2.1,hs,e.2.2.1,hr.1,e.2.1,he,rfl,hr.2.2,
    by dsimp only; rw [hw]; exact ht.2.2,e.2.2.2.1,e.2.2.2.2⟩

theorem predicts_iff (d : Evidence) (g : Motion) (c : Response) :
    d.Predicts g c ↔ d.fits g ∧ c = d.readout := by
  refine ⟨fun hc => ?_, fun ⟨h,e⟩ => e.symm ▸ predicts_readout h⟩
  have ht : c.T.PosDef := hc.carry ▸ advance_pd (det_pos g) hc.bulk hc.spatial
  obtain ⟨hs,hw⟩ := d.i.project_left_inverse hc.weight hc.spatial
  obtain ⟨ht',hw'⟩ := d.j.project_left_inverse hc.weight ht
  rw [hc.rays₀] at hs hw
  rw [hc.rays₁] at ht' hw'
  have v : ValidPair d.i d.j d.r.rays d.t.rays := by
    refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,hw.trans hw'.symm⟩
    · rw [hs]; exact hc.spatial
    · rw [hw]; exact hc.weight
    · rw [hw,hs]; exact hc.rays₀
    · rwa [ht']
    · rw [hw']; exact hc.weight
    · rw [hw',ht']; exact hc.rays₁
  have e : Coupled d.p d.q d.i d.j d.k d.x d.y d.r d.t g c.s c.h c.P := by
    refine ⟨(explains_iff _ _ _ _ _ _ _ _ _ _).mpr ⟨v,hc.bulk,?_⟩,hc.angular,hc.relief,
      hc.glints₀,?_⟩
    · rw [hs,ht']; exact hc.carry
    · rw [hc.slopes]; exact hc.glints₁
  obtain ⟨hp,hh,hb⟩ := optical_parameters e
  exact ⟨⟨c.s,c.h,c.P,e⟩,Response.ext hw.symm hb.symm hh.symm hs.symm ht'.symm hp.symm
    (hc.slopes.symm.trans (angular_after (d := d) e).symm)⟩

/-- Necessary and sufficient, on arbitrary records. The fitted optical
parameters coincide on the whole motion fibre. -/
theorem checks_iff (d : Evidence) (g : Motion) (c : Response) :
    d.checks g c ↔ d.Predicts g c := by
  rw [predicts_iff]
  constructor
  · rintro ⟨v,hf,hu,he⟩
    refine ⟨(v.fits_iff d.p d.q d.x d.y g).mpr ⟨?_,hu⟩,he⟩
    rw [v.target_eq]
    exact hf
  · rintro ⟨hg,he⟩
    have v := validated hg
    exact ⟨v,projected hg,((v.fits_iff d.p d.q d.x d.y g).mp hg).2,he⟩

theorem unique_response_iff (d : Evidence) :
    (∃! c, ∃ g, d.Predicts g c) ↔ d.valid := by
  constructor
  · rintro ⟨c,⟨g,h⟩,_⟩
    exact d.exists_iff.mp ⟨g,((d.predicts_iff g c).mp h).1⟩
  · intro hv
    obtain ⟨g,hg⟩ := d.exists_iff.mpr hv
    refine ⟨d.readout,⟨g,predicts_readout hg⟩,?_⟩
    rintro c ⟨n,hn⟩
    exact ((d.predicts_iff n c).mp hn).2

end Evidence
end DARC.Optimisation
