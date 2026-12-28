import DARCII.Shell
import DARCII.Specular

/-!
# DARC II. Signed observability of local deformation

The source covariance, physical step and two calibrated acquisition rigs
generate the readings on the forward side. The inverse side uses only
the numbers recorded by the instruments. A tag is never supplied.
-/

noncomputable section
open Matrix
namespace DARC.Optics.Signed
open DARC.Optics.Symmetry

def referenceReading (p : Pose) (i : Rig) (k : SpecMeter) (x : V3)
    (w : ℝ) (S : Cov3) (P : Cov2) : Reading :=
  ⟨i.measure p w S x, reflectAt k k.before P⟩

def currentReading (p q : Pose) (j : Rig) (k : SpecMeter) (y : V3)
    (w : ℝ) (S : Cov3) (P M : Cov2) (s h : ℝ) : Reading :=
  ⟨j.measure q w (carry (worldStep p q M s) S) y,
    reflectAt k k.after (roughness M h P)⟩

/-- Actual observations. A signed solution is unique exactly when the
reference normal has a nonzero covariance with the tangent plane.
No relation is imposed between bulk stretch s and relief stretch h. -/
theorem signed_observability (p q : Pose) (i j : Rig) (k : SpecMeter) (x y : V3)
    {S : Cov3} (hs : S.PosDef) {P M : Cov2} (hp : P.PosDef) (hm : 0 < M.det)
    {w s h : ℝ} (hw : 0 < w) (ht : 0 < s) (hh : 0 < h) :
    let r := referenceReading p i k x w S P
    let t := currentReading p q j k y w S P M s h
    ((∃! g : Motion, ∃ (b z : ℝ) (Q : Cov2), Coupled p q i j k x y r t g b z Q) ↔
      mixedColumn (localCov p S) ≠ 0) ∧
    (mixedColumn (localCov p S) ≠ 0 →
      readMotion i j r.rays t.rays = M ∧ readWorld p q i j r.rays t.rays = worldStep p q M s ∧
      readBulk i j r.rays t.rays = s ∧ readRelief r t = h ∧ (initialK k r)⁻¹ = P ∧
      Joint.fits (front (localCov p S)) (initialK k r) (front (j.covariance t.rays))
        (correctedL k r t) (readArea r t) M) := by
  let r := referenceReading p i k x w S P
  let t := currentReading p q j k y w S P M s h
  have e : Coupled p q i j k x y r t (liftMap M hm) s h P :=
    ⟨⟨ht,S,w,hs,hw,rfl,rfl⟩, hp,hh,rfl,rfl⟩
  have hr : i.covariance r.rays = localCov p S := i.recovered p hw hs x
  constructor
  · rw [coupled_unique_iff]
    constructor
    · intro ok
      exact fun b => ok.1.2.1 ((congrArg mixedColumn hr).trans b)
    · intro hb
      exact accepts_of_coupled e (by rw [hr]; exact hb)
  · intro hb
    obtain ⟨a,b,c⟩ := optical_parameters e
    obtain ⟨m,_,d⟩ := optical_reconstruction p q i j x y hs hb hm ht hw hw
    have hf := coupled_part_one e
    rw [hr,mat_lift] at hf
    exact ⟨m,d,c,b,a,hf⟩

/-- With no mixed covariance the two world covariances coincide. Even the
full angular law and arbitrary extra spatial camera placements at the same
state do not break the half-turn symmetry. -/
theorem indistinguishable (p q : Pose) {S : Cov3} (hs : S.PosDef)
    (hb : mixedColumn (localCov p S) = 0) {M : Cov2} (hm : 0 < M.det)
    (s h : ℝ) (P : Cov2) :
    carry (worldStep p q (-M) s) S = carry (worldStep p q M s) S ∧
    roughness (-M) h P = roughness M h P ∧
    ∀ (d : Pose) (w : ℝ) (y : V3) (u : Vec 2),
      d.alpha w (carry (worldStep p q (-M) s) S) y u =
      d.alpha w (carry (worldStep p q M s) S) y u := by
  have e : carry (worldStep p q (-M) s) S = carry (worldStep p q M s) S := by
    have hp : (localCov p S).PosDef := p.rotated_pd hs
    rw [world_carry,world_carry,zero_mixed_reversal hp hb]
  exact ⟨e,roughness_reversal hm h P,by intros; rw [e]⟩

end DARC.Optics.Signed
