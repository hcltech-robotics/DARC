import DARCOptics.Compatibility
import DARCOptics.Forward
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.Hom

/-!
# Equivariance of calibrated spatial and angular data

Local tangent maps act by simultaneous congruence. A physical step also
changes microscopic height, independently of the area change. Retaining
that height in the state makes the correction of angular precision an
equivariant map for the projection from physical steps to tangent maps.
-/

noncomputable section
open Matrix
namespace DARC.Optics.Symmetry

abbrev Motion := ↥(Matrix.GLPos (Fin 2) ℝ)
abbrev Scale := ↥(Units.posSubgroup ℝ)
abbrev Step := Motion × Scale

def mat (g : Motion) : Cov2 := g.val.val
def factor (u : Scale) : ℝ := u.val.val

theorem det_pos (g : Motion) : 0 < (mat g).det := g.property

theorem factor_pos (u : Scale) : 0 < factor u := u.property

def liftMap (M : Cov2) (h : 0 < M.det) : Motion :=
  ⟨GeneralLinearGroup.mkOfDetNeZero M h.ne', h⟩

def liftScale (h : ℝ) (hp : 0 < h) : Scale := ⟨Units.mk0 h hp.ne', hp⟩

theorem mat_lift (M : Cov2) (h : 0 < M.det) : mat (liftMap M h) = M := rfl

theorem mat_injective : Function.Injective mat :=
  fun _ _ h => Subtype.ext (Units.ext h)

theorem mat_one : mat 1 = 1 := rfl

theorem mat_mul (g h : Motion) : mat (g * h) = mat g * mat h := rfl

theorem mat_inv (g : Motion) : mat g⁻¹ = (mat g)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [← mat_mul, mul_inv_cancel, mat_one]

/-- Positions use covariance. The angular channel uses corrected precision. -/
structure Forms where
  C : Cov2
  K : Cov2
  spatial : C.PosDef
  angular : K.PosDef

theorem forms_ext {X Y : Forms} (hc : X.C = Y.C) (hk : X.K = Y.K) : X = Y := by
  cases X
  cases Y
  congr

def move (g : Motion) (X : Forms) : Forms :=
  ⟨spread (mat g) X.C, spread (mat g) X.K,
    spread_pd (det_pos g) X.spatial, spread_pd (det_pos g) X.angular⟩

instance formsAction : MulAction Motion Forms where
  smul := move
  one_smul X := by
    change move 1 X = X
    apply forms_ext <;> simp [move, mat_one, spread]
  mul_smul g h X := by
    change move (g*h) X = move g (move h X)
    apply forms_ext <;> simp only [move, mat_mul, spread_compose]

theorem congruence (g : Motion) (X : Forms) :
    (g • X).C = mat g * X.C * (mat g)ᵀ ∧
    (g • X).K = mat g * X.K * (mat g)ᵀ := ⟨rfl, rfl⟩

theorem action_eq_iff (g : Motion) (X Y : Forms) :
    g • X = Y ↔ spread (mat g) X.C = Y.C ∧ spread (mat g) X.K = Y.K :=
  ⟨fun h => ⟨congrArg Forms.C h, congrArg Forms.K h⟩, fun h => forms_ext h.1 h.2⟩

/-- P is the uncorrected slope covariance. z is the accumulated relief
height relative to a fixed calibration state. -/
structure Surface where
  C : Cov2
  P : Cov2
  z : ℝ
  spatial : C.PosDef
  slopes : P.PosDef
  height : 0 < z

theorem surface_ext {X Y : Surface} (hc : X.C = Y.C) (hp : X.P = Y.P) (hz : X.z = Y.z) :
    X = Y := by
  cases X
  cases Y
  congr

def advance (u : Step) (s : Surface) : Surface :=
  ⟨spread (mat u.1) s.C, roughness (mat u.1) (factor u.2) s.P, factor u.2 * s.z,
    spread_pd (det_pos u.1) s.spatial,
    roughness_pd (det_pos u.1) (factor_pos u.2) s.slopes, mul_pos (factor_pos u.2) s.height⟩

instance surfaceAction : MulAction Step Surface where
  smul := advance
  one_smul s := by
    change advance 1 s = s
    have hh : factor 1 = 1 := rfl
    apply surface_ext <;> simp [advance, mat_one, hh, roughness, slopeMap, spread]
  mul_smul u v s := by
    change advance (u*v) s = advance u (advance v s)
    apply surface_ext
    · exact (spread_compose (mat u.1) (mat v.1) s.C).symm
    · exact (roughness_compose (mat u.1) (mat v.1) (factor u.2) (factor v.2) s.P).symm
    · exact mul_assoc (factor u.2) (factor v.2) s.z

def calibrate (s : Surface) : Forms :=
  ⟨s.C, s.z^2 • s.P⁻¹, s.spatial, s.slopes.inv.smul (pow_pos s.height 2)⟩

/-- The height factor cancels in the corrected angular form, including
when the incoming state has already undergone other height changes. -/
theorem calibration_equivariant (u : Step) (s : Surface) :
    calibrate (u • s) = u.1 • calibrate s := by
  apply forms_ext
  · rfl
  · change (factor u.2 * s.z)^2 • (roughness (mat u.1) (factor u.2) s.P)⁻¹ =
      spread (mat u.1) (s.z^2 • s.P⁻¹)
    rw [mul_pow, mul_comm, ← smul_smul, precision_change (det_pos u.1) (factor_pos u.2),
      spread, spread, Matrix.mul_smul, Matrix.smul_mul]

def calibration : MulActionHom (Prod.fst : Step → Motion) Surface Forms :=
  ⟨calibrate, calibration_equivariant⟩

/-- Recover both channels and the area from the existing calibrated scans.
No independence between the two reference forms is required. -/
theorem scan_action {d r w f : ℝ} (hd : 0 < d) (hr : 0 < r) (hw : 0 < w)
    (hf : 0 < f) {C P : Cov2} (hc : C.PosDef) (hp : P.PosDef)
    (g : Motion) {h : ℝ} (hh : 0 < h) (e b : Fin 3 → Exposure)
    (hfr : ∀ i, (b i).normal / (b i).oblique = (e i).normal / (e i).oblique) :
    let X : Forms := ⟨C, P⁻¹, hc, hp.inv⟩
    let x := recordAt d r w f C P e
    let y := recordAt d r w f (spread (mat g) C) (roughness (mat g) h P) b
    opticalArea x.centre y.centre = (mat g).det ∧ heightSq x y = h^2 ∧
      readSpatial d y = (g • X).C ∧
      heightSq x y • updatePrecision r X.K x.pairs y.pairs = (g • X).K := by
  have hm := det_pos g
  have hh' := height_from_signals hm hc hp hh hw hf
  refine ⟨area_of_peaks hm hc hw, hh', spatial_eq hd hw r f (spread_pd hm hc) _ _, ?_⟩
  change heightSq _ _ • updatePrecision r P⁻¹ _ _ = spread (mat g) P⁻¹
  simp only [heightSq, recordAt, update_eq hr hp (roughness_pd hm hh hp) e b hfr]
  rw [hh', precision_change hm hh]

end DARC.Optics.Symmetry
