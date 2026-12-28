import DARCIVContinuum.Separation

/-! One common frontal projection and the exact null space of another
orthographic projection. Work in the registered frame of the first detector. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
open scoped Classical
namespace DARCIV
namespace Continuum

namespace Geometry

def relative (p d : Pose) : Pose where
  axes := p.axesᵀ * d.axes
  origin := 0
  ortho := by
    rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,
        ← Matrix.mul_assoc p.axes,Matrix.mul_eq_one_comm.mp p.ortho,Matrix.one_mul,d.ortho]
  oriented := by rw [det_mul,det_transpose,p.oriented,d.oriented,one_mul]

theorem relative_view (p d : Pose) (T : Cov3) :
    d.footprint (carry p.axes T) = (relative p d).footprint T := by
  simp only [Pose.footprint,carry,relative,transpose_mul,transpose_transpose,Matrix.mul_assoc]

def normal : V3 := ![0,0,1]
def sight (d : Pose) : V3 := d.axes *ᵥ normal
def shadow (d : Pose) (x : V3) : Vec 2 := fun i => (d.axesᵀ *ᵥ x) (axes 0 i)
def obliqueToFront (d : Pose) := shadow d normal ≠ 0
def transverse (d e : Pose) := shadow e (sight d) ≠ 0

theorem shadow_smul (d : Pose) (k : ℝ) (z : V3) :
    shadow d (k • z) = k • shadow d z := by
  ext i
  simp only [shadow,Matrix.mulVec_smul,Pi.smul_apply]

theorem kernel_iff (d : Pose) (z : V3) :
    shadow d z = 0 ↔ ∃ t : ℝ, z = t • sight d := by
  constructor
  · intro h
    let t := (d.axesᵀ *ᵥ z) 2
    have e : d.axesᵀ *ᵥ z = t • normal := by
      ext i
      fin_cases i
      · simpa [normal] using (show (d.axesᵀ *ᵥ z) 0 = 0 from congrFun h 0)
      · simpa [normal] using (show (d.axesᵀ *ᵥ z) 1 = 0 from congrFun h 1)
      · simp [normal,t]
    refine ⟨t,?_⟩
    have f := congrArg (fun v : V3 => d.axes *ᵥ v) e
    simpa only [Matrix.mulVec_mulVec,Matrix.mul_eq_one_comm.mp d.ortho,Matrix.one_mulVec,
      Matrix.mulVec_smul,sight] using f
  · rintro ⟨t,rfl⟩
    rw [shadow_smul]
    have z : shadow d (sight d) = 0 := by
      ext i
      simp only [shadow,sight,Matrix.mulVec_mulVec,d.ortho,Matrix.one_mulVec]
      fin_cases i <;> rfl
    rw [z,smul_zero]

theorem distinct_lines (d e : Pose) :
    transverse d e ↔ ¬ ∃ k : ℝ, sight d = k • sight e :=
  not_congr (kernel_iff e (sight d))

theorem distinct_front (d : Pose) :
    obliqueToFront d ↔ ¬ ∃ k : ℝ, normal = k • sight d :=
  not_congr (kernel_iff d normal)

theorem line_rule {d : Pose} {z : V3} (nz : z ≠ 0) (m : shadow d z = 0) (e : Pose) :
    shadow e z = 0 ↔ ¬transverse d e := by
  obtain ⟨k,rfl⟩ := (kernel_iff d z).mp m
  have kn : k ≠ 0 := by intro eq; rw [eq,zero_smul] at nz; exact nz rfl
  rw [shadow_smul,smul_eq_zero,or_iff_right kn,transverse,not_not]

/-- Half the normal-variance difference belongs in the final coordinate. -/
def residual (b c : Vec 2) (u v : ℝ) : V3 :=
  ![b 0-c 0,b 1-c 1,(u-v)/2]

def delta (S T : Cov3) :=
  residual (mixedColumn S) (mixedColumn T) (normalVar S) (normalVar T)

theorem delta_zero {S T : Cov3} (hs : S.PosDef) (ht : T.PosDef)
    (same : front S = front T) : delta S T = 0 ↔ S = T := by
  constructor
  · intro h
    have b : mixedColumn S = mixedColumn T := by
      ext i
      fin_cases i
      · exact sub_eq_zero.mp (congrFun h 0)
      · exact sub_eq_zero.mp (congrFun h 1)
    have u : normalVar S = normalVar T :=
      sub_eq_zero.mp ((div_eq_zero_iff.mp (show (normalVar S-normalVar T)/2 = 0 from
        congrFun h 2)).resolve_right (by norm_num))
    exact (reassemble hs).symm.trans (by rw [same,b,u,reassemble ht])
  · rintro rfl
    ext i
    fin_cases i <;> simp [delta,residual]

theorem entry (d : Pose) (D : Cov2) (b c : Vec 2) (u v : ℝ) (i j : Fin 2) :
    d.footprint (assemble D b u) i j - d.footprint (assemble D c v) i j =
    shadow d (residual b c u v) i * shadow d normal j +
      shadow d normal i * shadow d (residual b c u v) j := by
  simp only [Pose.footprint,views,submatrix_apply,shadow,Matrix.mulVec,dotProduct,
    mul_apply,Fin.sum_univ_succ,transpose_apply]
  simp [assemble,residual,normal]
  ring

theorem dyad_iff (a b : Vec 2) :
    (∀ i j, b i * a j + a i * b j = 0) ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    right
    obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! hc
      exact ha (funext hc)
    have z : b i = 0 := by
      apply (mul_eq_zero.mp (show b i * a i = 0 by nlinarith [h i i])).resolve_right hi
    ext j
    have e := h i j
    rw [z,zero_mul,zero_add] at e
    exact (mul_eq_zero.mp e).resolve_left hi
  · rintro (rfl | rfl) <;> simp

theorem footprint_iff {S T : Cov3} (hs : S.PosDef) (ht : T.PosDef)
    (same : front S = front T) (d : Pose) :
    d.footprint S = d.footprint T ↔
      shadow d normal = 0 ∨ shadow d (delta S T) = 0 := by
  rw [← dyad_iff]
  have en (i j : Fin 2) :
      d.footprint S i j - d.footprint T i j =
        shadow d (delta S T) i * shadow d normal j +
          shadow d normal i * shadow d (delta S T) j := by
    have h := entry d (front S) (mixedColumn S) (mixedColumn T)
      (normalVar S) (normalVar T) i j
    rw [reassemble hs,same,reassemble ht] at h
    exact h
  constructor
  · intro eq i j
    rw [← en,eq,sub_self]
  · intro h
    ext i j
    exact sub_eq_zero.mp ((en i j).trans (h i j))

end Geometry

namespace Geometry

theorem remaining_line {S T : Cov3} (hs : S.PosDef) (ht : T.PosDef)
    (same : front S = front T) (ne : S ≠ T) {d : Pose} (nd : obliqueToFront d)
    (hd : d.footprint S = d.footprint T) (e : Pose) :
    e.footprint S ≠ e.footprint T ↔ obliqueToFront e ∧ transverse d e := by
  have nz : delta S T ≠ 0 := mt (delta_zero hs ht same).mp ne
  have z := ((footprint_iff hs ht same d).mp hd).resolve_left nd
  rw [Ne,footprint_iff hs ht same e,line_rule nz z e,not_or,not_not]
  rfl

theorem two_planes {S T : Cov3} (hs : S.PosDef) (ht : T.PosDef)
    (same : front S = front T) {d e : Pose}
    (nd : obliqueToFront d) (ne : obliqueToFront e) (dif : transverse d e)
    (hd : d.footprint S = d.footprint T) (he : e.footprint S = e.footprint T) :
    S = T := by
  by_contra h
  exact (remaining_line hs ht same h nd hd e).mpr ⟨ne,dif⟩ he

/-- Calibrated orthographic views in arbitrary world frames. The test is
on three distinct unoriented lines, without a prescribed angle of tilt. -/
theorem three_views {S T : Cov3} (hs : S.PosDef) (ht : T.PosDef)
    {p d e : Pose} (nd : obliqueToFront (relative p d))
    (ne : obliqueToFront (relative p e)) (dif : transverse (relative p d) (relative p e))
    (hp : p.footprint S = p.footprint T) (hd : d.footprint S = d.footprint T)
    (he : e.footprint S = e.footprint T) : S = T := by
  have aux (a : Pose) (h : a.footprint S = a.footprint T) :
      (relative p a).footprint (localCov p S) = (relative p a).footprint (localCov p T) := by
    rw [← relative_view,← relative_view,world_local,world_local]
    exact h
  have eq : localCov p S = localCov p T :=
    two_planes (p.rotated_pd hs) (p.rotated_pd ht) hp nd ne dif (aux d hd) (aux e he)
  exact (world_local p S).symm.trans
    ((congrArg (carry p.axes) eq).trans (world_local p T))

theorem rays_to_view (d : Detector) {S T : Cov3} (hs : S.PosDef) (ht : T.PosDef)
    {w w' : ℝ} (hw : 0 < w) (hw' : 0 < w') {x y : V3}
    (h : d.raw w S x = d.raw w' T y) : d.pose.footprint S = d.pose.footprint T :=
  (d.exact hs hw x).symm.trans ((congrArg d.read h).trans (d.exact ht hw' y))

/-- The four registered opacity samples in each of three views suffice.
Even the two compared extinction weights need not be known or equal. -/
theorem three_scans {S T : Cov3} (hs : S.PosDef) (ht : T.PosDef)
    {p d e : Detector} (nd : obliqueToFront (relative p.pose d.pose))
    (ne : obliqueToFront (relative p.pose e.pose))
    (dif : transverse (relative p.pose d.pose) (relative p.pose e.pose))
    {w w' : ℝ} (hw : 0 < w) (hw' : 0 < w') {x y : V3}
    (hp : p.raw w S x = p.raw w' T y) (hd : d.raw w S x = d.raw w' T y)
    (he : e.raw w S x = e.raw w' T y) : S = T :=
  three_views hs ht nd ne dif (rays_to_view p hs ht hw hw' hp)
    (rays_to_view d hs ht hw hw' hd) (rays_to_view e hs ht hw hw' he)

end Geometry

end Continuum
end DARCIV
