import DARCIV.Demonstration

/-! Exact scalar readout for the worked example. This also proves that
the endpoint exception in the strict-tilt theorem can occur. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
namespace DARCIV

open DARC.Optics.Symmetry
namespace Example

def family (x y : ℝ) : Cov2 := !![2*x,-2*y;y,x]

theorem allowed_iff (M : Cov2) :
    forms.fits M ↔ ∃ x y : ℝ, x^2+y^2 = 1 ∧ M = family x y := by
  constructor
  · intro h
    have d : M.det = 2 := h.1
    have eq : spread M 1 = !![4,0;0,1] := h.2.1
    have a := congrArg (fun B : Cov2 => B 0 0) eq
    have b := congrArg (fun B : Cov2 => B 1 1) eq
    simp [spread,mul_apply,Fin.sum_univ_two] at a b
    rw [det_fin_two] at d
    have norm : (M 0 0 - 2*M 1 1)^2 + (M 0 1 + 2*M 1 0)^2 = 0 := by
      linear_combination a + 4*b - 4*d
    have z : M 0 0 = 2*M 1 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg (M 0 1 + 2*M 1 0)]))
    have t : M 0 1 = -2*M 1 0 := by nlinarith [sq_nonneg (M 0 0 - 2*M 1 1)]
    refine ⟨M 1 1,M 1 0,by nlinarith,?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · exact z
    · exact t
    · rfl
    · rfl
  · rintro ⟨x,y,e,rfl⟩
    have q : spread (family x y) 1 = !![4,0;0,1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [family,spread,mul_apply,Fin.sum_univ_two] <;>
        nlinarith
    exact ⟨by change (family x y).det = 2;simp [family,det_fin_two];nlinarith,q,q⟩

theorem all_angles (θ : ℝ) : forms.fits (family (cos θ) (sin θ)) :=
  (allowed_iff _).mpr ⟨_,_,by linarith [Real.sin_sq_add_cos_sq θ],rfl⟩

theorem curve {x y : ℝ} (h : x^2+y^2 = 1) :
    cost (family x y * mat material) = (1+(9/4)*y^2)^2-1 := by
  have e : (family x y * mat material).det = 1 := by
    rw [material,mat_lift,det_mul]
    norm_num [family,Blind.reference,det_fin_two]
    nlinarith
  have t : Side.gramTrace (family x y * mat material) = 2+(9/4)*y^2 := by
    rw [material,mat_lift]
    norm_num [Side.gramTrace,trace_fin_two,family,Blind.reference,mul_apply,Fin.sum_univ_two]
    nlinarith
  unfold Side.gramTrace at t
  rw [cost,density,t,det_mul,det_transpose,e]
  ring

def diagonal : Axis := ⟨-(√2/2),√2/2,by nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]⟩

theorem component {x y : ℝ} :
    Oblique.Y diagonal src (family x y) = (√2/2)*(3*y/4) := by
  have h : mixedColumn src.S = ![3/20,3/10] := by ext i;fin_cases i <;> rfl
  rw [Oblique.Y,h]
  simp [diagonal,Axis.component,family]
  ring

/-- Matrix indices here are zero-based. -/
theorem diagonal_energy {v : Trial} (hv : forms.supports v) :
    let F := (Side.lateral diagonal).footprint (v.image src)
    Front.price material v = (1+8*F 0 1^2/F 1 1)^2-1 := by
  obtain ⟨x,y,h,e⟩ := (allowed_iff _).mp hv.2
  have a : diagonal.component (mixedColumn (v.image src)) = v.s*((√2/2)*(3*y/4)) := by
    rw [Trial.image,mixed_advance,e,←component]
    simp [Oblique.Y,Axis.component]
    ring
  have b : normalVar (v.image src) = v.s^2 := by
    rw [Trial.image,normal_advance,show normalVar src.S = 1 by rfl,mul_one]
  have c : 8*(v.s*((√2/2)*(3*y/4)))^2/v.s^2 = 9/4*y^2 := by
    apply (div_eq_iff (pow_ne_zero 2 hv.1.2.ne')).mpr
    linear_combination 9/8*v.s^2*y^2 * (Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ)))
  dsimp only
  rw [(Side.entries _ _).1,(Side.entries _ _).2,a,b,c,Front.price,e,curve h]

theorem zero_level (a : Tilt) : Oblique.solves diagonal a src forms (Oblique.pass material 0) := by
  rw [Oblique.iff_flat diagonal a _ valid proportional initial.symm (Oblique.even_pass _ _)]
  have fail (M : Cov2) (hm : forms.fits M) (hn : Oblique.Y diagonal src M ≠ 0) :
      ¬ Oblique.pass material 0 M := by
    obtain ⟨x,y,h,rfl⟩ := (allowed_iff _).mp hm
    have hy : y ≠ 0 := by intro e;rw [component,e] at hn;simp at hn
    rw [Oblique.pass,curve h]
    nlinarith [sq_pos_of_ne_zero hy,sq_nonneg (y^2)]
  exact fun M N h g m n => propext (iff_of_false (fail M h m) (fail N g n))

end Example
end DARCIV
