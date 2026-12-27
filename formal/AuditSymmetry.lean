import DARCOptics

/-! Standalone inspection of the public API and its transitive assumptions. -/
open DARC.Optics DARC.Optics.Symmetry Matrix MulAction

#print DARC.Optics.Symmetry.Motion
#print DARC.Optics.Symmetry.Forms
#print DARC.Optics.Symmetry.Surface
#print DARC.Optics.Symmetry.advance
#print DARC.Optics.Symmetry.calibrate
#print DARC.Optics.Symmetry.move
#print DARC.Optics.Symmetry.AreaReading
#print DARC.Optics.Symmetry.readingAction
#print DARC.Optics.Symmetry.signature
#print DARC.Optics.Symmetry.Proportional
#print DARC.Optics.Symmetry.Circular
#print DARC.Optics.Symmetry.Determined
#print DARC.Optics.Symmetry.strain
#print DARC.Optics.Joint.checks
#print DARC.Optics.Joint.fits
#synth MulAction Motion Forms
#synth MulAction Step Surface
#synth MulAction Motion AreaReading
#check @DARC.Optics.Symmetry.calibration
#print axioms DARC.Optics.Symmetry.calibration
#check @DARC.Optics.Symmetry.calibration_equivariant
#print axioms DARC.Optics.Symmetry.calibration_equivariant
#check @DARC.Optics.Symmetry.scan_action
#print axioms DARC.Optics.Symmetry.scan_action
#check @DARC.Optics.Symmetry.orbit_iff_checks
#print axioms DARC.Optics.Symmetry.orbit_iff_checks
#check @DARC.Optics.Symmetry.orbit_iff_signature
#print axioms DARC.Optics.Symmetry.orbit_iff_signature
#check @DARC.Optics.Symmetry.measured_fibre
#print axioms DARC.Optics.Symmetry.measured_fibre
#check @DARC.Optics.Symmetry.mem_rotations
#print axioms DARC.Optics.Symmetry.mem_rotations
#check @DARC.Optics.Symmetry.independent_stabiliser
#print axioms DARC.Optics.Symmetry.independent_stabiliser
#check @DARC.Optics.Symmetry.proportional_stabiliser
#print axioms DARC.Optics.Symmetry.proportional_stabiliser
#check @DARC.Optics.Symmetry.stabiliserEquivSO2
#print axioms DARC.Optics.Symmetry.stabiliserEquivSO2
#check @DARC.Optics.Symmetry.stabiliser_dichotomy
#print axioms DARC.Optics.Symmetry.stabiliser_dichotomy
#check @DARC.Optics.Symmetry.determined_iff
#print axioms DARC.Optics.Symmetry.determined_iff
#check @DARC.Optics.Symmetry.metric_stabiliser_iff
#print axioms DARC.Optics.Symmetry.metric_stabiliser_iff
#check @DARC.Optics.Symmetry.strain_iff
#print axioms DARC.Optics.Symmetry.strain_iff
#check @DARC.Optics.Symmetry.circular_metric
#print axioms DARC.Optics.Symmetry.circular_metric
#check @DARC.Optics.Symmetry.uniform_strain_iff
#print axioms DARC.Optics.Symmetry.uniform_strain_iff
#check @DARC.Optics.Symmetry.fixes_all_iff
#print axioms DARC.Optics.Symmetry.fixes_all_iff
#check @DARC.Optics.Symmetry.observed_orbit
#print axioms DARC.Optics.Symmetry.observed_orbit
#check @DARC.Optics.Symmetry.shell_action
#print axioms DARC.Optics.Symmetry.shell_action
#check @DARC.Optics.Symmetry.correspondence
#print axioms DARC.Optics.Symmetry.correspondence

/- The area coordinate excludes negative ratios even when squaring a hides
the sign. A circular target and a non-circular one separate the two readings
of the proportional case. -/
example (X : Forms) : AreaReading.mk X (-1) ∉ orbit Motion (AreaReading.mk X 1) := by
  rw [orbit_iff_checks]
  norm_num

example : Proportional roundPair ∧ Determined roundPair 1 strain := by
  refine ⟨⟨1,one_pos, by simp [roundPair]⟩,(strain_iff _ _).mpr (Or.inr ?_)⟩
  rw [one_smul]
  exact ⟨1,one_pos,by simp [roundPair]⟩

example : ¬Determined roundPair (liftMap stretchAxis (by rw [stretchAxis_det]; norm_num))
    strain := by
  rw [strain_iff, not_or]
  refine ⟨not_not.mpr ⟨1,one_pos,by simp [roundPair]⟩,?_⟩
  rintro ⟨c,_,h⟩
  change spread stretchAxis 1 = c • (1 : Cov2) at h
  have h0 := congrArg (fun m : Cov2 => m 0 0) h
  have h1 := congrArg (fun m : Cov2 => m 1 1) h
  norm_num [stretchAxis, spread, mul_apply, Fin.sum_univ_two] at h0 h1
  linarith
