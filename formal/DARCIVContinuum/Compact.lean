import DARCIVContinuum.Exact

/-! Finite coverage of an infinite family of conflicts. Compactness is
imposed on the differently labelled pairs, not on the pose menu. -/
noncomputable section
open Matrix Real
open DARC DARC.Optics DARC.Optics.Signed DARC.Optimisation
open scoped Classical
namespace DARCIV
namespace Continuum

open Set
variable {α : Type} (r : Menu.Rig α)

def opposed (X : Set Trial) : Set (Cov3 × Cov3) :=
  {p | ∃ v ∈ X, ∃ w ∈ X, r.task v ≠ r.task w ∧ p = (v.image r.src,w.image r.src)}

def region (d : Detector) : Set (Cov3 × Cov3) :=
  {p | 2*r.error d < Menu.gap ((localPose r d).footprint p.1) ((localPose r d).footprint p.2)}

theorem projected {ι : Type*} [TopologicalSpace ι] {f : ι → Cov3}
    (hf : Continuous f) (d : Pose) : Continuous (fun t => d.footprint (f t)) := by
  have a : Continuous (fun _ : ι => d.axesᵀ) := continuous_const
  have b : Continuous (fun _ : ι => d.axes) := continuous_const
  exact ((a.matrix_mul hf).matrix_mul b).matrix_submatrix (axes 0) (axes 0)

theorem gap_continuous {ι : Type*} [TopologicalSpace ι] {f g : ι → Cov2}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun i => Menu.gap (f i) (g i)) := by
  have h (j k : Fin 2) := ((hf.matrix_elem j k).sub (hg.matrix_elem j k)).abs
  exact ((h 0 0).max (h 0 1)).max ((h 1 0).max (h 1 1))

theorem region_open (d : Detector) : IsOpen (region r d) := by
  exact isOpen_lt continuous_const (gap_continuous
    (projected (continuous_fst : Continuous (Prod.fst : Cov3 × Cov3 → Cov3)) (localPose r d))
    (projected continuous_snd (localPose r d)))

theorem cover_iff_open (X : Set Trial) (V : Set Detector) :
    covers r X V ↔ opposed r X ⊆ ⋃ d ∈ V, region r d := by
  constructor
  · rintro h _ ⟨v,hv,w,hw,ne,rfl⟩
    obtain ⟨d,hd,p⟩ := h v hv w hw ne
    rw [Menu.Rig.margin,viewed,viewed] at p
    exact mem_iUnion₂.mpr ⟨d,hd,sub_pos.mp p⟩
  · intro h v hv w hw ne
    obtain ⟨d,hd,p⟩ := mem_iUnion₂.mp (h (show (v.image r.src,w.image r.src) ∈ opposed r X
      from ⟨v,hv,w,hw,ne,rfl⟩))
    refine ⟨d,hd,?_⟩
    rw [Menu.Rig.margin,viewed,viewed]
    exact sub_pos.mpr p

theorem compact_iff {X : Set Trial} (V : Set Detector)
    (hc : IsCompact (opposed r X)) :
    covers r X V ↔ ∃ n, basis r X V n := by
  constructor
  · intro h
    obtain ⟨S,sub,fin,cv⟩ := hc.elim_finite_subcover_image
      (fun d _ => region_open r d) ((cover_iff_open r X V).mp h)
    let ds := fin.toFinset.toList
    have e : menu ds = S := by ext; simp [menu,ds,fin.mem_toFinset]
    exact ⟨ds.length,ds,le_rfl,by rwa [e],by rw [e,cover_iff_open];exact cv⟩
  · rintro ⟨_,ok⟩
    exact basis_covers r ok

theorem compact_run {X : Set Trial} {V : Set Detector}
    (hc : IsCompact (opposed r X)) (h : covers r X V) :
    ∃ ds, menu ds ⊆ V ∧ correct r X (menu ds) (fun g => run r g ds.length X ds) := by
  obtain ⟨_,ds,_,sub,cv⟩ := (compact_iff r V hc).mp h
  exact ⟨ds,sub,(finite_menu_iff r X ds).mpr cv⟩

theorem separation_closed {ι : Type*} [TopologicalSpace ι] {f : ι → α}
    (h : IsLocallyConstant f) : IsClosed {p : ι × ι | f p.1 ≠ f p.2} := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_forall_mem_open]
  intro p hp
  have eq : f p.1 = f p.2 := not_not.mp hp
  let U := f ⁻¹' {f p.1}
  have ho : IsOpen U := h _
  refine ⟨U ×ˢ U,?_,ho.prod ho,rfl,eq.symm⟩
  intro q hq
  have a : f q.1 = f p.1 := hq.1
  have b : f q.2 = f p.1 := hq.2
  exact fun hn => hn (a.trans b.symm)

theorem compact_conflicts {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
    (f : ι → Trial) (cont : Continuous (fun i => (f i).image r.src))
    (lc : IsLocallyConstant (fun i => r.task (f i))) :
    IsCompact (opposed r (range f)) := by
  let bad : Set (ι × ι) := {p | r.task (f p.1) ≠ r.task (f p.2)}
  let out : ι × ι → Cov3 × Cov3 := fun p => ((f p.1).image r.src,(f p.2).image r.src)
  have hbad : IsCompact bad := (separation_closed lc).isCompact
  have hc : Continuous out :=
    (cont.comp continuous_fst).prodMk (cont.comp continuous_snd)
  have eq : opposed r (range f) = out '' bad := by
    ext p
    constructor
    · rintro ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,ne,rfl⟩
      exact ⟨(x,y),ne,rfl⟩
    · rintro ⟨⟨x,y⟩,ne,rfl⟩
      exact ⟨_,mem_range_self x,_,mem_range_self y,ne,rfl⟩
  rw [eq]
  exact hbad.image hc

end Continuum
end DARCIV
