import DARCII

/-!
External tests. The first uses no matrices. The second uses a concrete
proportional reference pair and recovers a negative representative.
The third checks the zero-column obstruction. The last checks that valid
individual scans can fail pairwise conservation.
-/

noncomputable section
open Matrix MulAction DARC DARC.Optics DARC.Optics.Symmetry DARC.Optics.Signed

example {G X Z : Type*} [Group G] [MulAction G X] [MulAction G Z]
    (x : X) (z : Z) :
    Function.Injective (fun g : G => (g • x, g • z)) ↔
      stabilizer G x ⊓ stabilizer G z = ⊥ :=
  joint_injective_iff x z

namespace Examples

def scan : Rig := ⟨fortyFive,1,one_pos⟩
def light : Exposure := ⟨1,1,1,one_pos,one_pos,one_pos⟩
def meter : SpecMeter :=
  ⟨1,1,fun _ => light,fun _ => light,one_pos,one_pos,fun _ => rfl⟩

open OneTilt

def patch := left fortyFive
def footprint := front patch
def slopes := footprint⁻¹
def sensor := origin

def first := referenceReading sensor scan meter 0 1 patch slopes
def last := currentReading sensor sensor scan meter 0 1 patch slopes
  (-stretchAxis) (1/2) (3/4)

example :
    initialK meter first = footprint ∧
    (∃! g : Motion, FitsReading sensor sensor scan scan meter 0 0 first last g) ∧
    readMotion scan scan first.rays last.rays = -stretchAxis ∧
    readBulk scan scan first.rays last.rays = 1/2 ∧
    readRelief first last = 3/4 := by
  have hs : patch.PosDef := left_positive fortyFive
  have hc : footprint.PosDef := front_pd hs
  have hp : slopes.PosDef := hc.inv
  have hb : mixedColumn (localCov sensor patch) ≠ 0 := by
    rw [sensor,local_origin]
    exact (nonzero fortyFive).1
  have e := signed_observability sensor sensor scan scan meter 0 0 hs hp maps.2.1
    (by norm_num : 0 < (1:ℝ)) (by norm_num : 0 < (1/2:ℝ)) (by norm_num : 0 < (3/4:ℝ))
  have he := e.2 hb
  refine ⟨?_,e.1.mpr hb,he.1,he.2.2.1,he.2.2.2.1⟩
  exact (precision_eq meter.step_pos hp meter.before).trans
    (nonsing_inv_nonsing_inv footprint (isUnit_iff_ne_zero.mpr hc.det_pos.ne'))

example (i j : Rig) (k : SpecMeter) (x y : V3) :
    let r := referenceReading origin i k x 1 (1 : Cov3) 1
    let t := currentReading origin origin j k y 1 (1 : Cov3) 1 stretchAxis 1 1
    ¬ ∃! g : Motion, FitsReading origin origin i j k x y r t g := by
  have hs : (1 : Cov3).PosDef := PosDef.one
  have hp : (1 : Cov2).PosDef := PosDef.one
  have he := signed_observability origin origin i j k x y hs hp maps.1
    one_pos one_pos one_pos
  dsimp only
  intro hu
  apply he.1.mp hu
  rw [local_origin]
  ext l
  fin_cases l <;> simp [mixedColumn]

example (p q : Pose) (i j : Rig) (x y : V3) {S T : Cov3} (hs : S.PosDef) (ht : T.PosDef) :
    ¬ ValidPair i j (i.measure p 1 S x) (j.measure q 2 T y) := by
  intro hv
  have he := hv.2.2
  rw [i.weight_recovered p one_pos hs, j.weight_recovered q (by norm_num) ht] at he
  norm_num at he

end Examples
