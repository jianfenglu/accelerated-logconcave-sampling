import ColdStartV13.VisitClockCancellation
import ColdStartV13.VisitLocalActualRayEnvelope
import ColdStartV13.VisitTerminalAllVisitChart

namespace ColdStartV13.VisitEdropActualLocalClock
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitFiniteRayEnvelope
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitLocalReadoutGrowth
open ColdStartV13.VisitTerminalAllVisitChart ColdStartV13.VisitCoefficients
open ColdStartV13.VisitGrid ColdStartV13.VisitController
open scoped BigOperators
noncomputable section
variable {p h d : ℕ} {q L : ℝ}
local notation "X" => Space d

/-- The literal Φ⁰ local G change is one parent force minus exactly the
child weighted mean on the ordinary original comparison frontier.
This uses the same input, row radii, and solved local cube. -/
theorem actual (F : Frame p q L X) (hp : 1≤p) (g₁ g₂ : ℝ)
    (w : Ray p h) (z : Input p (h+1) d) :
    let path := rayPath w
    let i := w.2.1
    let Z := comparisonZ g₁ g₂ z
    let W := fun a=>comparisonW a z
    let G := fun a=>comparisonG g₁ g₂ a z
    (actualLocalReadout F g₁ g₂ w zeroGain z).2-actualG g₁ g₂ w z =
      (1/2:ℝ) • (F.physicalForce z.1.1 Z W G i path-
        ForceTree.mean (outputWeight p)
          (fun j=>F.physicalForce z.1.1 Z W G i (j::path))) := by
  intro path i Z W G
  let r := radius q i path
  let hr := radius_bounds F.q_pos F.q_ceil i path
  let x := centerRay F g₁ g₂ w z
  let w₀ := actualW w z
  let g₀ := actualG g₁ g₂ w z
  let T := fun a : Cube p=> F.force (r*scale p (q^2) L a) (F.localSolve r hr.1 hr.2 x w₀ g₀ a)
  have hc : thetaG p r (1/2) (q^2) L 1 (1/2)=(1/2:ℝ) • gRow p 1 := by
    funext a
    simp [thetaG,zRow]
  have hEnd := VisitClockCancellation.frame_clock_endpoint hp F hr.1 hr.2 x w₀ g₀
  have hEnd' : (1/2:ℝ) • (∑ a,gRow p 1 a • T a) =
      (1/2:ℝ) • (F.force r x-ForceTree.mean (outputWeight p) (fun j=>T (outIndex j))) :=
    add_left_cancel hEnd
  have hOut (j : Clock p) : T (outIndex j)=F.physicalForce z.1.1 Z W G i (j::path) :=
    (F.physicalCenter_child hp z.1.1 Z W G i j path).2.symm
  change g₀+(∑ a,thetaG p r (1/2) (q^2) L 1 (1/2) a • T a)-g₀=_
  rw [hc]
  simp only [Pi.smul_apply,smul_eq_mul,mul_smul,←Finset.smul_sum,add_sub_cancel_left]
  rw [hEnd']
  simp_rw [hOut]
  rfl

end
end ColdStartV13.VisitEdropActualLocalClock
#print axioms ColdStartV13.VisitEdropActualLocalClock.actual
