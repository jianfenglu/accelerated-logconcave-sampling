import ColdStartV13.ScheduledComparisonLaw
import ColdStartV13.ClockTableHessian

namespace ColdStartV13.VisitInitialScheduledForceSmooth
open Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GibbsCurvature
open ColdStartV13.GainActualForwardClock ColdStartV13.ForceMixing
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

set_option maxHeartbeats 600000 in
theorem literal_force {A K s : ℕ} (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : X→ℝ} {κ : ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀x,U x₀≤U x) (r : ℝ) :
    (posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode).force r=
      meanForce (gibbs (scaledPotential U (Precision.a A K))) (scaledPotential U (Precision.a A K)) r := by
  unfold posteriorFrame scheduledFrame
  generalize scheduled_row_inputs hA hK hdy hCut = c
  rcases c with ⟨_,_,_,_,_,_,_⟩
  rfl

set_option maxHeartbeats 600000 in
theorem actual_force_rows {A K s : ℕ} (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : X→ℝ} {κ : ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀x,U x₀≤U x) (j : Clock (s*A)) :
    ContDiff ℝ 3 ((posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode).force (rootRadius (s*A) j)) := by
  rw [literal_force hA hK hdy hCut hk hSC hU hLip x₀ hmode]
  exact ClockTableHessian.actual_physical_force_smooth hk (Precision.a_pos (A:=A) (K:=K) (by omega))
    hU hSC hLip x₀ hmode _ (rootRadius_bounds (s*A) j).1 3

#print axioms literal_force
#print axioms actual_force_rows
end
end ColdStartV13.VisitInitialScheduledForceSmooth
