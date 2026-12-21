import ColdStartV13.VisitStackActualRootLip
import ColdStartV13.VisitStackPriceCalculus
namespace ColdStartV13.VisitRootMomentumInverse
open Set MeasureTheory
open ColdStartV13.ImplicitRowMap ColdStartV13.QuadratureFit ColdStartV13.Quadrature
open ColdStartV13.InitialRow ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.QuadratureError ColdStartV13.QuadratureFitTransfer
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitArrayConditioning
open ColdStartV13.GibbsCurvature ColdStartV13.Precision
open ColdStartV13.VisitContinuousReadoutGrowth ColdStartV13.VisitFiniteRayEnvelope
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonMomentStep
open ColdStartV13.ComparisonTableTree.Frame ColdStartV13.GainActualForwardClock
open ColdStartV13.ForceMixing
open scoped NNReal BigOperators
open ColdStartV13.VisitStackBiLipschitz ColdStartV13.VisitStackPriceCalculus ColdStartV13.VisitFreshRootHigher
noncomputable section
set_option maxHeartbeats 450000
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
omit [CompleteSpace E] in
theorem actual_initial_momentum_diffeomorphism_three_price {d depth A K s : ℕ} {κ : ℝ}
    (hA : 90 ≤ A) (hK : 16 ≤ K) (hdy : K = 2^s) (hCut : A^2 ≤ K)
    {U : Space d → ℝ} (hk : 1 ≤ κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : Space d) (hmode : ∀ x, U x₀ ≤ U x) (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
    let p := s*A
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hA hK hdy hCut).1
    ∃ e : Space d → Space d ≃ Space d,
       (∀ x z, e x z = z - ∑ j, primitiveWeight p hp v j • F.force (rootRadius p j) (F.rootSolve x z j)) ∧
       (∀ g₁ g₂ (z : Input p (depth+1) d), rootReadout F g₁ g₂ v z =
         z.1.1 + (v/2) • (e z.1.1 (comparisonZ g₁ g₂ z))) ∧
       ContDiff ℝ 3 (fun y : Space d×Space d => e y.1 y.2) ∧
       ContDiff ℝ 3 (fun y : Space d×Space d => (e y.1).symm y.2) ∧
       Priced (fun y : Space d×Space d => e y.1 y.2) ∧
       Priced (fun y : Space d×Space d => (e y.1).symm y.2) := by
  intro p F hp
  obtain ⟨e,he,hObs,hC,hI,_,_,hL,hLi⟩ :=
    actual_initial_momentum_diffeomorphism_three_lip (depth:=depth)
      hA hK hdy hCut hk hSC hU hLip x₀ hmode v hv
  obtain ⟨e',he',hD⟩ := actual_initial_hessian_price hA hK hdy hCut
    hk hSC hU hLip x₀ hmode v hv
  have hEq : e = e' := by
    funext x
    apply Equiv.ext
    intro z
    rw [he,he']
  rw [← hEq] at hD
  let M : NNReal := ⟨256*a A K, mul_nonneg (by norm_num) (a_pos (by omega : 1 ≤ K)).le⟩
  refine ⟨e,he,hObs,hC,hI,?_ ,?_⟩
  · exact Priced.of_bound (hC.of_le (by norm_num)) hL (M:=M) (fun z => (hD z).1)
  · exact Priced.of_bound (hI.of_le (by norm_num)) hLi (M:=M) (fun z => (hD z).2)

end
end ColdStartV13.VisitRootMomentumInverse
#print axioms ColdStartV13.VisitRootMomentumInverse.actual_initial_momentum_diffeomorphism_three_price
