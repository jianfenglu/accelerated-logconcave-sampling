import ColdStartV13.VisitCoefficientPhysicalMatrixPrice
import ColdStartV13.VisitScheduledSupportedScore
/-! Native inverse-score and ODE skew files now feed both corrected Bochner
costs on the actual projected active G column, at once. -/
namespace ColdStartV13.VisitCoefficientSupportedInitialMatrix
open ColdStartV13.VisitCoefficientPhysicalMatrixPrice ColdStartV13.VisitScheduledSupportedScore
open ColdStartV13.VisitInitialFejerSupport
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ImplicitRowStarCML ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowTensorPadding ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowTaylor
open ColdStartV13.ImplicitRowPhysicalScale ColdStartV13.ImplicitRowTensorSums
open ColdStartV13.GibbsCurvature ColdStartV13.SmoothGibbsCurvature ColdStartV13.V13PosteriorForce
open ColdStartV13.RegSpaceFiniteRows ColdStartV13.RegSpaceForceIdentity ColdStartV13.ForceMixing
open ColdStartV13.CumulantMajorant ColdStartV13.ClockActualFittedWeightedBanks
open ColdStartV13.ClockFittedAllSlots ColdStartV13.ClockAllSlotMatrixProduct
open ColdStartV13.VisitClockMarkPolynomial ColdStartV13.VisitInverseScoreBanks
open ColdStartV13.VisitLocalAugmentedClockRows
open scoped ContDiff
open ColdStartV13.VisitScheduledInverseScore ColdStartV13.VisitScoreBlockCoordinates
open ColdStartV13.VisitPhysicalChartInverse ColdStartV13.VisitNearIdentityClockDiffeo
open ColdStartV13.VisitLocalPositionClockEnergy ColdStartV13.VisitShift
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.VisitLocalAugmentedClockRows ColdStartV13.VisitGrid ColdStartV13.VisitShift
open ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonTableTree
open ColdStartV13.ClockActualFittedWeightedBanks ColdStartV13.ClockActualIdealJointBanks
open ColdStartV13.ClockActualAxisWeightedWitness ColdStartV13.ClockActualJointSkew ColdStartV13.ClockFittedAllSlots
open ColdStartV13.ClockAllSlotMatrixProduct ColdStartV13.GainAxisInverseOperator
open ColdStartV13.ClockPhysicalFittedSkewTable ColdStartV13.ClockSkewScalarCap
open ColdStartV13.GainSkewRegularity ColdStartV13.GainSkewScalar
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.VisitCoefficientMatrixTests ColdStartV13.VisitScheduledPhysicalScore ColdStartV13.VisitLiteralSkewMark
open ColdStartV13.VisitCoefficientMarkScaling ColdStartV13.VisitCoefficientMixedCosts
open scoped Classical
noncomputable section
theorem initial_score  {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (Z : VisitInitialMarkedClock.Joint (Fin d)) :
    let p := s*B
    let a := Precision.a B K
    let q := Precision.q B K
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let H := fun (z : VisitInitialMarkedClock.Joint (Fin d)) w=>∑ j ∈ activeRoots p,
      smoothHessian μ (rootRadius p j) (F.rootSolve (projectBlock false z) (projectBlock true z) j)
        (WithLp.toLp 2 w) (WithLp.toLp 2 w)
    let Wt := fun z w=>Real.sqrt (blockReference (fun v=>H z v/a) w)
    let P := includeBlock true ∘ VisitInitialPhysicalMarks.read F t false
    let N := physicalN false 1 P
    let c := 12*priceC q*a
    Tested true N Z (Wt Z) c := by
  intro p a q F μ H Wt P N c
  obtain ⟨_,_,_,h0,h1,h2⟩ := scheduled_initial_supported_score hB hK hdy hCut hk hU hsc hLip x₀ hmode ht Z
  have hH : homogeneous (fun w=>H Z w/a) := by
    intro σ w
    change (∑ j ∈ activeRoots p, smoothHessian μ (rootRadius p j)
        (F.rootSolve (projectBlock false Z) (projectBlock true Z) j)
        (WithLp.toLp 2 (fun i=>σ*w i)) (WithLp.toLp 2 (fun i=>σ*w i)))/a
      = σ^2*((∑ j ∈ activeRoots p, smoothHessian μ (rootRadius p j)
          (F.rootSolve (projectBlock false Z) (projectBlock true Z) j)
          (WithLp.toLp 2 w) (WithLp.toLp 2 w))/a)
    rw [Finset.sum_div,Finset.sum_div,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact heat_hom μ a (rootRadius p j) (F.rootSolve (projectBlock false Z) (projectBlock true Z) j) σ w
  exact native _ N Z _ (block_hom _ hH) c h0 h1 h2

end
end ColdStartV13.VisitCoefficientSupportedInitialMatrix
#print axioms ColdStartV13.VisitCoefficientSupportedInitialMatrix.initial_score
