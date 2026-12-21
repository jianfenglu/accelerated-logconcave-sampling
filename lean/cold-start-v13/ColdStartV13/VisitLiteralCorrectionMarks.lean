import ColdStartV13.VisitScheduledInverseScore
open private ColdStartV13.ClockActualFittedWeightedBanks.rawBank_fderiv from ColdStartV13.ClockActualFittedWeightedBanks
open private ColdStartV13.ClockScheduledPhysicalSkewMark.bound_grow from ColdStartV13.ClockScheduledPhysicalSkewMark
namespace ColdStartV13.VisitLiteralCorrectionMarks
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
noncomputable section
open ColdStartV13.VisitScheduledInverseScore
open ColdStartV13.VisitLocalPositionClockEnergy ColdStartV13.VisitShift
theorem scheduled_literal_correction_first_three {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ r : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (terminal : Bool) (x : V (Fin d)) {u : ℝ} (hu : u∈Icc (0:ℝ) 1)
    (Z : Joint (Fin d)) {n : ℕ} (hn : n≤2) :
    let p := s*B
    let a := Precision.a B K
    let q := Precision.q B K
    let L := (Precision.bits B K s:ℝ)
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let R := physicalClockRadius p q L r
    let Y := physicalClockRows terminal F hr hr1 x u
    let H := fun (z : Joint (Fin d)) w => ∑ j : Cube p,smoothHessian μ (R (.inl j)) (Y z (.inl j))
      (WithLp.toLp 2 w) (WithLp.toLp 2 w)
    let Wt := fun z w=>Real.sqrt (blockReference (fun v=>H z v/a) w)
    let P := fittedCorrection terminal F hr hr1 x u
    let coeff := coeffTensor (iteratedFDeriv ℝ (n+1) P Z)
    let c := priceC q*(a*r)
    ContDiff ℝ ω P ∧ Bound (endpointTensor coeff) (Wt Z) c c := by
  intro p a q L F μ R Y H Wt P coeff c
  obtain ⟨hP,hB'⟩ := actual_fitted_correction_banks hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode terminal x hu Z n
  refine ⟨hP,?_⟩
  have h := ColdStartV13.ClockScheduledPhysicalSkewMark.bound_grow (fun _=>Real.sqrt_nonneg _) hB'
    (local_raw_cap hB hK hdy hCut hr hr1 hn) (local_raw_cap hB hK hdy hCut hr hr1 hn)
  rw [ColdStartV13.ClockActualFittedWeightedBanks.rawBank_fderiv] at h
  exact h
end
end ColdStartV13.VisitLiteralCorrectionMarks
#print axioms ColdStartV13.VisitLiteralCorrectionMarks.scheduled_literal_correction_first_three
