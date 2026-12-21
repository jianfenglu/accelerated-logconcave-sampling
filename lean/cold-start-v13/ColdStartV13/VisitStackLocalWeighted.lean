import ColdStartV13.VisitStackLocalRawBank
import ColdStartV13.VisitStackRawTestedHS
import ColdStartV13.VisitCoefficientMatrixTests
import ColdStartV13.VisitInitialSupportedPhysicalMarks
import ColdStartV13.VisitNearIdentityClockDiffeo
open private ColdStartV13.ClockActualFittedWeightedBanks.rawBank_fderiv from ColdStartV13.ClockActualFittedWeightedBanks
open private ColdStartV13.ClockScheduledPhysicalSkewMark.bound_grow from ColdStartV13.ClockScheduledPhysicalSkewMark
namespace ColdStartV13.VisitStackLocalWeighted
open ColdStartV13.VisitScheduledPhysicalScore ColdStartV13.VisitInitialFejerSupport
open ColdStartV13.VisitStackLocalRawBank ColdStartV13.VisitStackRawTestedHS
open ColdStartV13.VisitCoefficientMatrixTests ColdStartV13.VisitGramGeometry
open ColdStartV13.ImplicitRowTestedSlots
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
open ColdStartV13.VisitLocalAugmentedReadoutJets ColdStartV13.VisitFreshLocalRows
open scoped ContDiff
noncomputable section

open ColdStartV13.VisitScheduledInverseScore ColdStartV13.VisitScoreBlockCoordinates
open ColdStartV13.VisitPhysicalChartInverse ColdStartV13.VisitNearIdentityClockDiffeo
theorem physical_local_weighted {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ r : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (x : V (Fin d)) (u : Times) (b : Bool) (Z : VisitLocalAugmentedReadoutJets.Joint (Fin d)) :
    let p := s*B
    let a := Precision.a B K
    let q := Precision.q B K
    let L := (Precision.bits B K s:ℝ)
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let R := physicalClockRadius p q L r
    let Y := physicalReadRows F hr hr1 x (pairWeights p r q L u)
    let H := fun w=>∑ j : Cube p, smoothHessian μ (R (.inl j)) (Y Z (.inl j))
      (WithLp.toLp 2 w) (WithLp.toLp 2 w)
    let Wt := fun w=>Real.sqrt (blockReference (fun v=>H v/a) w)
    let P := includeBlock (some b) ∘ (fun z=>Y z (.inr b))
    let M := fderiv ℝ P
    let c := priceC q*(a*r)
    (∀ w,‖M Z w‖^2≤c^2*(Wt w)^2) ∧
      ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
        [FiniteDimensional ℝ X] [CompleteSpace X]
        {J : Type} [Fintype J] (e : OrthonormalBasis J ℝ X)
        (C : X→L[ℝ]VisitLocalAugmentedReadoutJets.Joint (Fin d))
        (w : VisitLocalAugmentedReadoutJets.Joint (Fin d)), hsSq e
          (((ContinuousLinearMap.apply ℝ (VisitLocalAugmentedReadoutJets.Joint (Fin d)) w).comp (fderiv ℝ M Z)).comp C)≤
          ‖C‖^2*c^2*(Wt w)^2 := by
  intro p a q L F μ R Y H Wt P M c
  obtain ⟨hP,raw⟩ := actual_local_raw_banks hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode x u b Z
  have hd : ContDiff ℝ 2 M := hP.fderiv_right (by simp)
  have hb := native_raw_to_banks M Z hd Wt (raw 0 (by decide)) (raw 1 (by decide)) (raw 2 (by decide))
  constructor
  · intro w
    rw [EuclideanSpace.real_norm_sq_eq,value_HS]
    have h : hsNorm (testAt (matrixTensor (b0 M Z)) i0 w)≤c*Wt w :=
      hb.1.2 i0 w
    exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2).trans_eq (mul_pow _ _ 2)
  · intro X _ _ _ _ J _ e C w
    have h := fixed_fibre_hs e M Z w Wt c c 1 hb.2.1 C
    simpa only [one_smul,one_pow,one_mul] using h

end
end ColdStartV13.VisitStackLocalWeighted
#print axioms ColdStartV13.VisitStackLocalWeighted.physical_local_weighted
