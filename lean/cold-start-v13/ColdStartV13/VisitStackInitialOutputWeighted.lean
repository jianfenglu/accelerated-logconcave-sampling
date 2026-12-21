import ColdStartV13.VisitStackInitialRawBank
import ColdStartV13.VisitStackRawTestedHS
import ColdStartV13.VisitCoefficientMatrixTests
import ColdStartV13.VisitInitialSupportedPhysicalMarks
import ColdStartV13.VisitNearIdentityClockDiffeo
open private ColdStartV13.ClockActualFittedWeightedBanks.rawBank_fderiv from ColdStartV13.ClockActualFittedWeightedBanks
open private ColdStartV13.ClockScheduledPhysicalSkewMark.bound_grow from ColdStartV13.ClockScheduledPhysicalSkewMark
namespace ColdStartV13.VisitStackInitialOutputWeighted
open ColdStartV13.VisitScheduledPhysicalScore ColdStartV13.VisitInitialFejerSupport
open ColdStartV13.VisitStackInitialRawBank ColdStartV13.VisitStackRawTestedHS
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
open scoped ContDiff
noncomputable section

open ColdStartV13.VisitScheduledInverseScore ColdStartV13.VisitScoreBlockCoordinates
open ColdStartV13.VisitPhysicalChartInverse ColdStartV13.VisitNearIdentityClockDiffeo
theorem physical_initial_output_weighted {B K s d : ℕ}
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
    let M := fun z=>(fderiv ℝ P z).adjoint
    let c := priceC q*a
    (∀ w,‖M Z w‖^2≤c^2*(Wt Z w)^2) ∧
      ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
        [FiniteDimensional ℝ X] [CompleteSpace X]
        {J : Type} [Fintype J] (e : OrthonormalBasis J ℝ X)
        (C : X→L[ℝ]VisitInitialMarkedClock.Joint (Fin d))
        (w : VisitInitialMarkedClock.Joint (Fin d)), hsSq e
          (((ContinuousLinearMap.apply ℝ (VisitInitialMarkedClock.Joint (Fin d)) w).comp (fderiv ℝ M Z)).comp C)≤
          ‖C‖^2*c^2*(Wt Z w)^2 := by
  intro p a q F μ H Wt P M c
  have raw := actual_supported_raw_banks hB hK hdy hCut hk hU hsc hLip x₀ hmode ht Z
  have hs := (VisitInitialSupportedPhysicalMarks.actual_initial_supported_jets
    hB hK hdy hCut hk hU hsc hLip x₀ hmode ht Z true (n:=1) (by decide) (by decide)).1 false
  let M₀ := fderiv ℝ P
  have hd : ContDiff ℝ 2 M₀ := ((includeBlock (ι:=Fin d) true).contDiff.comp hs).fderiv_right (by simp)
  have hb := native_raw_to_banks M₀ Z hd (Wt Z) (raw 0 (by decide)) (raw 1 (by decide)) (raw 2 (by decide))
  have ha := adj_banks M₀ hd Z
  have h0 : Bound (b0 M Z) (Wt Z) c c := by
    change Bound (b0 (fun v=>(M₀ v).adjoint) Z) (Wt Z) c c
    rw [ha.1]
    exact bound_transpose hb.1
  have h1 : Bound (b1 M Z) (Wt Z) c c := by
    change Bound (b1 (fun v=>(M₀ v).adjoint) Z) (Wt Z) c c
    rw [ha.2.1]
    exact bound_transpose hb.2.1
  constructor
  · intro w
    rw [EuclideanSpace.real_norm_sq_eq,value_HS]
    have h : hsNorm (testAt (matrixTensor (b0 M Z)) i0 w)≤c*Wt Z w :=
      h0.2 i0 w
    exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2).trans_eq (mul_pow _ _ 2)
  · intro X _ _ _ _ J _ e C w
    have h := fixed_fibre_hs e M Z w (Wt Z) c c 1 h1 C
    simpa only [one_smul,one_pow,one_mul] using h

end
end ColdStartV13.VisitStackInitialOutputWeighted
#print axioms ColdStartV13.VisitStackInitialOutputWeighted.physical_initial_output_weighted
