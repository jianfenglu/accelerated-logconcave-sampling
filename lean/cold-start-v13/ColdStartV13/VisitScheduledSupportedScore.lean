import ColdStartV13.VisitScheduledPhysicalScore
import ColdStartV13.VisitInitialSupportedPhysicalMarks
import ColdStartV13.VisitNearIdentityClockDiffeo
open private ColdStartV13.ClockActualFittedWeightedBanks.rawBank_fderiv from ColdStartV13.ClockActualFittedWeightedBanks
open private ColdStartV13.ClockScheduledPhysicalSkewMark.bound_grow from ColdStartV13.ClockScheduledPhysicalSkewMark
namespace ColdStartV13.VisitScheduledSupportedScore
open ColdStartV13.VisitScheduledPhysicalScore ColdStartV13.VisitInitialFejerSupport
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
theorem scheduled_initial_supported_score {B K s d : ℕ}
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
    (∃ e : VisitInitialMarkedClock.Joint (Fin d)≃ₜVisitInitialMarkedClock.Joint (Fin d),(∀ z,e z=z+P z) ∧ ContDiff ℝ ω e ∧ ContDiff ℝ ω e.symm) ∧
    (∀ base,literalN false 1 base P=N) ∧
    (∀ y,(Q false).comp (E₀ (fderiv ℝ P) y)=0) ∧
    Bound (b0 N Z) (Wt Z) c c ∧ Bound (b1 N Z) (Wt Z) c c ∧ Bound (b2 N Z) (Wt Z) c c := by
  intro p a q F μ H Wt P N c
  obtain ⟨_,hq,hq2,_,_,_,_⟩ := scheduled_row_inputs hB hK hdy hCut
  have ha : 0<a := Precision.a_pos (by omega)
  have hqi := (actual_velocity_prefactors hB hK hdy hCut).1
  have hsource (z : VisitInitialMarkedClock.Joint (Fin d)) {n : ℕ} (hn : n≤2) :=
    VisitInitialSupportedPhysicalMarks.actual_initial_supported_jets hB hK hdy hCut hk hU hsc hLip x₀ hmode ht z true (n:=n+1) (by omega) (by omega)
  have hR := (hsource Z (n:=0) (by decide)).1 false
  have hP := (includeBlock (ι:=Fin d) true).contDiff.comp hR
  have hzero (y) : Q false (P y)=0 := by
    ext i
    rcases i with ⟨k,i⟩
    cases k <;> simp [Q_apply,P,Function.comp_apply]
  apply actual_physical_from_uniform P false hzero hP Wt (fun _ _=>Real.sqrt_nonneg _) hq ha (r:=1) (by norm_num)
    (priceC_small hq hq2 hB (by norm_num) (by norm_num)) _ Z
  intro z n hn
  obtain ⟨hs,hh⟩ := hsource z hn
  let C := 14680064*(q⁻¹)^5*a
  have hnrm :
      allSplits (coeffTensor (jet P z (n+1))) C ∧
      allTests (coeffTensor (jet P z (n+1))) (fun _ w=>Wt z w) C := by
    rw [show P=includeBlock true ∘ VisitInitialPhysicalMarks.read F t false from rfl,
      lifted_output_coeffTensor true (VisitInitialPhysicalMarks.read F t false) (hs false)]
    exact hh.2 false
  have hraw : iteratedFDeriv ℝ (n+1) P z = ((n+1).factorial:ℝ) • jet P z (n+1) := by
    rw [jet,smul_smul,mul_inv_cancel₀ (by positivity : ((n+1).factorial:ℝ) ≠ 0),one_smul]
  rw [ColdStartV13.ClockActualFittedWeightedBanks.rawBank_fderiv]
  apply ColdStartV13.ClockScheduledPhysicalSkewMark.bound_grow (fun _=>Real.sqrt_nonneg _) _
    (initial_raw_cap hq hqi ha hn) (initial_raw_cap hq hqi ha hn)
  apply bound_endpointTensor
  · rw [hraw,coeffTensor_smul]
    exact (scaled_controls hnrm.1 hnrm.2 (by positivity)).1
  · rw [hraw,coeffTensor_smul]
    exact (scaled_controls hnrm.1 hnrm.2 (by positivity)).2

end
end ColdStartV13.VisitScheduledSupportedScore
#print axioms ColdStartV13.VisitScheduledSupportedScore.scheduled_initial_supported_score
