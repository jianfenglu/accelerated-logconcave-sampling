import ColdStartV13.VisitFreshActualHessian
import ColdStartV13.VisitFreshLiteralThird
namespace ColdStartV13.VisitFreshScheduledHessian
open Set MeasureTheory ProbabilityTheory Real
open ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ComparisonTableBounds ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitArrayConditioning
open ColdStartV13.ComparisonMomentStep ColdStartV13.GainActualForwardClock
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.Precision
open ColdStartV13.VisitFreshInitialPricing ColdStartV13.VisitFreshRootHigher ColdStartV13.VisitRootMomentumInverse
open ColdStartV13.VisitFreshCentering ColdStartV13.VisitFreshJointScore ColdStartV13.VisitFreshPullback
open ColdStartV13.GaussianObservation ColdStartV13.GaussianPosterior
open scoped NNReal ContDiff BigOperators
noncomputable section
private local instance {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    NormedAddCommGroup (X→L[ℝ]Y) := ContinuousLinearMap.toNormedAddCommGroup
private local instance {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    NormedSpace ℝ (X→L[ℝ]Y) := ContinuousLinearMap.toNormedSpace
/-- Uniform quantitative second derivative of the scheduled fresh scalar log
defect in both variables; the only non-numerical intercept is the moment of
its actual pulled reference, controlled by the true same-tape fit. -/
theorem actual_initial_log_hessian {d A K s : ℕ} {κ : ℝ}
    (hA : 90 ≤ A) (hK : 16 ≤ K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : Space d→ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : Space d) (hmode : ∀ x, U x₀≤U x) (v : ℝ) (hv : v∈Icc (0:ℝ) 1) :
    let p := s*A
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hA hK hdy hCut).1
    let μ := gibbs (scaledPotential U (a A K))
    let t := v/2
    let b := Real.sqrt (1-t^2)
    ∃ θ : Space d → Space d ≃ᵐ Space d,
       (∀ x z, θ x z = z - ∑ j, primitiveWeight p hp v j • F.force (rootRadius p j) (F.rootSolve x z j)) ∧
       let D := fun p : Space d×Space d => fderiv ℝ (θ p.1) p.2
       let j := fun p : Space d×Space d => chartLog gaussianPDF' (fun y => gaussianPDF' y*forceWeight μ p.1 1 t b y)
         (θ p.1) (fun u => D (p.1,u)) p.2
       ContDiff ℝ 2 j ∧ ∀ x z,
         let σ := ((linearObservationJoint μ x 1 t b).fst).map (θ x).symm
         ‖fderiv ℝ (fderiv ℝ j) (x,z)‖ ≤ 25 + 1280*(a A K)*(‖z‖+∫ u, ‖u‖ ∂σ) +
           Module.finrank ℝ (Space d)*(1409286144*(q A K)⁻¹^5*a A K + 4*(256*a A K)^2) := by
  intro p F hp μ t b
  obtain ⟨θ,hθ,hj⟩ := VisitFreshActualHessian.actual_initial_hessian_growth hA hK hdy hCut hk hSC hU hLip x₀ hmode v hv
  refine ⟨θ,hθ,?_⟩
  intro D j
  refine ⟨hj.1,?_⟩
  intro x z σ
  let ψ := fun y : Space d×Space d => θ y.1 y.2
  have hψ : ψ = fun y : Space d×Space d => y.2-∑ i,primitiveWeight p hp v i • F.force (rootRadius p i) (F.rootSolve y.1 y.2 i) := funext (fun y => hθ y.1 y.2)
  have hthird : ‖iteratedFDeriv ℝ 3 ψ (x,z)‖ ≤ 704643072*(q A K)⁻¹^5*a A K := by
    rw [hψ]
    exact VisitFreshLiteralThird.actual_initial_third hA hK hdy hCut hk hU hSC hLip x₀ hmode v hv (x,z)
  have hh := hj.2 x z
  refine hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (Nat.cast_nonneg _)))
  calc 2*‖iteratedFDeriv ℝ 3 ψ (x,z)‖ ≤ 2*(704643072*(q A K)⁻¹^5*a A K) :=
         mul_le_mul_of_nonneg_left hthird (by norm_num)
       _ = _ := by ring
#print axioms actual_initial_log_hessian
end
end ColdStartV13.VisitFreshScheduledHessian