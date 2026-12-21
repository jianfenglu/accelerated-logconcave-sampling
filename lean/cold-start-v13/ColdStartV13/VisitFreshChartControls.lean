import ColdStartV13.VisitFreshLocalTaylor
import ColdStartV13.VisitFreshNativeLag
namespace ColdStartV13.VisitFreshChartControls
open ColdStartV13.VisitFreshPiola
open Set MeasureTheory ProbabilityTheory Real
open ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ComparisonTableBounds ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitArrayConditioning
open ColdStartV13.ComparisonMomentStep ColdStartV13.GainActualForwardClock
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.Precision
open ColdStartV13.VisitFreshInitialPricing ColdStartV13.VisitFreshRootHigher ColdStartV13.VisitRootMomentumInverse
open ColdStartV13.VisitFreshInitialLogPrices ColdStartV13.VisitFreshPullbackRadius ColdStartV13.VisitFreshSameTapeTaylor
open ColdStartV13.VisitFreshPullback ColdStartV13.GaussianObservation ColdStartV13.GaussianPosterior
open scoped NNReal ContDiff BigOperators
noncomputable section
private local instance {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    NormedAddCommGroup (X→L[ℝ]Y) := ContinuousLinearMap.toNormedAddCommGroup
private local instance {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    NormedSpace ℝ (X→L[ℝ]Y) := ContinuousLinearMap.toNormedSpace

theorem initial_control {d A K s : ℕ} {κ : ℝ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : Space d→ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U) (hU : ContDiff ℝ 1 U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀ : Space d) (hmode : ∀ x, U x₀≤U x)
    (v : ℝ) (hv : v∈Icc (0:ℝ) 1) (θ : Space d→Space d≃ᵐSpace d) :
    let p := s*A
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hA hK hdy hCut).1
    (∀ x z, θ x z=z-∑ i,primitiveWeight p hp v i • F.force (rootRadius p i) (F.rootSolve x z i)) →
    let ψ := fun z : Space d×Space d=>θ z.1 z.2
    ContDiff ℝ 3 ψ ∧ ∀ z, 0<(jac ψ z).det ∧ ‖Ring.inverse (jac ψ z)‖≤2 ∧ ‖fderiv ℝ ψ z‖≤3 := by
  intro p F hp ht ψ
  obtain ⟨e,he,_,h3,_⟩ := actual_initial_momentum_diffeomorphism_three (depth:=0) hA hK hdy hCut hk hSC hU hLip x₀ hmode v hv
  obtain ⟨e',he',hP⟩ := actual_root_price hA hK hdy hCut hk hSC hU hLip x₀ hmode v hv
  have ee : e=e' := by funext x;ext1 z;exact (he x z).trans (he' x z).symm
  subst e'
  have heq : ψ=(fun y : Space d×Space d=> e y.1 y.2) := funext fun y=>(ht y.1 y.2).trans (he y.1 y.2).symm
  rw [heq]
  have ha1 : a A K ≤ 1 := by
    have h := scheduled_row_inputs hA hK hdy hCut
    exact pow_le_one₀ h.2.1.le (h.2.2.1.trans (by norm_num))
  have hd := h3.differentiable (by norm_num : (3:ℕ∞ω)≠0)
  refine ⟨h3,fun z=>?_⟩
  have hb := VisitFreshSlopeBudget.actual_slope_budget
    (fun y : Space d×Space d => e y.1 y.2) hd
    (fun x z x' z' => ((hP x z x' z').1).trans (mul_le_mul_of_nonneg_right ha1 (by positivity))) z.1 z.2
  rw [jac_eq_fibre _ hd z]
  exact ⟨(VisitFreshSlopeBudget.det_and_inverse hb.1).1,(VisitFreshSlopeBudget.det_and_inverse hb.1).2,hb.2⟩
#print axioms initial_control
end
end ColdStartV13.VisitFreshChartControls

