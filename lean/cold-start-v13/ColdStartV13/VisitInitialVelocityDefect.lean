import ColdStartV13.VisitActualTimeMaterialScore
namespace ColdStartV13.VisitInitialVelocityDefect
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.HeatEquation ColdStartV13.FisherHeatPointwise ColdStartV13.GaussianConvolution
open ColdStartV13.GainFieldLipschitz ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.Precision
open ColdStartV13.ComparisonTableBounds ColdStartV13.ScheduledComparisonLaw ColdStartV13.GainActualForwardClock
open ColdStartV13.VisitLiteralTimeVelocity ColdStartV13.VisitInitialReferencePDE
noncomputable section
set_option maxHeartbeats 600000
theorem smoothed_eq {d : ℕ} (P : Measure (Space d)) (v : ℝ) (hv : 0<v) :
    smoothedPotential P (√v) = fun z => -logDensity P v z := by
  funext z
  unfold smoothedPotential logDensity density prefactor normalizer weight
  rw [Real.sq_sqrt hv.le]
  simp_rw [norm_sub_rev z]

theorem actual_ref_force {d A K s : ℕ} {κ : ℝ}
    (hA : 90 ≤ A) (hK : 16 ≤ K) (hdy : K = 2^s) (hCut : A^2 ≤ K)
    {U : Space d → ℝ} (hk : 1 ≤ κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : Space d) (hmode : ∀ x, U x₀ ≤ U x) (v : ℝ) (hv : 0<v) (z : Space d) :
    let V := scaledPotential U (Precision.a A K)
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    gradient (logDensity (gibbs V) v) z = -F.force (√v) z := by
  intro V F
  let a := Precision.a A K
  have ha : 0<a := a_pos (A:=A) (K:=K) (by omega)
  have hZ := scaled_integrable ha (gibbs_integrable_of_mode
    (inv_pos.mpr (zero_lt_one.trans_le hk)) hSC hU.continuous x₀ hmode)
  let : IsProbabilityMeasure (gibbs V) := gibbs_probability hZ
  have hV : ContDiff ℝ 1 V := by
    change ContDiff ℝ 1 (U ∘ fun z : Space d => √a • z)
    exact hU.comp (contDiff_id.const_smul (√a))
  let c : NNReal := ⟨a,ha.le⟩
  have hL : LipschitzWith c (gradient V) := lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip c
  have he : F.force = meanForce (gibbs V) V := by
    unfold F posteriorFrame scheduledFrame
    generalize scheduled_row_inputs hA hK hdy hCut = c
    rcases c with ⟨_,_,_,_,_,_,_⟩
    rfl
  rw [he,meanForce_eq_gradient_smoothed hV hL hZ (Real.sqrt_pos.mpr hv),smoothed_eq _ _ hv]
  let h := logDensity (gibbs V) v
  have hd := ((logDensity_contDiff (gibbs V) hv 1).differentiable_one z).hasFDerivAt
  change (InnerProductSpace.toDual ℝ (Space d)).symm (fderiv ℝ h z) =
    -(InnerProductSpace.toDual ℝ (Space d)).symm (fderiv ℝ (fun y=>-h y) z)
  have heq : fderiv ℝ (fun y => -h y) z = -fderiv ℝ h z := hd.neg.fderiv
  rw [heq,map_neg,neg_neg]

theorem actual_array_defect {d A K s n : ℕ} {κ : ℝ}
    (hA : 90 ≤ A) (hK : 16 ≤ K) (hdy : K = 2^s) (hCut : A^2 ≤ K)
    {U : Space d → ℝ} (hk : 1 ≤ κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : Space d) (hmode : ∀ x, U x₀ ≤ U x) (t : ℝ) (ht : 0<1-t^2)
    (R : Space d→L[ℝ]ArraySpace n d) (e : State d n≃State d n) (y : State d n) :
    let V := scaledPotential U (Precision.a A K)
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hg := (scheduled_row_inputs hA hK hdy hCut).1
    let w := e.symm y
    let ff := fitted F hg t w.1 (R.adjoint w.2)
    let force := F.force (√(1-t^2)) (center R t y)
    let B := initVel (logDensity (gibbs V) (1-t^2)) R t y
    B = (0,-R force) ∧ ((0,-R ff) : State d n)-B = (0,R (force-ff)) := by
  intro V F hg w ff force B
  have hf := actual_ref_force hA hK hdy hCut hk hSC hU hLip x₀ hmode _ ht (center R t y)
  have hb : B = (0,-R force) := by
    change ((0 : Space d),R (gradient (logDensity (gibbs V) (1-t^2)) (center R t y)))=_
    rw [hf,map_neg]
  refine ⟨hb,?_⟩
  rw [hb,map_sub]
  apply Prod.ext
  · simp
  · change -R ff - -R force = R force-R ff
    abel
end
end ColdStartV13.VisitInitialVelocityDefect
#print axioms ColdStartV13.VisitInitialVelocityDefect.actual_array_defect
