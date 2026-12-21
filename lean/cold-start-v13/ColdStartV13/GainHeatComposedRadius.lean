import ColdStartV13.GainHeatRadiusBound
import ColdStartV13.GainHeatNormalizedOperator

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace Finset
open scoped Topology NNReal
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.RelativeDeBruijn ColdStartV13.GainHeatHessian
open ColdStartV13.GainHeatRadiusBound ColdStartV13.GainHeatNormalizedOperator
open ColdStartV13.GaussianObservation ColdStartV13.GaussianConvolution
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.V13PosteriorForce (observationHessian)

namespace ColdStartV13.GainHeatComposedRadius

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private local instance : NormedAddCommGroup (V ι→L[ℝ]V ι) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (V ι→L[ℝ]V ι) := ContinuousLinearMap.toNormedSpace

set_option maxHeartbeats 1400000 in
/-- Tested expected bound for the actual first (radius-bearing) operator
inside the mixed gain jet, with right composition by a bounded center
read. No derivative of the right-hand multiplier enters the estimate. -/
theorem v13_gain_radius_composed_tested_bound
    {U : V ι→ℝ} {κ a r t : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (ht : 0 < t) (ht1 : t < 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x, U x₀ ≤ U x) (x w : V ι)
    (B : V ι→V ι→L[ℝ]V ι) {K : ℝ} (hK : 0 ≤ K) (hB : ∀ z, ‖B z‖ ≤ K) :
    let F := scaledPotential U a
    let μ := gibbs F
    let f := meanForce μ F
    let s := Real.sqrt (1-t^2)
    let ρ := r*s
    let c := r*t
    let y := fun z => x+c • z
    let dy := fun z => r • z+c • (-r • f ρ (y z))
    let ν := (linearObservationJoint μ x r t s).fst
    let G := fun z => (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (ρ,y z) (-r*t/s,dy z)).comp
      (ContinuousLinearMap.inr ℝ ℝ (V ι))
    (∫ z, ‖ContinuousLinearMap.adjoint (r • (G z).comp (B z)) w‖^2 ∂ν) ≤
      (r^2*K^2) *
      (((2/t^2)*((1+c^2*a)*(c^2*(64*a/ρ^2))+c^4*(2304*a/ρ^4)) +
        (8*r^4*t^2)*a^3) * ∫ z, observationHessian F ρ (y z) w ∂ν) := by
  intro F μ f s ρ c y dy ν G
  let J := fun p : ℝ×V ι => fderiv ℝ (f p.1) p.2
  let C := fun z => fderiv ℝ J (ρ,y z) (-r*t/s,dy z)
  have hρ : 0 < ρ := mul_pos hr (Real.sqrt_pos.mpr (by nlinarith))
  have hF := ColdStartV13.GainActualForwardClock.actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 2
  have hE (z : V ι) : G z = C z := by
    have hP : (ρ,y z) ∈ Set.Ioi (0:ℝ) ×ˢ (Set.univ : Set (V ι)) := ⟨hρ,Set.mem_univ _⟩
    have hOpen : IsOpen (Set.Ioi (0:ℝ) ×ˢ (Set.univ : Set (V ι))) := isOpen_Ioi.prod isOpen_univ
    have hc : ContDiffAt ℝ 2 (Function.uncurry f) (ρ,y z) :=
      (hF (ρ,y z) hP).contDiffAt (hOpen.mem_nhds hP)
    exact (centerJacobian_derivative_eq_uncurry hc (-r*t/s,dy z)).symm
  let D := fun (i : ι) (z : V ι) => inner ℝ w (C z (basisDir i))
  let M := fun (i : ι) (z : V ι) =>
    (-r*t/s)*deriv (fun b => inner ℝ w (fderiv ℝ (f b) (y z) (basisDir i))) ρ +
      directional (hessEntry (smoothedPotential μ ρ) w (basisDir i)) (dy z) (y z)
  have hm : M = D := funext fun i => funext fun z =>
    (centerJacobian_test_derivative hk ha hρ hU hsc hLip x₀ hmode
      (y z) w (basisDir i) (-r*t/s) (dy z)).symm
  let β := (2/t^2)*((1+c^2*a)*(c^2*(64*a/ρ^2))+c^4*(2304*a/ρ^4)) + (8*r^4*t^2)*a^3
  have hD : (∀ i, Integrable (fun z => (M i z)^2) ν) ∧
      (∑ i, ∫ z, (M i z)^2 ∂ν) ≤ β * ∫ z, observationHessian F ρ (y z) w ∂ν :=
    v13_gain_radius_transport_tested_hs hk ha hr hr1 ht ht1 hU hsc hLip x₀ hmode x w
  rw [hm] at hD
  have hInt := integrated_tested_comp_bound hK hB hD.1
  have hOp (z : V ι) :
      ‖ContinuousLinearMap.adjoint (r • (G z).comp (B z)) w‖^2 =
        r^2 * ‖ContinuousLinearMap.adjoint ((C z).comp (B z)) w‖^2 := by
    rw [hE,map_smul,smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  simp_rw [hOp]
  rw [integral_const_mul]
  calc
    _ ≤ r^2 * (K^2 * ∑ i, ∫ z, (D i z)^2 ∂ν) :=
        mul_le_mul_of_nonneg_left hInt (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hD.2 (by positivity)

end
end ColdStartV13.GainHeatComposedRadius
