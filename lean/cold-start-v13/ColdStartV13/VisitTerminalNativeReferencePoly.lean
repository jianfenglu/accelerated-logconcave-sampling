import ColdStartV13.VisitHardPolynomialInputs
import ColdStartV13.VisitStackSmoothedPositionLogJet
namespace ColdStartV13.VisitTerminalNativeReferencePoly
open Set Real Metric MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GaussianConvolution (smoothedPotential)
open ColdStartV13.VisitHardPolynomialInputs (Poly C1Poly)
open ColdStartV13.GibbsCurvature (gibbs gibbs_probability)
open ColdStartV13.VisitStackSmoothedPositionLogJet (actual_position_log)
open private potential_eq_donor density_eq_exp_potential from ColdStartV13.HeatEquation
open scoped ContDiff NNReal
noncomputable section
set_option maxHeartbeats 750000
variable {I:Type*}[Fintype I][DecidableEq I]
local notation "X" => V I

omit [DecidableEq I] in
private theorem value_from_gradient (J:X→ℝ)(hJ:Differentiable ℝ J){B:ℝ}(hB:0≤B)
    (hD:∀x,‖fderiv ℝ J x‖≤B*(1+‖x‖)):Poly J:=by
  refine ⟨B+‖J 0‖,by positivity,2,?_⟩
  intro x
  let S:=closedBall (0:X) ‖x‖
  have hz:(0:X)∈S:=by simp [S]
  have hx:x∈S:=by simp [S,mem_closedBall,dist_zero_right]
  have e(y:X)(hy:y∈S):‖fderiv ℝ J y‖≤B*(1+‖x‖):=by
    have h:‖y‖≤‖x‖:=by simpa only [S,mem_closedBall,dist_zero_right] using hy
    exact (hD y).trans (mul_le_mul_of_nonneg_left (add_le_add_right h 1) hB)
  have hd:=Convex.norm_image_sub_le_of_norm_fderiv_le (fun y _=>hJ y) e (convex_closedBall (0:X) ‖x‖) hz hx
  rw [sub_zero] at hd
  refine (norm_le_norm_sub_add (J x) (J 0)).trans ((add_le_add hd le_rfl).trans ?_)
  rw [add_mul]
  have h₁:1≤1+‖x‖:=by linarith [norm_nonneg x]
  have h₂:0≤1+‖x‖:=by linarith
  refine add_le_add ?_ (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ h₁))
  rw [pow_two,←mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hB h₂)

/-- Original smoothed reference on the retained Y, with actual integrable
Gibbs density and both polynomial fields demanded by the terminal frame. -/
theorem actual (F:X→ℝ){a:ℝ≥0}(ha:0<a)(hF:ContDiff ℝ 1 F)
    (hcv:ConvexOn ℝ univ F)(hL:LipschitzWith a (fderiv ℝ F))
    (hZ:Integrable (fun x=>exp (-F x)) volume){r:ℝ}(hr:0<r):
    let J:=smoothedPotential (gibbs F) r
    ContDiff ℝ ω J ∧ C1Poly J ∧ C1Poly (fderiv ℝ J) ∧
      Integrable (fun x=>exp (-J x)) volume:=by
  intro J
  obtain ⟨cJ,C,hC,jets⟩:=actual_position_log F ha hF hcv hL hZ hr 2
  have hJ:ContDiff ℝ ω J:=by
    have h:ContDiff ℝ ω (-(-J)):=cJ.neg
    rw [neg_neg] at h
    exact h
  have e(j:ℕ)(h₁:1≤j)(h₂:j≤2)(x:X):‖iteratedFDeriv ℝ j J x‖≤C*(1+‖x‖)^1:=by
    have H:=jets j h₁ h₂ x
    change ‖iteratedFDeriv ℝ j (-J) x‖≤_ at H
    simpa only [iteratedFDeriv_neg,Pi.neg_apply,norm_neg] using H
  have h1(x:X):‖fderiv ℝ J x‖≤C*(1+‖x‖):=by
    simpa only [norm_iteratedFDeriv_one,pow_one] using e 1 (by decide) (by decide) x
  have h2(x:X):‖fderiv ℝ (fderiv ℝ J) x‖≤C*(1+‖x‖)^1:=by
    simpa only [←norm_iteratedFDeriv_one (fderiv ℝ J),norm_iteratedFDeriv_fderiv] using e 2 (by decide) (by decide) x
  have DJ:Poly (fderiv ℝ J):=⟨C,by linarith,1,fun x=>by simpa only [pow_one] using h1 x⟩
  refine ⟨hJ,⟨hJ.of_le (by simp),value_from_gradient J (hJ.differentiable (by simp)) (by linarith) h1,DJ⟩,
    ⟨hJ.fderiv_right (m:=1) (by simp),DJ,⟨C,by linarith,1,h2⟩⟩,?_⟩
  let _:IsProbabilityMeasure (gibbs F):=gibbs_probability hZ
  have E:J=ColdStartV13.HeatEquation.potential (gibbs F) (r^2):=by
    rw [potential_eq_donor]
    rfl
  rw [E,←density_eq_exp_potential _ (sq_pos_of_pos hr)]
  exact ColdStartV13.HeatEquation.density_integrable_volume _ (sq_pos_of_pos hr)
end
end ColdStartV13.VisitTerminalNativeReferencePoly
#print axioms ColdStartV13.VisitTerminalNativeReferencePoly.actual
