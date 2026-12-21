import ColdStartV13.ModerateDecoderBlur
import ColdStartV13.HeatPosteriorUpper

/-!
# Pointwise terminal decoder estimate for the actual unit posterior

The only algorithm-specific input below is the quadratic coupling
certificate between the unsmoothed first leaf and the exact posterior.
-/

namespace ColdStartV13.ModerateDecoderLocal

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace Real
open ColdStartV13.ModerateDecoderGaussian ColdStartV13.ModerateDecoderBlur
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianPosterior ColdStartV13.HeatPosteriorUpper
open ColdStartV13.ProxEllipsoid ColdStartV13.TVTransfer
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem unitPosterior_objective (F : E → ℝ) (x : E) :
    posteriorPotential F 1 x = MoreauCurvature.objective F x := by
  funext y
  unfold posteriorPotential MoreauCurvature.objective
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem unitPosterior_gradient_lip {F : E → ℝ} (hF : Differentiable ℝ F)
    {a : ℝ≥0} (hG : LipschitzWith a (gradient F)) (x : E) :
    LipschitzWith (a+1) (gradient (posteriorPotential F 1 x)) := by
  rw [unitPosterior_objective]
  have h : gradient (MoreauCurvature.objective F x) = fun y => gradient F y + (y-x) :=
    funext (unit_objective_gradient hF x)
  rw [h]
  apply hG.add
  apply LipschitzWith.of_dist_le_mul
  intro p q
  simp only [dist_eq_norm,sub_sub_sub_cancel_right,NNReal.coe_one,one_mul,le_rfl]

theorem unitPosterior_blur_tv {F : E → ℝ} (hF : Differentiable ℝ F)
    (hconv : ConvexOn ℝ univ F) {a : ℝ≥0} (hG : LipschitzWith a (gradient F))
    (hI : Integrable (fun x => exp (-F x)) (volume : Measure E)) (x : E) {s : ℝ} (hs : 0 ≤ s) :
    let _ : IsProbabilityMeasure (gibbs F) := gibbs_probability hI
    let πx := posteriorKernel (gibbs F) 1 x
    eventTV (smooth πx s) πx ≤ s*√((1+(a:ℝ))*Module.finrank ℝ E)/2 := by
  intro _ πx
  let G := posteriorPotential F 1 x
  have hGd : Differentiable ℝ G := by
    unfold G
    rw [unitPosterior_objective]
    exact fun y => (unit_objective_derivative hF x y).differentiableAt
  have hGs : StrongConvexOn univ 1 G := by
    unfold G
    rw [unitPosterior_objective]
    exact unit_objective_strong hconv x
  have hGcv : ConvexOn ℝ univ G := hGs.convexOn (by intro r; dsimp only [Pi.zero_apply]; positivity)
  have hGcont := hGd.continuous
  have hGI : Integrable (fun y => exp (-G y)) (volume : Measure E) := by
    refine hI.mono' hGcont.neg.rexp.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact exp_le_exp.mpr (by unfold G posteriorPotential; simp only [inv_one]; linarith [sq_nonneg ‖y-x‖])
  have hGl := unitPosterior_gradient_lip hF hG x
  have hGg := gradient_integrable_of_gibbs hGcont hGcv hGl hGI
  have hp : πx = gibbs G := by
    unfold πx G
    rw [posteriorKernel_apply]
    simpa only [Real.sqrt_one] using posterior_eq_gibbs_potential F hI (v:=1) one_pos x
  rw [hp]
  simpa only [NNReal.coe_add,NNReal.coe_one,add_comm (a:ℝ) 1] using blur_gibbs_tv hGd hGI hGl hGg hs

theorem pointwise_decoder_tv {F : E → ℝ} (hF : Differentiable ℝ F)
    (hconv : ConvexOn ℝ univ F) {a : ℝ≥0} (hG : LipschitzWith a (gradient F))
    (hI : Integrable (fun x => exp (-F x)) (volume : Measure E)) (x : E) {s : ℝ} (hs : 0 < s)
    (leaf : Measure E) [IsProbabilityMeasure leaf]
    (γ : Measure (E×E)) [IsProbabilityMeasure γ] (hle : γ.fst = leaf)
    (h2 : Integrable (fun w : E×E => ‖w.1-w.2‖^2) γ)
    (hc : (∫ w : E×E, ‖w.1-w.2‖^2 ∂γ) ≤ (s^2*(√(Module.finrank ℝ E : ℝ)+‖x‖))^2)
    (hp : let _ : IsProbabilityMeasure (gibbs F) := gibbs_probability hI
      γ.snd = posteriorKernel (gibbs F) 1 x) :
    let _ : IsProbabilityMeasure (gibbs F) := gibbs_probability hI
    eventTV (smooth leaf s) (posteriorKernel (gibbs F) 1 x) ≤
      s/2*(√(Module.finrank ℝ E : ℝ)+‖x‖+√((1+(a:ℝ))*Module.finrank ℝ E)) := by
  intro i
  let post := posteriorKernel (gibbs F) 1 x
  let : IsMarkovKernel (posteriorKernel (gibbs F) (1:ℝ)) := posteriorKernel_markov (gibbs F) one_pos
  let : IsProbabilityMeasure post := inferInstance
  let : IsProbabilityMeasure (smooth leaf s) := smooth_probability _ _
  let : IsProbabilityMeasure (smooth post s) := smooth_probability _ _
  have hCouple := coupling_decoder_bound leaf post γ hle hp hs (by positivity) h2 hc
  have hBlur := unitPosterior_blur_tv hF hconv hG hI x hs.le
  exact ((eventTV_triangle (smooth leaf s) (smooth post s) post).trans (add_le_add hCouple hBlur)).trans_eq (by ring)

end
end ColdStartV13.ModerateDecoderLocal
