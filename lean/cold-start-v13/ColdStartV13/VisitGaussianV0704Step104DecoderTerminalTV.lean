import ColdStartV13.VisitGaussianV0704Step91ExactPathNonexpansion
import ColdStartV13.VisitGaussianV0704Step93TerminalPosteriorDraw
import ColdStartV13.VisitGaussianV0704Step94DecoderSmoothTest
import ColdStartV13.ModerateDecoderLocal
import ColdStartV13.GainFieldLipschitz

open private ColdStartV13.V13PosteriorForce.scaled_strongConvexOn from ColdStartV13.V13PosteriorForce
namespace ColdStartV13.VisitGaussianV0704Step104DecoderTerminalTV
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature
open ColdStartV13.GaussianPosterior ColdStartV13.ModerateDecoderGaussian ColdStartV13.ModerateDecoderLocal
open ColdStartV13.TVTransfer ColdStartV13.GainFieldLipschitz
open ColdStartV13.VisitGaussianV0704Step92DecoderTestTelescope (TestClose advance)
open Set MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction NNReal ENNReal
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

/-- TV conversion at the original terminal decoder radius, after the
measured first-path comparison and actual Gaussian kernel telescope.
The moment assumption is only for the actual comparison center, not a
separately chosen ideal center or measurable family of W₂ optimizers. -/
theorem actual (C : Data d) [Nontrivial E] (hmode₀ : ∀ y,C.U 0≤C.U y)
    [IsProbabilityMeasure (gibbs (scaledPotential C.U C.a))]
    {r s : ℝ} (hr : 0<r) (hr₁ : r≤1) (hs : 0<s) (X : E)
    (μ ν ζ : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ζ]
    (hν : MemLp (id : E→E) 2 ν) {eCmp ePath : ℝ}
    (cmp : TestClose μ ν eCmp) (path : TestClose ν ζ ePath)
    (mix : posteriorKernel (gibbs (scaledPotential C.U C.a)) r ∘ₘ ζ=
      posteriorKernel (gibbs (scaledPotential C.U C.a)) 1 X) :
    eventTV (smooth μ s) (posteriorKernel (gibbs (scaledPotential C.U C.a)) 1 X)≤
      (eCmp + Real.sqrt (2*r^2*(d:ℝ)+r^4*C.a^2*(∫x,‖x‖^2 ∂ν)) + ePath)/(2*s)+
      s*Real.sqrt ((1+C.a)*(d:ℝ))/2 := by
  let F := scaledPotential C.U C.a
  let p := gibbs F
  let π := posteriorKernel p 1 X
  let K := posteriorKernel p r
  let a : ℝ≥0 := ⟨C.a,C.pars.1.le⟩
  let cost := 2*r^2*(d:ℝ)+r^4*C.a^2*(∫x,‖x‖^2 ∂ν)
  let : IsMarkovKernel K := posteriorKernel_markov p hr
  let : IsMarkovKernel (posteriorKernel p 1) := posteriorKernel_markov p one_pos
  let J := ν ⊗ₘ K
  let : IsProbabilityMeasure J := by unfold J;infer_instance
  let : IsProbabilityMeasure (smooth μ s) := smooth_probability μ s
  let : IsProbabilityMeasure (smooth ν s) := smooth_probability ν s
  let : IsProbabilityMeasure (smooth (K ∘ₘ ν) s) := smooth_probability (K ∘ₘ ν) s
  let : IsProbabilityMeasure (smooth π s) := smooth_probability π s
  have h1 := VisitGaussianV0704Step94DecoderSmoothTest.actual μ ν hs cmp
  obtain ⟨hf,ht,hI,hC⟩ := VisitGaussianV0704Step93TerminalPosteriorDraw.actual C hmode₀ hr ν hν
  have h2 : eventTV (smooth ν s) (smooth (K ∘ₘ ν) s)≤Real.sqrt cost/(2*s) := by
    have hI' : Integrable (fun w : E×E=>‖w.1-w.2‖^2) J := by simpa only [norm_sub_rev] using hI
    have hc : (∫ w : E×E,‖w.1-w.2‖^2 ∂J)≤cost := by simpa only [norm_sub_rev] using hC
    have H := gaussian_coupled_smoothing J Prod.fst Prod.snd measurable_fst measurable_snd hs hI'
    change eventTV (smooth J.fst s) (smooth J.snd s)≤_ at H
    rw [hf,ht] at H
    exact H.trans (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hc) (by positivity))
  have hPush : TestClose (K ∘ₘ ν) π ePath := by
    have hc (x : E) : TestClose (K x) (K x) 0 := by
      intro f L _ _
      simp only [sub_self,abs_zero,mul_zero,le_refl]
    have hLip (f : E→ᵇℝ) {L : ℝ≥0} (hL : 0<L) (hf : LipschitzWith L f) :
        LipschitzWith L (fun x=>∫y,f y ∂K x) := by
      refine LipschitzWith.of_dist_le_mul fun x y=>?_ 
      rw [dist_eq_norm,Real.norm_eq_abs,dist_eq_norm]
      have h := VisitGaussianV0704Step91ExactPathNonexpansion.posterior_test C hr hr₁ f hL hf x y
      simpa only [K,p,F,posteriorKernel_apply] using h
    have H := advance ν ζ K K path hc (fun f L hL hf=>hLip f hL hf)
    change K ∘ₘ ζ=π at mix
    simpa only [mix,add_zero] using H
  have h3 := VisitGaussianV0704Step94DecoderSmoothTest.actual (K ∘ₘ ν) π hs hPush
  have hκ : 0<C.κ⁻¹ := inv_pos.mpr (zero_lt_one.trans_le C.hk)
  have hZ : Integrable (fun z=>Real.exp (-F z)) volume :=
    scaled_integrable C.pars.1 (gibbs_integrable_of_mode hκ C.hsc C.hU.continuous C.x₀ C.hmode)
  have hF : ContDiff ℝ 1 F := C.hU.comp (show ContDiff ℝ 1 (fun z:E=>Real.sqrt C.a • z) by fun_prop)
  have hSC : StrongConvexOn univ (C.a*C.κ⁻¹) F :=
    ColdStartV13.V13PosteriorForce.scaled_strongConvexOn C.pars.1.le C.hsc
  have hL : LipschitzWith a (gradient F) :=
    lipschitz_scaled_gradient C.hU.differentiable_one C.hlip a
  have h4 : eventTV (smooth π s) π≤s*Real.sqrt ((1+C.a)*(d:ℝ))/2 := by
    have hm : 0≤C.a*C.κ⁻¹ := mul_nonneg C.pars.1.le hκ.le
    have h := unitPosterior_blur_tv hF.differentiable_one (hSC.convexOn (fun v=>mul_nonneg (div_nonneg hm (by norm_num)) (sq_nonneg v))) hL hZ X hs.le
    change eventTV (smooth π s) π≤s*Real.sqrt ((1+(a:ℝ))*(Module.finrank ℝ E:ℝ))/2 at h
    rw [finrank_euclideanSpace_fin] at h
    exact h
  refine (eventTV_triangle _ (smooth ν s) _).trans ?_
  have H := (eventTV_triangle (smooth ν s) (smooth (K ∘ₘ ν) s) π).trans
    (add_le_add h2 ((eventTV_triangle (smooth (K ∘ₘ ν) s) (smooth π s) π).trans (add_le_add h3 h4)))
  exact (add_le_add h1 H).trans_eq (by unfold cost;ring)

end
end ColdStartV13.VisitGaussianV0704Step104DecoderTerminalTV
#print axioms ColdStartV13.VisitGaussianV0704Step104DecoderTerminalTV.actual
