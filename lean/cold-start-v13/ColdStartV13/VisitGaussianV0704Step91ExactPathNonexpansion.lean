import ColdStartV13.VisitGaussianV0704Step81GaussianTestAverage
import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.VisitGaussianV0704Step80TransportTest
import ColdStartV13.VisitGaussianV0704Step79ExactPosteriorPath
import ColdStartV13.V13PosteriorTransport

open private ColdStartV13.VisitGaussianV0704Step80TransportTest.integrable_bounded
  from ColdStartV13.VisitGaussianV0704Step80TransportTest
namespace ColdStartV13.VisitGaussianV0704Step91ExactPathNonexpansion
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature
open ColdStartV13.GaussianConvolution (posterior)
open ColdStartV13.GaussianPosterior
open ColdStartV13.V13PosteriorTransport
open ColdStartV13.VisitGaussianV0704Step79ExactPosteriorPath (step step_apply fromPrior)
open ColdStartV13.VisitGaussianV0704Step81GaussianTestAverage (eval bounded coe_bounded)
open scoped BoundedContinuousFunction NNReal ENNReal
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "γ" => stdGaussian E

/-- Decoder posterior transport applied directly to a bounded Lipschitz
test, including equal entering centers. The proof uses the exact
native posterior W₂ estimate and does not add a measurable selector. -/
theorem posterior_test (C : Data d) [Nontrivial E] {r : ℝ} (hr : 0<r) (hr1 : r≤1)
    (f : E→ᵇℝ) {L : ℝ≥0} (hL : 0<L) (hf : LipschitzWith L f) (x y : E) :
    let p := gibbs (scaledPotential C.U C.a)
    |(∫ z,f z ∂posterior p r x)-(∫ z,f z ∂posterior p r y)|≤(L:ℝ)*‖x-y‖ := by
  intro p
  by_cases h : x=y
  · subst y
    simp only [sub_self,abs_zero,norm_zero,mul_zero,le_refl]
  have hrD : 0<‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hU := scaled_integrable C.pars.1 (gibbs_integrable_of_mode
    (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode)
  let : IsProbabilityMeasure p := gibbs_probability hU
  let : IsMarkovKernel (posteriorKernel p r) := posteriorKernel_markov p hr
  let : IsProbabilityMeasure (posterior p r x) := by rw [←posteriorKernel_apply];infer_instance
  let : IsProbabilityMeasure (posterior p r y) := by rw [←posteriorKernel_apply];infer_instance
  have H := v13_posterior_transport_nonexpansion C.hk C.pars.1 hr hr1 C.hsc
    C.hU.differentiable_one C.hlip C.x₀ C.hmode x y
  exact VisitGaussianV0704Step80TransportTest.absolute _ _ f hL hf hrD (H.1.trans H.2)

private theorem expect_step (p : Measure E) [IsProbabilityMeasure p] {r g : ℝ} (hr : 0<r)
    (f : E→ᵇℝ) (x : E) :
    (∫ z,f z ∂step p r g x)=
      ∫ y,eval γ f ((1-g^2) • x) (g^2) (r*g*Real.sqrt (1-g^2)) y ∂posterior p r x := by
  let F := fun z : E×E=>(1-g^2) • x+g^2 • z.1+(r*g*Real.sqrt (1-g^2)) • z.2
  have hF : Measurable F := by unfold F;fun_prop
  let : IsMarkovKernel (posteriorKernel p r) := posteriorKernel_markov p hr
  let : IsProbabilityMeasure (posterior p r x) := by rw [←posteriorKernel_apply];infer_instance
  have hi : Integrable (fun z=>f (F z)) ((posterior p r x).prod γ) :=
    Integrable.of_bound (f.continuous.measurable.comp hF).aestronglyMeasurable ‖f‖
      (Filter.Eventually.of_forall fun z=>f.norm_coe_le_norm _)
  rw [step_apply p hr g x,VisitGaussianV0704Step79ExactPosteriorPath.law p x r g _ hr,
    integral_map hF.aemeasurable f.continuous.aestronglyMeasurable,integral_prod _ hi]
  rfl

/-- Each exact original center transition is nonexpansive on the
bounded Lipschitz tests used by the smoothed decoder readout. The
old-center contribution has coefficient 1-g²; the posterior
sample contribution has coefficient g² and the same Gaussian. -/
theorem step_test (C : Data d) [Nontrivial E]
    [IsProbabilityMeasure (gibbs (scaledPotential C.U C.a))] {r g : ℝ} (hr : 0<r) (hr1 : r≤1)
    (hg : |g|<1) (hg0 : g≠0)
    (f : E→ᵇℝ) {L : ℝ≥0} (hL : 0<L) (hf : LipschitzWith L f) :
    let p := gibbs (scaledPotential C.U C.a)
    LipschitzWith L (fun x=>∫z,f z ∂step p r g x) := by
  intro p
  let : IsMarkovKernel (posteriorKernel p r) := posteriorKernel_markov p hr
  have hg₂ : 0≤1-g^2 := by have h:=abs_lt.mp hg;nlinarith only [mul_pos (show 0<1-g by linarith) (show 0<1+g by linarith)]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let a := (1-g^2) • x
  let b := (1-g^2) • y
  let c := r*g*Real.sqrt (1-g^2)
  let F := bounded γ f hf a (g^2) c
  let G := bounded γ f hf b (g^2) c
  rw [expect_step p hr f x,expect_step p hr f y,dist_eq_norm,Real.norm_eq_abs,dist_eq_norm]
  change |(∫ z,F z ∂posterior p r x)-∫ z,G z ∂posterior p r y|≤_
  let : IsProbabilityMeasure (posterior p r x) := by rw [←posteriorKernel_apply];infer_instance
  have hGap : |(∫ z,F z ∂posterior p r x)-(∫ z,G z ∂posterior p r x)|≤
      (L:ℝ)*((1-g^2)*‖x-y‖) := by
    rw [←integral_sub (ColdStartV13.VisitGaussianV0704Step80TransportTest.integrable_bounded _ F)
      (ColdStartV13.VisitGaussianV0704Step80TransportTest.integrable_bounded _ G),←Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have H (z : E) : ‖F z-G z‖≤(L:ℝ)*((1-g^2)*‖x-y‖) := by
      rw [show ‖F z-G z‖=|eval γ f a (g^2) c z-eval γ f b (g^2) c z| from Real.norm_eq_abs _]
      have h := VisitGaussianV0704Step81GaussianTestAverage.shift γ f hf a b (g^2) c z z
      simpa only [sub_self,smul_zero,add_zero,a,b,←smul_sub,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg hg₂] using h
    have hNorm : Integrable (fun z=>‖F z-G z‖) (posterior p r x) :=
      ((ColdStartV13.VisitGaussianV0704Step80TransportTest.integrable_bounded (posterior p r x) F).sub
        (ColdStartV13.VisitGaussianV0704Step80TransportTest.integrable_bounded (posterior p r x) G)).norm
    simpa only [integral_const,probReal_univ,one_smul] using integral_mono hNorm (integrable_const _) H
  have hL' : 0<L*‖g^2‖₊ := by
    exact mul_pos hL (by exact_mod_cast (show 0<‖g^2‖ by simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg g)] using sq_pos_of_ne_zero hg0))
  have H := posterior_test C hr hr1 G hL' (VisitGaussianV0704Step81GaussianTestAverage.lip γ f hf b (g^2) c) x y
  have hB : ((L*‖g^2‖₊ : ℝ≥0):ℝ)=(L:ℝ)*g^2 := by
    simp only [NNReal.coe_mul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg g)]
  rw [hB] at H
  exact (abs_sub_le _ (∫ z,G z ∂posterior p r x) _).trans
    ((add_le_add hGap H).trans_eq (by ring))

end
end ColdStartV13.VisitGaussianV0704Step91ExactPathNonexpansion
#print axioms ColdStartV13.VisitGaussianV0704Step91ExactPathNonexpansion.posterior_test
#print axioms ColdStartV13.VisitGaussianV0704Step91ExactPathNonexpansion.step_test
