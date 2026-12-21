import ColdStartV13.ForceMixing
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Genuine scalar observation velocity

Differentiate the raw affine Gaussian observation and integrate its
instantaneous velocity under the actual conditional law. This identifies
the Eulerian velocity in v13 Eq. (transport); construction and global
uniqueness of the nonlinear transport flow are separate.
-/
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
open ColdStartV13.GaussianObservation ColdStartV13.ForceMixing
open ColdStartV13.Reuse.Samplinglib.GaussianConvolutionRegularity
open scoped NNReal ProbabilityTheory

namespace ColdStartV13.ObservationVelocity

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

def gainScale (g : ℝ) : ℝ := Real.sqrt (1-g^2)

def rawObservation (x : E) (r g : ℝ) (p : E × E) : E :=
  (g/r) • (p.1-x) + gainScale g • p.2

def rawVelocity (x : E) (r g : ℝ) (p : E × E) : E :=
  (1/r) • (p.1-x) - (g/gainScale g) • p.2

def conditionalVelocityIntegrand (x : E) (r g : ℝ) (z a : E) : E :=
  (1/(r*(1-g^2))) • (a-x) - (g/(1-g^2)) • z

theorem gainScale_pos {g : ℝ} (hg : g^2 < 1) : 0 < gainScale g :=
  Real.sqrt_pos.mpr (sub_pos.mpr hg)

theorem gainScale_sq {g : ℝ} (hg : g^2 < 1) : gainScale g ^ 2 = 1-g^2 :=
  Real.sq_sqrt (sub_nonneg.mpr hg.le)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem rawObservation_hasDerivAt (x : E) (r : ℝ) {g : ℝ} (hg : g^2 < 1) (p : E × E) :
    HasDerivAt (fun b => rawObservation x r b p) (rawVelocity x r g p) g := by
  have hG : HasDerivAt (fun b : ℝ => b/r) (1/r) g :=
    (hasDerivAt_id g).div_const r
  have hh : HasDerivAt (fun b : ℝ => 1-b^2) (-(2*g)) g := by
    simpa using ((hasDerivAt_id g).pow 2).const_sub (1:ℝ)
  have hs : HasDerivAt gainScale (-g/gainScale g) g := by
    unfold gainScale
    convert hh.sqrt (sub_ne_zero.mpr (ne_of_gt hg)) using 1
    field_simp
  have ht := (hG.smul_const (p.1-x)).add (hs.smul_const p.2)
  change HasDerivAt ((fun b => (b/r) • (p.1-x)) + (fun b => gainScale b • p.2)) _ _
  simpa only [rawVelocity, sub_eq_add_neg, neg_div, neg_smul] using ht

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem rawVelocity_eq_conditionalIntegrand (x : E) {r g : ℝ}
    (hr : 0 < r) (hg : g^2 < 1) (p : E × E) :
    rawVelocity x r g p = conditionalVelocityIntegrand x r g
      (rawObservation x r g p) p.1 := by
  have hs := gainScale_sq hg
  have hs0 := (gainScale_pos hg).ne'
  have hh := (sub_pos.mpr hg).ne'
  unfold rawVelocity conditionalVelocityIntegrand rawObservation
  rw [smul_add, smul_smul, smul_smul]
  have h₁ : 1/r = 1/(r*(1-g^2)) - g/(1-g^2)*(g/r) := by
    field_simp
  have h₂ : g/gainScale g = g/(1-g^2)*gainScale g := by
    field_simp
    rw [hs]
  rw [h₁, h₂, sub_smul]
  abel

private theorem position_mean_sub (μ : Measure E) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) (x : E) :
    (∫ a, a ∂posterior μ r x) - x = -(r^2) • gradient (smoothedPotential μ r) x := by
  have hC : 0 < ((Real.sqrt (2*Real.pi*r^2))⁻¹)^Module.finrank ℝ E := by positivity
  apply (toDual ℝ E).injective
  ext v
  rw [toDual_apply_apply, toDual_apply_apply, real_inner_smul_left]
  have hd := congrFun (@toDual_comp_gradient ℝ E _ _ _ _ (smoothedPotential μ r)) x
  change toDual ℝ E (gradient (smoothedPotential μ r) x) = _ at hd
  have hv := congrArg (fun L : E →L[ℝ] ℝ => L v) hd
  rw [toDual_apply_apply] at hv
  rw [hv]
  have ht := (gaussian_convolution_derivatives μ (sq_pos_of_pos hr) hC).2.1 x v
  change fderiv ℝ (smoothedPotential μ r) x v =
    inner ℝ (x - ∫ a, a ∂posterior μ r x) v / r^2 at ht
  rw [ht, inner_sub_left, inner_sub_left]
  field_simp
  ring

/-- The exact conditional mean of the raw observation derivative.
The kernel is the one identified from the actual linear observation joint
in Eq. (obs). This uses a constant-test integration by parts and Tweedie,
not differentiation of an asserted transport law. -/
theorem scalar_gain_velocity_posterior {F : E → ℝ} (hF : ContDiff ℝ 1 F)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun a => Real.exp (-F a)) (volume : Measure E))
    (x : E) {r g : ℝ} (hr : 0 < r) (hg : g^2 < 1) (z : E) :
    let μ := gibbs F
    letI : IsProbabilityMeasure μ := gibbs_probability hZ
    let s := gainScale g
    (∫ a, conditionalVelocityIntegrand x r g z a ∂shiftedPosteriorKernel μ x r g s z) =
      -r • meanForce μ F (r*s) (shiftedCenter x r g z) := by
  intro μ s
  have : IsProbabilityMeasure μ := gibbs_probability hZ
  have hs := gainScale_pos hg
  have ht : 0 < r*s := mul_pos hr hs
  have hs2 : s^2 = 1-g^2 := gainScale_sq hg
  let y := shiftedCenter x r g z
  let q := posterior μ (r*s) y
  have hq := PosteriorMoments.position_memLp μ ht y
  have : IsProbabilityMeasure q := hq.1
  have hi : Integrable (fun a : E => a) q := hq.2.integrable (by norm_num)
  have hj : Integrable (fun a => a-x) q := hi.sub (integrable_const x)
  rw [shiftedPosteriorKernel_apply]
  change (∫ a, conditionalVelocityIntegrand x r g z a ∂q) = _
  unfold conditionalVelocityIntegrand
  have hjs : Integrable (fun a => (1/(r*(1-g^2))) • (a-x)) q := hj.smul _
  rw [integral_sub hjs (integrable_const _),
    integral_smul, integral_sub hi (integrable_const x), integral_const, integral_const,
    probReal_univ, one_smul, one_smul]
  have hforce := meanForce_eq_gradient_smoothed hF hL hZ ht y
  change meanForce μ F (r*s) y = _ at hforce
  have hpos := position_mean_sub μ ht y
  rw [← hforce] at hpos
  have hshift : (∫ a, a ∂q) - x = -((r*s)^2) • meanForce μ F (r*s) y + (r*g) • z := by
    change (∫ a, a ∂q) - y = _ at hpos
    rw [← hpos]
    have hy : y = x + (r*g) • z := rfl
    rw [hy]
    abel
  rw [hshift, smul_add, smul_smul, smul_smul]
  change _ = -r • meanForce μ F (r*s) y
  rw [show 1/(r*(1-g^2)) * -((r*s)^2) = -r from by
    rw [mul_pow, hs2]
    field_simp [(sub_pos.mpr hg).ne', hr.ne'],
    show 1/(r*(1-g^2))*(r*g) = g/(1-g^2) from by field_simp]
  abel


/-- Reconstruct the weak continuity equation for the genuine one-row
observation by differentiating bounded C¹ tests with bounded derivative.
The domination uses the actual posterior position moment and the Gaussian
noise moment. No differentiability of a pre-assumed transported density is used. -/
theorem scalar_gain_weak_velocity {F : E → ℝ} (hF : ContDiff ℝ 1 F)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun a => Real.exp (-F a)) (volume : Measure E))
    (x : E) {r g : ℝ} (hr : 0 < r) (hg : g^2 < 1)
    (φ : E → ℝ) (hφ : ContDiff ℝ 1 φ) {B C : ℝ}
    (hB : ∀ z, ‖φ z‖ ≤ B) (hC : ∀ z, ‖fderiv ℝ φ z‖ ≤ C) :
    let μ := gibbs F
    let s := gainScale g
    let ν := (linearObservationJoint μ x r g s).fst
    HasDerivAt
      (fun b => ∫ z, φ z ∂(linearObservationJoint μ x r b (gainScale b)).fst)
      (∫ z, fderiv ℝ φ z (-r • meanForce μ F (r*s) (shiftedCenter x r g z)) ∂ν) g := by
  intro μ s ν
  have : IsProbabilityMeasure μ := gibbs_probability hZ
  let p := posterior μ r x
  let J := linearObservationJoint μ x r g s
  let G := stdGaussian E
  let source := p.prod G
  have hpm := PosteriorMoments.position_memLp μ hr x
  have : IsProbabilityMeasure p := hpm.1
  have : IsProbabilityMeasure J := scalarObservation_probability μ x hr g s
  let c := fun b : ℝ => b/gainScale b
  let S := {b : ℝ | b^2 < 1 ∧ ‖c b‖ < ‖c g‖+1}
  have hc : ContinuousAt c g := continuousAt_id.div
    ((continuous_const.sub (continuous_id.pow 2)).continuousAt.sqrt)
    (gainScale_pos hg).ne'
  have hS : S ∈ nhds g :=
    ((continuous_id.pow 2).continuousAt.eventually_lt continuousAt_const hg).and
      (hc.norm.eventually_lt continuousAt_const (by linarith))
  let T := fun b : ℝ => fun p : E × E => φ (rawObservation x r b p)
  let T' := fun b : ℝ => fun p : E × E =>
    fderiv ℝ φ (rawObservation x r b p) (rawVelocity x r b p)
  have hR (b : ℝ) : Continuous (rawObservation x r b) := by unfold rawObservation; fun_prop
  have hV (b : ℝ) : Continuous (rawVelocity x r b) := by unfold rawVelocity; fun_prop
  have hφ' := (contDiff_one_iff_fderiv.mp hφ).2
  have hT (b : ℝ) : Continuous (T b) := hφ.continuous.comp (hR b)
  have hT' (b : ℝ) : Continuous (T' b) := by
    unfold T'
    exact (hφ'.comp (hR b)).clm_apply (hV b)
  have hAint : Integrable (fun a : E => a) p := hpm.2.integrable (by norm_num)
  have hA : Integrable (fun p : E × E => p.1-x) source := by
    have hA : Integrable (fun a : E => a-x) (source.fst) := by
      change Integrable _ (p.prod G).fst
      rw [Measure.fst_prod]
      exact hAint.sub (integrable_const x)
    exact hA.comp_measurable measurable_fst
  have hG : Integrable (fun p : E × E => p.2) source := by
    have hG : Integrable (id : E → E) (source.snd) := by
      change Integrable _ (p.prod G).snd
      rw [Measure.snd_prod]
      exact IsGaussian.integrable_id
    exact hG.comp_measurable measurable_snd
  let bound := fun p : E × E => C * (‖1/r‖ * ‖p.1-x‖ + (‖c g‖+1) * ‖p.2‖)
  have hb : Integrable bound source :=
    ((hA.norm.const_mul _).add (hG.norm.const_mul _)).const_mul _
  have hbound (a : E × E) (b : ℝ) (hb : b ∈ S) : ‖T' b a‖ ≤ bound a := by
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have hcb : ‖c b‖ ≤ ‖c g‖ + 1 := hb.2.le
    change ‖fderiv ℝ φ (rawObservation x r b a) (rawVelocity x r b a)‖ ≤ _
    refine ((fderiv ℝ φ (rawObservation x r b a)).le_opNorm _).trans ?_
    refine (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left ?_ hC0)
    unfold rawVelocity
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcb (norm_nonneg a.2))
  have hdiff (a : E × E) (b : ℝ) (hb : b ∈ S) : HasDerivAt (fun t => T t a) (T' b a) b :=
    ((contDiff_one_iff_fderiv.mp hφ).1 (rawObservation x r b a)).hasFDerivAt.comp_hasDerivAt b
      (rawObservation_hasDerivAt x r hb.1 a)
  have hbase : Integrable (T g) source :=
    (integrable_const B).mono' (hT g).stronglyMeasurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun a => hB (rawObservation x r g a))
  have hD := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := source)
    (F := T) (F' := T') (bound := bound) hS
    (Filter.Eventually.of_forall fun b => (hT b).stronglyMeasurable.aestronglyMeasurable)
    hbase (hT' g).stronglyMeasurable.aestronglyMeasurable
    (Filter.Eventually.of_forall hbound) hb (Filter.Eventually.of_forall hdiff)
  have hjoint (b : ℝ) :
      (linearObservationJoint μ x r b (gainScale b)).fst = source.map (rawObservation x r b) := by
    unfold linearObservationJoint Measure.fst
    rw [Measure.map_map measurable_fst (by unfold channelMean; fun_prop)]
    rfl
  have hTest (b : ℝ) :
      (∫ z, φ z ∂(linearObservationJoint μ x r b (gainScale b)).fst) = ∫ a, T b a ∂source := by
    rw [hjoint b, integral_map (hR b).measurable.aemeasurable hφ.continuous.stronglyMeasurable.aestronglyMeasurable]
  have hout := hD.2.congr_of_eventuallyEq (Filter.Eventually.of_forall hTest)
  let κ := shiftedPosteriorKernel μ x r g s
  have hs := gainScale_pos hg
  have hs2 := gainScale_sq hg
  have hvar : s^2+g^2=1 := by dsimp [s]; linarith
  have : IsMarkovKernel κ := shiftedPosteriorKernel_markov μ x g hr hs
  have hJ : J = ν ⊗ₘ κ := by
    change _ = (linearObservationJoint μ x r g s).fst ⊗ₘ _
    rw [linearObservation_marginal μ x g hr hs hvar]
    exact linearObservationJoint_factorizes μ x g hr hs hvar
  let f := fun p : E × E => fderiv ℝ φ p.1 (conditionalVelocityIntegrand x r g p.1 p.2)
  have hfm : Continuous f := (hφ'.comp continuous_fst).clm_apply
    (by unfold conditionalVelocityIntegrand; fun_prop)
  let K := fun a : E × E => (rawObservation x r g a,a.1)
  have hK : Measurable K := (hR g).measurable.prodMk measurable_fst
  have hJT : J = source.map K := rfl
  have hEq : T' g = f ∘ K := by
    funext a
    unfold T' f K
    rw [Function.comp_apply, rawVelocity_eq_conditionalIntegrand x hr hg a]
  have hfi : Integrable f J := by
    rw [hJT]
    exact (integrable_map_measure hfm.stronglyMeasurable.aestronglyMeasurable hK.aemeasurable).mpr
      (hEq ▸ hD.1)
  have hstep : (∫ a, T' g a ∂source) = ∫ z, fderiv ℝ φ z
      (-r • meanForce μ F (r*s) (shiftedCenter x r g z)) ∂ν := by
    rw [hEq]
    change (∫ a, f (K a) ∂source) = _
    rw [← integral_map hK.aemeasurable hfm.stronglyMeasurable.aestronglyMeasurable,
      ← hJT, hJ, Measure.integral_compProd (hJ ▸ hfi)]
    apply integral_congr_ae
    filter_upwards with z
    have hp := PosteriorMoments.position_memLp μ (mul_pos hr hs) (shiftedCenter x r g z)
    have : IsProbabilityMeasure (κ z) := inferInstance
    have hpos : Integrable (fun a : E => a) (κ z) := by
      unfold κ
      rw [shiftedPosteriorKernel_apply]
      have := hp.1
      exact hp.2.integrable (by norm_num)
    have hi : Integrable (fun a => conditionalVelocityIntegrand x r g z a) (κ z) := by
      unfold conditionalVelocityIntegrand
      exact ((hpos.sub (integrable_const x)).smul _).sub (integrable_const _)
    change (∫ a, fderiv ℝ φ z (conditionalVelocityIntegrand x r g z a) ∂κ z) = _
    rw [(fderiv ℝ φ z).integral_comp_comm hi,
      scalar_gain_velocity_posterior hF hL hZ x hr hg z]
  rwa [hstep] at hout

end
end ColdStartV13.ObservationVelocity
