import ColdStartV13.ObservationVelocity
import ColdStartV13.GaussianHilbertSchmidt
import ColdStartV13.HeatGapSmoothing

/-! Center-free Gaussian contraction for the actual one-row material force
jet. The apparent large intercept W + (r*g)·f is a conditional Gaussian noise
mark. Orthogonal tests cost their Hilbert--Schmidt norm, not the dimension. -/
namespace ColdStartV13.VisitInitialGainScore
open MeasureTheory ProbabilityTheory Set Filter InnerProductSpace
open ColdStartV13.GaussianObservation ColdStartV13.ObservationVelocity
open ColdStartV13.GaussianConvolution ColdStartV13.ForceMixing ColdStartV13.GibbsCurvature
open scoped ProbabilityTheory NNReal ENNReal
noncomputable section
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
local instance : CompleteSpace V := FiniteDimensional.complete ℝ V

def noiseMark (x : E) (r g : ℝ) (p : E×E) : E :=
  p.1-g • conditionalVelocityIntegrand x r g p.1 p.2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem noiseMark_path (x : E) {r g : ℝ} (hr : 0<r) (hg : g^2<1) (p : E×E) :
    noiseMark x r g (rawObservation x r g p,p.1) = (gainScale g)⁻¹ • p.2 := by
  rw [noiseMark,← rawVelocity_eq_conditionalIntegrand x hr hg]
  unfold rawObservation rawVelocity
  change (g/r) • (p.1-x) + gainScale g • p.2 - g • ((1/r) • (p.1-x) - (g/gainScale g) • p.2) = _
  rw [smul_sub g,smul_smul,smul_smul,show g*(1/r)=g/r by ring]
  rw [show ∀ w u v : E, w+u-(w-v)=u+v by intros; abel,← add_smul]
  congr 1
  have h := gainScale_sq hg
  field_simp [(gainScale_pos hg).ne']
  nlinarith

/-- A pointwise (every displayed observation, not just almost everywhere)
identification of the centered Lagrangian score with a conditional noise. -/
theorem posterior_noise_barycenter {F : E→ℝ} (hF : ContDiff ℝ 1 F)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun a => Real.exp (-F a)) (volume : Measure E))
    (x : E) {r g : ℝ} (hr : 0<r) (hg : g^2<1) (z : E) :
    let μ := gibbs F
    letI : IsProbabilityMeasure μ := gibbs_probability hZ
    let s := gainScale g
    let K := shiftedPosteriorKernel μ x r g s
    (∫ a, noiseMark x r g (z,a) ∂K z) =
      z+(r*g) • meanForce μ F (r*s) (shiftedCenter x r g z) := by
  intro μ s K
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  let : IsMarkovKernel K := shiftedPosteriorKernel_markov μ x g hr (gainScale_pos hg)
  have ha : Integrable (id : E→E) (K z) := by
    rw [show K z = posterior μ (r*s) (shiftedCenter x r g z) from shiftedPosteriorKernel_apply ..]
    let : IsProbabilityMeasure (posterior μ (r*s) (shiftedCenter x r g z)) := (PosteriorMoments.position_memLp μ (mul_pos hr (gainScale_pos hg)) _).1
    exact (PosteriorMoments.position_memLp μ (mul_pos hr (gainScale_pos hg)) _).2.integrable (by norm_num)
  have hV : Integrable (conditionalVelocityIntegrand x r g z) (K z) :=
    ((ha.sub (integrable_const x)).smul _).sub (integrable_const _)
  change (∫ a, z - g • conditionalVelocityIntegrand x r g z a ∂K z) = _
  have hz : Integrable (fun _ : E => z) (K z) := integrable_const _
  have hv : Integrable (fun a => g • conditionalVelocityIntegrand x r g z a) (K z) := hV.smul g
  rw [integral_sub hz hv,integral_const,probReal_univ,one_smul,
    integral_smul,scalar_gain_velocity_posterior hF hL hZ x hr hg,smul_smul]
  rw [show g*(-r) = -(r*g) by ring,neg_smul,sub_neg_eq_add]

set_option maxHeartbeats 1400000 in
/-- Sharp matrix-tested second moment on the true scalar observation law,
with any prior center or force intercept and every |g|<1. -/
theorem actual_gain_score_energy {F : E→ℝ} (hF : ContDiff ℝ 1 F)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun a => Real.exp (-F a)) (volume : Measure E))
    (x : E) {r g : ℝ} (hr : 0<r) (hg : g^2<1) (T : E→L[ℝ]V) :
    let μ := gibbs F
    let s := gainScale g
    let ν := (linearObservationJoint μ x r g s).fst
    let S := fun z => T (z+(r*g) • meanForce μ F (r*s) (shiftedCenter x r g z))
    MemLp S 2 ν ∧ (∫ z, ‖S z‖^2 ∂ν) ≤ s⁻¹^2*GaussianHilbertSchmidt.hsSq T := by
  intro μ s ν S
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  let : IsProbabilityMeasure (linearObservationJoint μ x r g s) := scalarObservation_probability μ x hr g s
  let : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  let K := shiftedPosteriorKernel μ x r g s
  let : IsMarkovKernel K := shiftedPosteriorKernel_markov μ x g hr (gainScale_pos hg)
  let η := posterior μ r x
  let : IsProbabilityMeasure η := (PosteriorMoments.position_memLp μ hr x).1
  let Γ := stdGaussian E
  let D := fun p : E×E => (rawObservation x r g p,p.1)
  let N := fun p : E×E => T (noiseMark x r g p)
  let Q := fun p : E×E => ‖N p‖^2
  have hm : Continuous D := by unfold D rawObservation; fun_prop
  have hN : Continuous N := by unfold N noiseMark conditionalVelocityIntegrand; fun_prop
  have hQ : StronglyMeasurable Q := (hN.norm.pow 2).stronglyMeasurable
  have hv : s^2+g^2=1 := by linarith [gainScale_sq hg]
  have hJ : ν ⊗ₘ K = (η.prod Γ).map D := by
    change ν ⊗ₘ K = linearObservationJoint μ x r g s
    rw [linearObservationJoint_factorizes μ x g hr (gainScale_pos hg) hv]
    unfold ν K
    rw [linearObservation_marginal μ x g hr (gainScale_pos hg) hv]
  have hQD (p : E×E) : Q (D p) = s⁻¹^2*‖T p.2‖^2 := by
    dsimp only [Q,N,D]
    rw [noiseMark_path x hr hg,map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have hT := T.comp_memLp' (show MemLp id 2 Γ from IsGaussian.memLp_two_id)
  have hIs : Integrable (fun z : E => ‖T z‖^2) Γ :=
    (memLp_two_iff_integrable_sq_norm hT.aestronglyMeasurable).1 hT
  have hI : Integrable Q (ν ⊗ₘ K) := by
    rw [hJ]
    refine (integrable_map_measure hQ.aestronglyMeasurable hm.measurable.aemeasurable).2 ?_
    simpa only [Function.comp_def,hQD] using (hIs.const_mul (s⁻¹^2)).comp_snd η
  have hE : (∫ p, Q p ∂ν ⊗ₘ K) = s⁻¹^2*GaussianHilbertSchmidt.hsSq T := by
    rw [hJ,integral_map hm.measurable.aemeasurable hQ.aestronglyMeasurable]
    simp_rw [hQD]
    rw [integral_const_mul,integral_prod (fun p : E×E => ‖T p.2‖^2) (hIs.comp_snd η)]
    simp [Γ,GaussianHilbertSchmidt.gaussian_hsSq]
  have hB (z : E) : MemLp (fun a => N (z,a)) 2 (K z) := by
    have ha : MemLp (id : E→E) 2 (K z) := by
      rw [show K z = posterior μ (r*s) (shiftedCenter x r g z) from shiftedPosteriorKernel_apply ..]
      exact (PosteriorMoments.position_memLp μ (mul_pos hr (gainScale_pos hg)) _).2
    have hVel : MemLp (conditionalVelocityIntegrand x r g z) 2 (K z) := ((ha.sub (memLp_const x)).const_smul (1/(r*(1-g^2)))).sub (memLp_const _)
    have hN₀ : MemLp (fun a => z - g • conditionalVelocityIntegrand x r g z a) 2 (K z) := (memLp_const z).sub (hVel.const_smul g)
    exact T.comp_memLp' hN₀
  have hSe (z : E) : S z = ∫ a, N (z,a) ∂K z := by
    have h := posterior_noise_barycenter hF hL hZ x hr hg z
    change (∫ a, noiseMark x r g (z,a) ∂K z) = _ at h
    rw [show S z = T (∫ a, noiseMark x r g (z,a) ∂K z) from congrArg T h.symm]
    symm
    apply T.integral_comp_comm
    have haL : MemLp id 2 (K z) := by
      rw [show K z = posterior μ (r*s) (shiftedCenter x r g z) from shiftedPosteriorKernel_apply ..]
      exact (PosteriorMoments.position_memLp μ (mul_pos hr (gainScale_pos hg)) _).2
    have ha := haL.integrable (by norm_num : (1:ℝ≥0∞)≤2)
    have hVel : Integrable (conditionalVelocityIntegrand x r g z) (K z) := ((ha.sub (integrable_const x)).smul (1/(r*(1-g^2)))).sub (integrable_const _)
    exact (integrable_const z).sub (hVel.smul g)
  have hS : StronglyMeasurable S := by
    rw [show S = fun z => ∫ a, N (z,a) ∂K z from funext hSe]
    exact hN.stronglyMeasurable.integral_kernel_prod_right'
  have hSq (z : E) : ‖S z‖^2 ≤ ∫ a, Q (z,a) ∂K z := by
    rw [hSe]
    exact HeatGapSmoothing.norm_integral_sq_le (hB z)
  have hi := hI.integral_compProd
  have hSI : Integrable (fun z => ‖S z‖^2) ν := hi.mono' (hS.norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hSq z)
  refine ⟨(memLp_two_iff_integrable_sq_norm hS.aestronglyMeasurable).2 hSI,?_⟩
  exact (integral_mono hSI hi hSq).trans_eq ((Measure.integral_compProd hI).symm.trans hE)
end
end ColdStartV13.VisitInitialGainScore
