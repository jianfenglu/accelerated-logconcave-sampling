import ColdStartV13.GainFieldLipschitz
import ColdStartV13.ObservationVelocity
import ColdStartV13.VisitFreshPullback
open MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped NNReal ProbabilityTheory
namespace ColdStartV13.VisitFreshCentering
open GaussianObservation ForceMixing GibbsCurvature GaussianConvolution
open private gradient_lipschitz_of_bounds from ColdStartV13.GainFieldLipschitz
open private position_mean_sub from ColdStartV13.ObservationVelocity
open private gradient_lipschitz_memLp from ColdStartV13.ForceMixing
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
/-- Exact mean and integrability of the *genuine* scalar observation. -/
theorem scalar_observation_mean (μ : Measure E) [IsProbabilityMeasure μ]
    (x : E) {r : ℝ} (hr : 0 < r) (g s : ℝ) :
    let ν := (linearObservationJoint μ x r g s).fst
    Integrable (id : E → E) ν ∧
    (∫ z, z ∂ν) = -(r*g) • gradient (smoothedPotential μ r) x := by
  intro ν
  let q := posterior μ r x
  let γ := stdGaussian E
  let raw := fun z : E×E => (g/r) • (z.1-x) + s • z.2
  have hν : ν = (q.prod γ).map raw := by
    unfold ν linearObservationJoint Measure.fst
    rw [Measure.map_map measurable_fst (by unfold channelMean; fun_prop)]
    rfl
  have hq := PosteriorMoments.position_memLp μ hr x
  let : IsProbabilityMeasure q := hq.1
  have hpos : Integrable (fun z : E => z-x) q :=
    (hq.2.integrable (by norm_num)).sub (integrable_const x)
  have hγ : Integrable (id : E → E) γ := IsGaussian.integrable_id
  have hleft : Integrable (fun z : E×E => (g/r) • (z.1-x)) (q.prod γ) := (hpos.smul (g/r)).comp_fst γ
  have hright : Integrable (fun z : E×E => s • z.2) (q.prod γ) := (hγ.smul s).comp_snd q
  have hrm : Measurable raw := by unfold raw; fun_prop
  constructor
  · rw [hν]
    exact (integrable_map_measure measurable_id.aestronglyMeasurable hrm.aemeasurable).2 (hleft.add hright)
  · rw [hν, integral_map (f := (fun z : E => z)) hrm.aemeasurable (by fun_prop)]
    change (∫ z : E×E, (g/r) • (z.1-x) + s • z.2 ∂q.prod γ) = _
    rw [integral_add hleft hright,integral_smul,integral_smul,
      integral_fun_fst (fun z : E => z-x), integral_fun_snd (fun z : E => z),probReal_univ,one_smul,
      (show (∫ z, z ∂γ) = 0 from integral_id_stdGaussian)]
    simp only [probReal_univ, smul_zero,add_zero]
    have hqI : Integrable (fun z : E => z) q := hq.2.integrable (by norm_num)
    rw [integral_sub hqI (integrable_const x),integral_const,probReal_univ,one_smul]
    rw [show (∫ z, z ∂q)-x = _ from position_mean_sub μ hr x,smul_smul]
    congr 1
    field_simp
/-- Genuine Gibbs observation, original regularity C¹, with the exact first
two means needed before applying the inverse-chart adjoint. -/
theorem scalar_centered_inputs {F : E → ℝ} (hF : ContDiff ℝ 1 F)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun a => exp (-F a)) (volume : Measure E))
    (x : E) {r s g : ℝ} (hr : 0 < r) (hs : 0 < s) (hvar : s^2+g^2=1) :
    let μ := gibbs F
    let ν := (linearObservationJoint μ x r g s).fst
    let Q := fun z => meanForce μ F (r*s) (shiftedCenter x r g z)
    let Q₀ := meanForce μ F r x
    Integrable (id : E → E) ν ∧ Integrable Q ν ∧
      (∫ z, z ∂ν) = -(r*g) • Q₀ ∧ (∫ z, Q z ∂ν) = Q₀ := by
  intro μ ν Q Q₀
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  let : IsProbabilityMeasure (linearObservationJoint μ x r g s) := scalarObservation_probability μ x hr g s
  let κ := shiftedPosteriorKernel μ x r g s
  let : IsMarkovKernel κ := shiftedPosteriorKernel_markov μ x g hr hs
  have hbase : (ν ⊗ₘ κ).snd = posterior μ r x := by
    have hJ : linearObservationJoint μ x r g s = ν ⊗ₘ κ := by
      change _ = (linearObservationJoint μ x r g s).fst ⊗ₘ _
      rw [linearObservation_marginal μ x g hr hs hvar]
      exact linearObservationJoint_factorizes μ x g hr hs hvar
    rw [←hJ]
    exact scalarObservation_snd μ x r g s
  have hgrad : Integrable (gradient F) (ν ⊗ₘ κ).snd := by
    rw [hbase]
    have := (PosteriorMoments.position_memLp μ hr x).1
    exact (gradient_lipschitz_memLp μ hL hr x).integrable (by norm_num)
  have hQ := kernelMean_integrable ν κ hgrad
  have hm := integral_kernelMean ν κ hgrad
  have hk := shiftedPosteriorKernel_apply μ x r g s
  have he : kernelMean κ (gradient F) = Q := by
    funext z
    change (∫ a, gradient F a ∂shiftedPosteriorKernel μ x r g s z) = _
    rw [hk]
    rfl
  rw [he] at hQ hm
  have h := scalar_observation_mean μ x hr g s
  refine ⟨h.1,hQ,?_,?_⟩
  · change (∫ z, z ∂ν) = -(r*g) • meanForce (gibbs F) F r x
    rw [meanForce_eq_gradient_smoothed hF hL hZ hr x]
    exact h.2
  · rw [hbase] at hm
    exact hm
/-- The fixed-center reference, pulled back by the numerical inverse, has
the exact pre-adjoint vector mean (0, -Eσ A). No centering, integrability
or moment equality about the pulled law is assumed. -/
theorem scalar_preadjoint_mean {F : E → ℝ} (hF : ContDiff ℝ 1 F)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun a => exp (-F a)) (volume : Measure E))
    (x : E) {r s g : ℝ} (hr : 0 < r) (hs : 0 < s) (hvar : s^2+g^2=1)
    (Θ : E ≃ᵐ E) {K : ℝ≥0} (hinv : LipschitzWith K Θ.symm) :
    let μ := gibbs F
    let ν := (linearObservationJoint μ x r g s).fst
    let σ := ν.map Θ.symm
    let Q := fun z => meanForce μ F (r*s) (shiftedCenter x r g z)
    let Q₀ := meanForce μ F r x
    Integrable (id : E → E) σ ∧
    (∫ a, Q (Θ a) - Q₀ ∂σ) = 0 ∧
    (∫ a, Θ a-a+(r*g) • Q (Θ a) ∂σ) = -(∫ a, a ∂σ) := by
  intro μ ν σ Q Q₀
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  let : IsProbabilityMeasure (linearObservationJoint μ x r g s) := scalarObservation_probability μ x hr g s
  let : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (linearObservationJoint μ x r g s).fst)
  obtain ⟨hi,hq,hmean,ht⟩ := scalar_centered_inputs hF hL hZ x hr hs hvar
  have hi' : Integrable (fun z : E => Θ.symm z) ν := by
    refine ((integrable_const (‖Θ.symm 0‖:ℝ)).add (hi.norm.const_mul (K:ℝ))).mono' Θ.symm.measurable.aestronglyMeasurable ?_
    filter_upwards with z
    have h := hinv.dist_le_mul z 0
    simp only [dist_eq_norm,sub_zero] at h
    change ‖Θ.symm z‖ ≤ ‖Θ.symm 0‖ + K*‖z‖
    exact (norm_le_norm_add_norm_sub' (Θ.symm z) (Θ.symm 0)).trans (add_le_add le_rfl h)
  refine ⟨(integrable_map_equiv Θ.symm _).2 hi',?_,?_⟩
  · change (∫ a, Q (Θ a)-Q₀ ∂ν.map Θ.symm) = _
    rw [integral_map_equiv]
    simp only [MeasurableEquiv.apply_symm_apply]
    rw [integral_sub hq (integrable_const _),ht,integral_const,probReal_univ,one_smul,sub_self]
  · change (∫ a, Θ a-a+(r*g) • Q (Θ a) ∂ν.map Θ.symm) = -(∫ a, a ∂ν.map Θ.symm)
    rw [integral_map_equiv,integral_map_equiv]
    simp only [MeasurableEquiv.apply_symm_apply]
    have hsub : Integrable (fun z : E => z-Θ.symm z) ν := hi.sub hi'
    have hsm : Integrable (fun z => (r*g) • Q z) ν := hq.smul (r*g)
    have hi0 : Integrable (fun z : E => z) ν := hi
    rw [integral_add hsub hsm,integral_sub hi0 hi',integral_smul]
    change (∫ z, z ∂ν)-(∫ z, Θ.symm z ∂ν)+(r*g) • (∫ z, Q z ∂ν) = _
    rw [show (∫ z, z ∂ν) = -(r*g) • Q₀ from hmean, show (∫ z, Q z ∂ν)=Q₀ from ht]
    simp only [neg_smul]
    abel
omit [BorelSpace E] in
/-- Convert exact centering under the pulled law into the pointwise linear
growth bound, without evaluating the force at an unbounded center. -/
theorem deviation_from_mean (σ : Measure E) [IsProbabilityMeasure σ]
    (hi : Integrable (id : E → E) σ) (T : E → E) (hT : Integrable T σ)
    {K : ℝ≥0} (hK : LipschitzWith K T) (a : E) :
    ‖T a - ∫ z, T z ∂σ‖ ≤ K*(‖a‖ + ∫ z, ‖z‖ ∂σ) := by
  have hdiff : Integrable (fun z => T a - T z) σ := (integrable_const (T a)).sub hT
  have hmajor : Integrable (fun z : E => (K:ℝ)*(‖a‖+‖z‖)) σ :=
    ((integrable_const ‖a‖).add hi.norm).const_mul _
  calc
    _ = ‖∫ z, T a - T z ∂σ‖ := by rw [integral_sub (integrable_const _) hT,integral_const,probReal_univ,one_smul]
    _ ≤ ∫ z, ‖T a-T z‖ ∂σ := norm_integral_le_integral_norm _
    _ ≤ ∫ z : E, (K:ℝ)*(‖a‖+‖z‖) ∂σ := by
      apply integral_mono hdiff.norm hmajor
      intro z
      have h := hK.dist_le_mul a z
      simp only [dist_eq_norm] at h
      exact h.trans (mul_le_mul_of_nonneg_left (norm_sub_le a z) K.coe_nonneg)
    _ = _ := by
      rw [integral_const_mul,integral_add (integrable_const _) (show Integrable (fun z : E => ‖z‖) σ from hi.norm),
         integral_const,probReal_univ,smul_eq_mul,one_mul]
/-- Center-uniform bounds for the actual two components *before* the scalar
adjoint. The Lipschitz constant of the force is proved from the original
C¹ normalized potential. No bound at A=0 (or at the entering x) is assumed. -/
theorem v13_scalar_preadjoint_growth {U : E → ℝ} {κ b r s g : ℝ}
    (hk : 1 ≤ κ) (hb : 0 < b) (hr : 0 < r) (hr1 : r ≤ 1) (hs : 0 < s) (hvar : s^2+g^2=1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (x : E)
    (Θ : E ≃ᵐ E) {K H : ℝ≥0} (hΘ : LipschitzWith K Θ) (hinv : LipschitzWith H Θ.symm) (a : E) :
    let F := scaledPotential U b
    let μ := gibbs F
    let ν := (linearObservationJoint μ x r g s).fst
    let σ := ν.map Θ.symm
    let Q := fun z => meanForce μ F (r*s) (shiftedCenter x r g z)
    let m := ‖a‖ + ∫ z, ‖z‖ ∂σ
    let G := b*‖r*g‖*K
    ‖Q (Θ a)-meanForce μ F r x‖ ≤ G*m ∧
    ‖Θ a-a+(r*g) • Q (Θ a)‖ ≤ ‖a‖+(K+‖r*g‖*G)*m := by
  intro F μ ν σ Q m G
  have hk' := zero_lt_one.trans_le hk
  have hF : ContDiff ℝ 1 F := hU.comp (contDiff_const.smul contDiff_id)
  have hFL := GainFieldLipschitz.lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip (⟨b,hb.le⟩:ℝ≥0)
  have hZ := scaled_integrable hb (gibbs_integrable_of_mode (inv_pos.mpr hk') hsc hU.continuous x₀ hmode)
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  let : IsProbabilityMeasure (linearObservationJoint μ x r g s) := scalarObservation_probability μ x hr g s
  let : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (linearObservationJoint μ x r g s).fst)
  let : IsProbabilityMeasure σ := (Measure.isProbabilityMeasure_map_iff Θ.symm.measurable.aemeasurable).2 inferInstance
  have ht : 0 < r*s := mul_pos hr hs
  have hs1 : s ≤ 1 := by nlinarith only [sq_nonneg g,hvar,hs]
  have ht1 : r*s ≤ 1 := (mul_le_mul hr1 hs1 hs.le zero_le_one).trans_eq (by norm_num)
  have hcurv := SmoothGibbsCurvature.v13_normalized_posterior_curvature hk hb ht ht1 hsc
    (hU.differentiable one_ne_zero) hLip x₀ hmode
  have hGF := gradient_lipschitz_of_bounds (smoothedPotential_contDiff μ ht)
    (show 0 ≤ b/(κ+b) by positivity) hb.le hcurv.2.1
  let kQ : ℝ≥0 := ⟨b*‖r*g‖*(K:ℝ),by positivity⟩
  have hQ : LipschitzWith kQ (fun z => Q (Θ z)) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    have hQG (w : E) : Q w = gradient (smoothedPotential μ (r*s)) (shiftedCenter x r g w) :=
      meanForce_eq_gradient_smoothed hF hFL hZ ht _
    rw [hQG,hQG]
    have h := hGF.dist_le_mul (shiftedCenter x r g (Θ y)) (shiftedCenter x r g (Θ z))
    change dist _ _ ≤ b*dist _ _ at h
    have h1 : dist (shiftedCenter x r g (Θ y)) (shiftedCenter x r g (Θ z)) =
        ‖r*g‖*dist (Θ y) (Θ z) := by
      simp [shiftedCenter,dist_eq_norm,←smul_sub,norm_smul]
    rw [h1] at h
    change dist _ _ ≤ (b*‖r*g‖*K)*dist y z
    calc _ ≤ b*(‖r*g‖*dist (Θ y) (Θ z)) := h
         _ ≤ b*(‖r*g‖*(K*dist y z)) := by gcongr; exact hΘ.dist_le_mul _ _
         _ = _ := by ring
  obtain ⟨hi,hq,hmean,htower⟩ := scalar_centered_inputs hF hFL hZ x hr hs hvar
  obtain ⟨hiσ,_,_⟩ := scalar_preadjoint_mean hF hFL hZ x hr hs hvar Θ hinv
  have hqσ : Integrable (fun z => Q (Θ z)) σ := (integrable_map_equiv Θ.symm _).2 (by simpa [Function.comp_def] using hq)
  have hΘσ : Integrable (fun z => Θ z) σ := (integrable_map_equiv Θ.symm _).2 (by simpa [Function.comp_def] using (show Integrable (fun z : E => z) ν from hi))
  have hqmean : (∫ z, Q (Θ z) ∂σ) = meanForce μ F r x := by
    change (∫ z, Q (Θ z) ∂ν.map Θ.symm) = _
    rw [integral_map_equiv]; simpa only [MeasurableEquiv.apply_symm_apply] using htower
  have hΘmean : (∫ z, Θ z ∂σ) = -(r*g) • meanForce μ F r x := by
    change (∫ z, Θ z ∂ν.map Θ.symm) = _
    rw [integral_map_equiv]; simpa only [MeasurableEquiv.apply_symm_apply] using hmean
  have h1 := deviation_from_mean σ hiσ _ hqσ hQ a
  have h2 := deviation_from_mean σ hiσ _ hΘσ hΘ a
  rw [hqmean] at h1
  rw [hΘmean,neg_smul,sub_neg_eq_add] at h2
  refine ⟨h1,?_⟩
  have he : Θ a-a+(r*g) • Q (Θ a) =
      -a + ((Θ a+(r*g) • meanForce μ F r x) + (r*g) • (Q (Θ a)-meanForce μ F r x)) := by
    rw [smul_sub]; abel
  rw [he]
  calc
    _ ≤ ‖-a‖ + (‖Θ a+(r*g) • meanForce μ F r x‖ + ‖(r*g) • (Q (Θ a)-meanForce μ F r x)‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ ‖a‖+(K*m+‖r*g‖*(G*m)) := by
      rw [norm_neg,norm_smul]
      exact add_le_add le_rfl (add_le_add h2 (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)))
    _ = _ := by ring
/-- Uniform first moment under the pulled law, obtained from the same-tape
displacement, not from the possibly large location of the entering center. -/
theorem pulled_radius_from_tape (γ ν : Measure E) [IsProbabilityMeasure γ]
    (h0 : Integrable (id : E → E) γ) (Θ : E ≃ᵐ E) {K : ℝ≥0} (hinv : LipschitzWith K Θ.symm)
    (Ψ : E → E) (hΨ : Measurable Ψ) (hν : γ.map Ψ = ν) (hd : MemLp (fun a => Ψ a-Θ a) 2 γ) :
    (∫ y, ‖y‖ ∂ν.map Θ.symm) ≤ (∫ a, ‖a‖ ∂γ) + K*sqrt (∫ a, ‖Ψ a-Θ a‖^2 ∂γ) := by
  let d := fun a => ‖Ψ a-Θ a‖
  have hd2 : MemLp d 2 γ := hd.norm
  have hdi : Integrable d γ := hd2.integrable (by norm_num)
  have hcmp (a : E) : ‖Θ.symm (Ψ a)‖ ≤ ‖a‖+K*d a := by
    have h := hinv.dist_le_mul (Ψ a) (Θ a)
    simp only [MeasurableEquiv.symm_apply_apply,dist_eq_norm] at h
    exact (norm_le_norm_add_norm_sub' _ a).trans (add_le_add le_rfl h)
  have hmaj : Integrable (fun a : E => ‖a‖+(K:ℝ)*d a) γ := h0.norm.add (hdi.const_mul _)
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (μ := γ) (f := fun _ : E => (1:ℝ)) (g := d)
    (Filter.Eventually.of_forall (fun _ => zero_le_one))
    (Filter.Eventually.of_forall (fun a => norm_nonneg _))
    (memLp_const _) (by simpa using hd2)
  have hsmall : (∫ a, d a ∂γ) ≤ sqrt (∫ a, d a^2 ∂γ) := by
    simp only [Real.rpow_two,←Real.sqrt_eq_rpow] at hCS
    simpa using hCS
  rw [←hν,Measure.map_map Θ.symm.measurable hΨ, integral_map
    (Θ.symm.measurable.comp hΨ).aemeasurable (by fun_prop : AEStronglyMeasurable (fun z : E => ‖z‖) _)]
  calc
    _ ≤ ∫ a : E, ‖a‖+(K:ℝ)*d a ∂γ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) hmaj (Filter.Eventually.of_forall hcmp)
    _ = (∫ a, ‖a‖ ∂γ)+(K:ℝ)*(∫ a, d a ∂γ) := by
      rw [integral_add (show Integrable (fun z : E => ‖z‖) γ from h0.norm)
        (show Integrable (fun a => (K:ℝ)*d a) γ from hdi.const_mul _),integral_const_mul]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hsmall K.coe_nonneg)
#print axioms scalar_observation_mean
#print axioms scalar_centered_inputs
#print axioms scalar_preadjoint_mean
#print axioms deviation_from_mean
#print axioms v13_scalar_preadjoint_growth
#print axioms pulled_radius_from_tape
end
end ColdStartV13.VisitFreshCentering
