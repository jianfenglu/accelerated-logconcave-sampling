import ColdStartV13.ConditionalFibres
import ColdStartV13.HeatNoiseScore

/-! Genuine heat-score regression given arbitrary retained data. -/
namespace ColdStartV13.RetainedHeatNoiseScore
open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open ColdStartV13.ConditionalFibres ColdStartV13.HeatNoiseScore
open ColdStartV13.HeatEquation
open scoped ENNReal ProbabilityTheory MeasureTheory
noncomputable section
variable {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 800000 in
/-- The log-density score of the smoothed conditional position law is
jointly strongly measurable, even though the conditional prior need not
vary continuously in the retained variable. -/
theorem measurable_conditional_logScore (κ : Kernel A E) [IsMarkovKernel κ]
    {v : ℝ} (hv : 0 < v) :
    StronglyMeasurable (fun z : A×E => logDensityScore (κ z.1) v z.2) := by
  let η : Kernel (A×E) E := κ.comap (Prod.fst : A×E → A) (measurable_fst (β:=E))
  have hW : Continuous (fun z : E×E => weight v z.1 z.2) := by
    unfold weight
    fun_prop
  have hM : Measurable (fun z : (A×E)×E => weight v z.1.2 z.2) :=
    hW.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hN : StronglyMeasurable (fun z : A×E => normalizer (κ z.1) v z.2) :=
    hM.stronglyMeasurable.integral_kernel_prod_right' (κ:=η)
  have hV : StronglyMeasurable (fun z : A×E => ∫ x, weight v z.2 x • x ∂κ z.1) := by
    have hIV : StronglyMeasurable (fun z : (A×E)×E => weight v z.1.2 z.2 • z.2) :=
      hM.stronglyMeasurable.smul measurable_snd.stronglyMeasurable
    exact hIV.integral_kernel_prod_right' (κ:=η)
  have hNorm (p : Measure E) (y : E) :
      (∫ x, x ∂(ColdStartV13.GaussianConvolution.posterior p (Real.sqrt v) y)) =
      (normalizer p v y)⁻¹ • (∫ x, weight v y x • x ∂p) := by
    rw [ColdStartV13.GaussianConvolution.posterior,Real.sq_sqrt hv.le,integral_tilted,← integral_smul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change (weight v y x/normalizer p v y) • x = (normalizer p v y)⁻¹ • (weight v y x • x)
      rw [smul_smul,div_eq_inv_mul]
  have hE : (fun z : A×E => logDensityScore (κ z.1) v z.2) =
      fun z => v⁻¹ • ((normalizer (κ z.1) v z.2)⁻¹ •
        (∫ x, weight v z.2 x • x ∂κ z.1)-z.2) := by
    funext z
    rw [logDensityScore_eq _ hv,hNorm]
  rw [hE]
  exact (((hN.measurable.inv.stronglyMeasurable.smul hV).sub measurable_snd.stronglyMeasurable).const_smul _)

/-- After sampling a prior in each retained-data fibre and then adding a
fresh Gaussian, the actual conditional score given both data and
observation is the conditional mean of minus that Gaussian over √v. -/
theorem retained_heat_score_noise (ν : Measure A) [IsProbabilityMeasure ν]
    (κ : Kernel A E) [IsMarkovKernel κ]
    (hX : Integrable (fun z : A×E => z.2) (ν ⊗ₘ κ)) {v : ℝ} (hv : 0 < v) :
    let η := κ ×ₖ Kernel.const A (stdGaussian E)
    let μ := ν ⊗ₘ η
    let Z := fun z : A×(E×E) => (z.1,heatObservation v z.2)
    μ[fun z : A×(E×E) => -(Real.sqrt v)⁻¹ • z.2.2 |
      (inferInstance : MeasurableSpace (A×E)).comap Z] =ᵐ[μ]
      fun z => logDensityScore (κ z.1) v (heatObservation v z.2) := by
  dsimp only
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let η := κ ×ₖ Kernel.const A (stdGaussian E)
  let f := fun z : A×(E×E) => -(Real.sqrt v)⁻¹ • z.2.2
  have hY : Measurable (heatObservation (E:=E) v) :=
    (continuous_fst.add (continuous_const.smul continuous_snd)).measurable
  have hG : Integrable (fun z : E => -(Real.sqrt v)⁻¹ • z) (stdGaussian E) :=
    (show Integrable (id : E→E) (stdGaussian E) from IsGaussian.integrable_id).smul _
  have hF : Integrable f (ν ⊗ₘ η) := by
    have hm : Measurable (fun z : A×(E×E) => z.2.2) := measurable_snd.comp measurable_snd
    apply (Measure.integrable_compProd_iff (show AEStronglyMeasurable f (ν ⊗ₘ η) from
      (hm.stronglyMeasurable.const_smul _).aestronglyMeasurable)).2
    have hη (a : A) : η a = (κ a).prod (stdGaussian E) := by dsimp only [η]; rw [Kernel.prod_apply,Kernel.const_apply]
    have hEq (a : A) : (∫ z, ‖f (a,z)‖ ∂(η a)) =
        ∫ z : E, ‖-(Real.sqrt v)⁻¹ • z‖ ∂(stdGaussian E) := by
      rw [hη,integral_prod _ (hG.norm.comp_snd (κ a))]
      simp [probReal_univ]
    refine ⟨Eventually.of_forall (fun a => ?_),?_⟩
    · rw [hη]
      exact hG.comp_snd (κ a)
    · simp_rw [hEq]
      exact integrable_const _
  have hL := (Measure.integrable_compProd_iff hX.aestronglyMeasurable).1 hX
  have hFib : ∀ᵐ a ∂ν, (fun z => logDensityScore (κ a) v (heatObservation v z)) =ᵐ[η a]
      (η a)[fun z => f (a,z) | (inferInstance : MeasurableSpace E).comap (heatObservation v)] := by
    filter_upwards [hL.1] with a ha
    have hη (a : A) : η a = (κ a).prod (stdGaussian E) := by dsimp only [η]; rw [Kernel.prod_apply,Kernel.const_apply]
    rw [hη]
    exact (gaussian_heat_score_noise (κ a) ha hv).symm
  exact (conditional_of_fibres ν η hY hF (measurable_conditional_logScore κ hv) hFib).symm

end
end ColdStartV13.RetainedHeatNoiseScore
