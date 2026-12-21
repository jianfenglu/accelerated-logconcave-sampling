import ColdStartV13.KineticMarginalFisher
import ColdStartV13.HeatConditionalDissipation
import ColdStartV13.ComparisonPositionTail
import ColdStartV13.GibbsCurvature
import ColdStartV13.HeatPosteriorUpper
import ColdStartV13.PosteriorMoments

/-! Project the genuine joint position score after Gaussian refresh
onto the position marginal against a fixed reference potential V.
The reference is not heat-smoothed in this comparison. -/
namespace ColdStartV13.SourceFisherProjection
open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open ColdStartV13.KineticMarginalFisher ColdStartV13.HeatConditionalDissipation
open ColdStartV13.HeatNoiseScore ColdStartV13.RetainedHeatNoiseScore
open ColdStartV13.HeatTail ColdStartV13.HeatEquation ColdStartV13.HeatPosteriorUpper
open ColdStartV13.GibbsCurvature ColdStartV13.ComparisonPositionTail ColdStartV13.OUProjection
open private ColdStartV13.PosteriorMoments.lipschitz_memLp_of_id from ColdStartV13.PosteriorMoments
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section

variable {A E : Type*} [MeasurableSpace A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
theorem retainAssoc_gaussian (ν : Measure A) [IsProbabilityMeasure ν]
    (κ : Kernel A E) [IsMarkovKernel κ] :
    (((ν ⊗ₘ κ).prod (stdGaussian E)).map
      (MeasurableEquiv.prodAssoc : (A×E)×E ≃ᵐ A×(E×E))) =
      ν ⊗ₘ (κ ×ₖ Kernel.const A (stdGaussian E)) := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hF : Measurable (fun z : (A×E)×E => f (z.1.1,(z.1.2,z.2))) := by fun_prop
  rw [lintegral_map hf MeasurableEquiv.prodAssoc.measurable]
  change (∫⁻ z : (A×E)×E, f (z.1.1,(z.1.2,z.2)) ∂((ν ⊗ₘ κ).prod (stdGaussian E))) = _
  rw [lintegral_prod _ hF.aemeasurable,
    Measure.lintegral_compProd hF.lintegral_prod_right',Measure.lintegral_compProd hf]
  apply lintegral_congr
  intro a
  have hf' : Measurable (fun z : E×E => f (a,z)) := hf.comp (measurable_const.prodMk measurable_id)
  rw [Kernel.prod_apply,Kernel.const_apply,lintegral_prod _ hf'.aemeasurable]

theorem heatJoint_snd (ν : Measure A) [IsProbabilityMeasure ν]
    (κ : Kernel A E) [IsMarkovKernel κ] (v : ℝ) :
    (heatJoint ν κ v).snd = heatLaw (ν ⊗ₘ κ).snd v := by
  unfold HeatConditionalDissipation.heatJoint heatLaw Measure.snd
  rw [Measure.map_map measurable_snd (by fun_prop)]
  conv_rhs => rw [← Measure.map_id (μ:=stdGaussian E),
      Measure.map_prod_map _ _ measurable_snd measurable_id,
      Measure.map_map (by fun_prop) (measurable_snd.prodMap measurable_id)]
  rfl

theorem heatJoint_score_projection (ν : Measure A) [IsProbabilityMeasure ν]
    (κ : Kernel A E) [IsMarkovKernel κ] {v : ℝ} (hv : 0 < v)
    (hX : MemLp (Prod.snd : A×E→E) 2 (ν ⊗ₘ κ))
    {V : E→ℝ} (hV : ContDiff ℝ 1 V) {L : NNReal} (hLip : LipschitzWith L (fderiv ℝ V)) :
    let J := heatJoint ν κ v
    let P := (ν ⊗ₘ κ).snd
    Integrable (fun z : A×E => ‖logDensityScore (κ z.1) v z.2+gradient V z.2‖^2) J ∧
    (gibbsFisher (HeatEquation.potential P v) V J.snd).toReal ≤
      ∫ z : A×E, ‖logDensityScore (κ z.1) v z.2+gradient V z.2‖^2 ∂J := by
  intro J P
  let μ := ν ⊗ₘ (κ ×ₖ Kernel.const A (stdGaussian E))
  let M : (A×E)×E ≃ᵐ A×(E×E) := MeasurableEquiv.prodAssoc
  let K := (ν ⊗ₘ κ).prod (stdGaussian E)
  let Y := fun z : A×(E×E) => (z.1,heatObservation v z.2)
  let s := -(gradient V)
  let η := fun z : A×(E×E) => -(Real.sqrt v)⁻¹ • z.2.2-s (Y z).2
  let f := fun z : A×E => ‖logDensityScore (κ z.1) v z.2-s z.2‖^2
  let g := fun y : E => ‖logDensityScore P v y-s y‖^2
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hMap : K.map M = μ := retainAssoc_gaussian ν κ
  have hY : Measurable Y := by unfold Y heatObservation; fun_prop
  have hJ : μ.map Y = J := by
    rw [← hMap,Measure.map_map hY M.measurable]
    rfl
  have hS : LipschitzWith L s := by
    have hd := ((toDual ℝ E).symm.isometry.lipschitzWith.comp hLip)
    have hg : LipschitzWith L (gradient V) := by
      change LipschitzWith L ((toDual ℝ E).symm ∘ fderiv ℝ V)
      simpa only [one_mul] using hd
    exact hg.neg
  have hZ : MemLp (id : E→E) 2 (stdGaussian E) := IsGaussian.memLp_two_id
  have hPos : MemLp (fun z : (A×E)×E => z.1.2+Real.sqrt v • z.2) 2 K :=
    (hX.comp_fst _).add ((hZ.comp_snd (ν ⊗ₘ κ)).const_smul _)
  have hN : Measurable (fun z : A×(E×E) => -(Real.sqrt v)⁻¹ • z.2.2) :=
    measurable_const.smul (measurable_snd.comp measurable_snd)
  have hL : MemLp η 2 μ := by
    rw [← hMap]
    have hMeas : Measurable η := hN.sub (hS.continuous.measurable.comp (measurable_snd.comp hY))
    apply (memLp_map_measure_iff hMeas.aestronglyMeasurable M.measurable.aemeasurable).2
    let fX := fun z : (A×E)×E => z.1.2+Real.sqrt v • z.2
    have hFX : Measurable fX := by unfold fX; fun_prop
    have hQ : MemLp (id : E→E) 2 (K.map fX) :=
      (memLp_map_measure_iff continuous_id.aestronglyMeasurable hFX.aemeasurable).2 hPos
    have hsX := (ColdStartV13.PosteriorMoments.lipschitz_memLp_of_id hS hQ).comp_of_map hFX.aemeasurable
    exact ((hZ.comp_snd _).const_smul _).sub hsX
  have hX₁ : Integrable (Prod.snd : A×E→E) (ν ⊗ₘ κ) := hX.integrable (by norm_num)
  have hFmeas := ((measurable_conditional_logScore κ hv).sub
    (hS.continuous.stronglyMeasurable.comp_measurable measurable_snd)).norm.pow 2
  have hGmeas : StronglyMeasurable g := by
    have hh := measurable_conditional_logScore (Kernel.const Unit P) hv
    exact ((hh.comp_measurable (measurable_const.prodMk measurable_id :
      Measurable (fun y : E => ((),y)))).sub hS.continuous.stronglyMeasurable).norm.pow 2
  have hρ := marginal_relative_score_energy_le ν κ hv hX₁ hS.continuous.stronglyMeasurable hL
  have hI := retained_heat_score_noise ν κ hX₁ hv
  have hSInt : Integrable (fun z => s (Y z).2) μ := by
    have hG' : MemLp (fun z : A×(E×E) => -(Real.sqrt v)⁻¹ • z.2.2) 2 μ := by
      rw [← hMap]
      apply (memLp_map_measure_iff
        hN.aestronglyMeasurable M.measurable.aemeasurable).2
      exact (hZ.comp_snd _).const_smul _
    refine ((hG'.sub hL).integrable (by norm_num)).congr (Eventually.of_forall fun z => ?_)
    change -(Real.sqrt v)⁻¹ • z.2.2 - (-(Real.sqrt v)⁻¹ • z.2.2-s (Y z).2) = _
    abel
  have hAbsInt : Integrable (fun z : A×(E×E) => -(Real.sqrt v)⁻¹ • z.2.2) μ := by
    refine ((hL.integrable (by norm_num)).add hSInt).congr (Eventually.of_forall fun z => ?_)
    change (-(Real.sqrt v)⁻¹ • z.2.2-s (Y z).2)+s (Y z).2 = _
    abel
  have hFInt : Integrable (f ∘ Y) μ := by
    let D := (inferInstance : MeasurableSpace (A×E)).comap Y
    have hSnd : Measurable (Prod.snd : A×E→E) := measurable_snd
    have hYm : @Measurable _ _ D (inferInstance : MeasurableSpace (A×E)) Y :=
      measurable_iff_comap_le.mpr le_rfl
    have hObs : @Measurable (A×(E×E)) E D _ (Prod.snd ∘ Y) := hSnd.comp hYm
    have hSobs : StronglyMeasurable[D] (fun z => s (Y z).2) :=
      hS.continuous.stronglyMeasurable.comp_measurable hObs
    have hR := condExp_sub hAbsInt hSInt D
    rw [condExp_of_stronglyMeasurable hY.comap_le hSobs hSInt] at hR
    have hsEq : μ[η | D] =ᵐ[μ] (fun z => logDensityScore (κ z.1) v (Y z).2-s (Y z).2) :=
      hR.trans (hI.sub (ae_eq_refl _))
    exact ((memLp_condExp hY.comap_le hL).integrable_norm_pow' (p:=2)).congr
      (hsEq.mono fun _ h => congrArg (fun x : E => ‖x‖^2) h)
  have hFIntJ : Integrable f J := by
    rw [← hJ]
    exact (integrable_map_measure hFmeas.aestronglyMeasurable hY.aemeasurable).2 hFInt
  have hgI : Integrable g J.snd := by
    rw [← hJ]
    unfold Measure.snd
    rw [Measure.map_map measurable_snd hY]
    exact (integrable_map_measure hGmeas.aestronglyMeasurable
      (measurable_snd.comp hY).aemeasurable).2 hρ.1
  have hB : (∫ y, g y ∂J.snd) ≤ ∫ z, f z ∂J := by
    rw [← hJ,integral_map hY.aemeasurable
      (show AEStronglyMeasurable f (μ.map Y) from hFmeas.aestronglyMeasurable)]
    unfold Measure.snd
    rw [Measure.map_map measurable_snd hY,integral_map (measurable_snd.comp hY).aemeasurable
      hGmeas.aestronglyMeasurable]
    exact hρ.2
  simp only [f,s,Pi.neg_apply,sub_neg_eq_add] at hFIntJ hB
  refine ⟨hFIntJ,?_⟩
  let U := HeatEquation.potential P v
  have hU : ContDiff ℝ 1 U := (actual_heat_gibbs P hv).1
  have he (y : E) : g y = ‖fderiv ℝ (gibbsLogRatio U V) y‖^2 := by
    have hd : fderiv ℝ (gibbsLogRatio U V) y = fderiv ℝ V y-fderiv ℝ U y := by
      unfold gibbsLogRatio
      rw [fderiv_add_const]
      exact fderiv_sub (hV.differentiable_one y) (hU.differentiable_one y)
    have hLog : logDensityScore P v y = -gradient U y := by
      change (toDual ℝ E).symm (fderiv ℝ (fun x => Real.log (density P v x)) y) =
        -(toDual ℝ E).symm (fderiv ℝ (-(fun x => Real.log (density P v x))) y)
      rw [fderiv_neg,map_neg,neg_neg]
    unfold g s
    rw [hd,hLog,Pi.neg_apply,sub_neg_eq_add,add_comm,← sub_eq_add_neg]
    unfold gradient
    rw [← map_sub,LinearIsometryEquiv.norm_map]
  rw [gibbsFisher_toReal U V hU hV]
  simp_rw [← he]
  exact hB

end
end ColdStartV13.SourceFisherProjection
