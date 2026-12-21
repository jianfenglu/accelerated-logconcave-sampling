import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V13OriginalNormalization
import ColdStartV13.ModerateDecoderBlur

/-! Exact undoing of both normalizations in the moderate branch. The
unblurred target is transported exactly; the raw Gaussian observation
becomes the correspondingly scaled Gaussian blur of the original law. -/
namespace ColdStartV13.KineticTerminalAffine
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GibbsCurvature ColdStartV13.ModerateDecoderGaussian
open ColdStartV13.ModerateDecoderBlur ColdStartV13.V13OriginalNormalization
open ColdStartV13.TVTransfer
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def moderateAffine (p : E) (L a : ℝ) : E→E := affine p (L/a)

theorem scale_div_eq {L a : ℝ} (hL : 0 < L) (_ha : 0 < a) :
    scale (L/a) = scale L*Real.sqrt a := by
  simp only [scale,Real.sqrt_div hL.le,inv_div]
  rw [div_eq_mul_inv,mul_comm]

omit [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem scaled_normalized_eq {U : E→ℝ} (p : E) {L a : ℝ} (hL : 0 < L) (ha : 0 < a) :
    scaledPotential (normalized U p L) a = normalized U p (L/a) := by
  funext x
  unfold scaledPotential normalized affine
  rw [smul_smul,scale_div_eq hL ha]

omit [CompleteSpace E] in
theorem scaled_gibbs_affine_exact {U : E→ℝ} (hU : Continuous U)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (p : E) {L a : ℝ} (hL : 0 < L) (ha : 0 < a) :
    (gibbs (scaledPotential (normalized U p L) a)).map (moderateAffine p L a) = gibbs U := by
  rw [scaled_normalized_eq p hL ha]
  exact affine_gibbs hU hIU p (div_pos hL ha)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem eventTV_affine_eq (p : E) {L : ℝ} (hL : 0 < L)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    eventTV (μ.map (affine p L)) (ν.map (affine p L)) = eventTV μ ν := by
  let f := affine p L
  let r := scale L
  let inv := fun x : E => r⁻¹ • (x-p)
  have hr : 0 < r := scale_pos hL
  have hF : Measurable f := (affine_continuous p L).measurable
  have hI : Measurable inv := by unfold inv; fun_prop
  let : IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (ν.map f) := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  have hIF : inv ∘ f = id := by
    funext x
    change r⁻¹ • (p+r • x-p) = x
    rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  apply le_antisymm (eventTV_map_le f hF μ ν)
  have h := eventTV_map_le inv hI (μ.map f) (ν.map f)
  rw [Measure.map_map hI hF,Measure.map_map hI hF,hIF,Measure.map_id,Measure.map_id] at h
  exact h

omit [CompleteSpace E] in
theorem eventTV_moderate_unscale_eq {U : E→ℝ} (hU : Continuous U)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (p : E) {L a : ℝ} (hL : 0 < L) (ha : 0 < a)
    (μ : Measure E) [IsProbabilityMeasure μ] :
    let π := gibbs (scaledPotential (normalized U p L) a)
    eventTV (μ.map (moderateAffine p L a)) (gibbs U) = eventTV μ π := by
  intro π
  let f := moderateAffine p L a
  have hF : Measurable f := (affine_continuous p (L/a)).measurable
  have hTarget : π.map f = gibbs U := scaled_gibbs_affine_exact hU hIU p hL ha
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hIU
  have hP : IsProbabilityMeasure (π.map f) := hTarget.symm ▸ inferInstance
  let : IsProbabilityMeasure π := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).1 hP
  rw [← hTarget]
  exact eventTV_affine_eq p (div_pos hL ha) μ π

omit [CompleteSpace E] in
theorem smooth_map_affine (μ : Measure E) [SFinite μ] (p : E) (L s : ℝ) :
    (smooth μ s).map (affine p L) = smooth (μ.map (affine p L)) (scale L*s) := by
  let f := affine p L
  let g := fun z : E×E => z.1+s • z.2
  let g' := fun z : E×E => z.1+(scale L*s) • z.2
  have hf : Measurable f := (affine_continuous p L).measurable
  have hg : Measurable g := by unfold g; fun_prop
  have hg' : Measurable g' := by unfold g'; fun_prop
  have hprod := Measure.map_prod_map μ (stdGaussian E) hf measurable_id
  rw [Measure.map_id] at hprod
  change ((μ.prod (stdGaussian E)).map g).map f =
    ((μ.map f).prod (stdGaussian E)).map g'
  rw [hprod,Measure.map_map hf hg,Measure.map_map hg' (hf.prodMap measurable_id)]
  congr 1
  funext z
  change p+scale L • (z.1+s • z.2) = (p+scale L • z.1)+(scale L*s) • z.2
  rw [smul_add,smul_smul,add_assoc]

omit [CompleteSpace E] in
theorem observed_target_moderate_unscale {U : E→ℝ} (hU : Continuous U)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (p : E) {L a : ℝ} (hL : 0 < L) (ha : 0 < a) :
    let π := gibbs (scaledPotential (normalized U p L) a)
    (observation π).map (moderateAffine p L a) =
      smooth (gibbs U) (scale L*Real.sqrt a) := by
  intro π
  have hT : π.map (affine p (L/a)) = gibbs U := scaled_gibbs_affine_exact hU hIU p hL ha
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hIU
  have hP : IsProbabilityMeasure (π.map (affine p (L/a))) := hT.symm ▸ inferInstance
  let : IsProbabilityMeasure π :=
    (Measure.isProbabilityMeasure_map_iff (affine_continuous p (L/a)).measurable.aemeasurable).1 hP
  unfold observation moderateAffine
  rw [smooth_map_affine,mul_one,scale_div_eq hL ha,hT]

theorem observed_target_moderate_unscale_bias {U : E→ℝ} (hU : Differentiable ℝ U)
    (hcv : ConvexOn ℝ univ U) (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (p : E) {L : ℝ≥0} {a : ℝ} (hL : 0 < L) (ha : 0 < a)
    (hLip : LipschitzWith L (gradient U)) :
    let π := gibbs (scaledPotential (normalized U p L) a)
    eventTV ((observation π).map (moderateAffine p L a)) (gibbs U) ≤
      Real.sqrt (a*(Module.finrank ℝ E : ℝ))/2 := by
  intro π
  have hLr : 0 < (L:ℝ) := by exact_mod_cast hL
  have hT : (observation π).map (moderateAffine p L a) =
    smooth (gibbs U) (scale L*Real.sqrt a) := observed_target_moderate_unscale hU.continuous hIU p hLr ha
  rw [hT]
  have hB := blur_gibbs_tv hU hIU hLip (gradient_integrable_of_gibbs hU.continuous hcv hLip hIU)
    (show 0 ≤ scale L*Real.sqrt a by exact mul_nonneg (scale_pos hLr).le (Real.sqrt_nonneg _))
  refine hB.trans_eq ?_
  unfold scale
  rw [Real.sqrt_mul hLr.le,Real.sqrt_mul ha.le]
  field_simp [(Real.sqrt_pos.mpr hLr).ne']


omit [CompleteSpace E] in
theorem scaled_normalized_integrable {U : E→ℝ} (hU : Continuous U)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (p : E) {L a : ℝ} (hL : 0 < L) (ha : 0 < a) :
    Integrable (fun x => Real.exp (-scaledPotential (normalized U p L) a x)) (volume : Measure E) := by
  rw [scaled_normalized_eq p hL ha]
  let f := affine p (L/a)
  let g := fun x : E => Real.exp (-U x)
  have hf : Measurable f := (affine_continuous p (L/a)).measurable
  have hg : Continuous g := hU.neg.rexp
  obtain ⟨c,_,hMap⟩ := affine_haar p (div_pos hL ha)
  have hgi : Integrable g ((volume : Measure E).map f) := by
    change Integrable g ((volume : Measure E).map (affine p (L/a)))
    rw [hMap]
    exact hIU.smul_measure ENNReal.ofReal_ne_top
  have hcomp := (integrable_map_measure hg.aestronglyMeasurable hf.aemeasurable).1 hgi
  have hEq : (fun x => Real.exp (-normalized U p (L/a) x)) =
      fun x => Real.exp (U p)*(g ∘ f) x := by
    funext x
    unfold normalized g f Function.comp
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hEq]
  exact hcomp.const_mul _

end
end ColdStartV13.KineticTerminalAffine

#print axioms ColdStartV13.KineticTerminalAffine.observed_target_moderate_unscale_bias
#print axioms ColdStartV13.KineticTerminalAffine.eventTV_moderate_unscale_eq

#assert_standard_axioms ColdStartV13.KineticTerminalAffine.eventTV_moderate_unscale_eq
#assert_standard_axioms ColdStartV13.KineticTerminalAffine.observed_target_moderate_unscale_bias
