import ColdStartV13.V0903ShearDefect
import ColdStartV13.StandardAxiomAudit

namespace ColdStartV13.V0903TimePrecisionMarks
open Real MeasureTheory ProbabilityTheory Set
open V0903OUFibre (observe variance)
open V0903NestedScore (absolute coord keep)
open HeatNoiseScore (logDensityScore heatObservation)
open V0903ShearDefect (momentum)
open scoped MeasureTheory
noncomputable section
variable {A S D X:Type*}[MeasurableSpace A][MeasurableSpace S][MeasurableSpace D]
    [NormedAddCommGroup X][InnerProductSpace ℝ X][FiniteDimensional ℝ X][MeasurableSpace X][BorelSpace X]

/-- The conditional last-Gaussian regression in physical coordinates
and the conditional heat-score version used by the precision theorem
differ by a single *observed* Gaussian-reference shift. Thus the shift
is identical for old-side and sheared-side, with no derivative of a
conditional-density version. -/
theorem centered (μ:Measure A)[IsProbabilityMeasure μ](s:A→S)(x:A→X)(ms:Measurable s)(mx:Measurable x)(ix:Integrable x μ)
    {b:ℝ}(hb:b∈Ioo (0:ℝ) 1):
    let P:=μ.prod (stdGaussian X)
    let Q:=fun z:A×X=>observe b (x z.1,z.2)
    let T:=fun z:A×X=>(s z.1,Q z)
    let G:=fun z:A×X=>Q z-(sqrt (1-b^2))⁻¹ • z.2
    let shift:=fun z:A×X=>Q z+b⁻¹ • logDensityScore (stdGaussian X) (variance b) (coord x (variance b) z)
    P[G|MeasurableSpace.comap T inferInstance]=ᵐ[P] fun z=>momentum μ s x b z+shift z := by
  intro P Q T G shift
  let v:=variance b
  let σ:=sqrt (1-b^2)
  let g:=fun z:A×X=> -(sqrt v)⁻¹ • z.2
  let M:=MeasurableSpace.comap T inferInstance
  let m₀:=MeasurableSpace.comap (keep s x v) inferInstance
  let :MeasurableSpace (A×X):=Prod.instMeasurableSpace
  have hv:0<v:=(V0903OUFibre.gain_to_heat (stdGaussian X) hb).1
  have b₂:b^2<1:=by nlinarith [mul_pos (sub_pos.mpr hb.2) (show 0<1+b by linarith [hb.1])]
  have scale:b*sqrt v=σ:=by
    apply (sq_eq_sq₀ (mul_nonneg hb.1.le (sqrt_nonneg _)) (sqrt_nonneg _)).mp
    rw [mul_pow,sq_sqrt hv.le,sq_sqrt (sub_pos.mpr b₂).le]
    dsimp only [v,V0903OUFibre.variance];field_simp [hb.1.ne']
  have eq (z:A×X):Q z=b • coord x v z:=by
    change b • x z.1+σ • z.2=b • (x z.1+sqrt v • z.2)
    rw [smul_add,smul_smul,scale]
  let u:X≃ᵐX:=(Homeomorph.smulOfNeZero b hb.1.ne').toMeasurableEquiv
  let e:(S×X)≃ᵐ(S×X):=(MeasurableEquiv.refl S).prodCongr u
  have et:T=e ∘ keep s x v:=funext (fun z=>Prod.ext rfl (eq z))
  have eM:M=m₀:=by
    dsimp only [M,m₀]
    rw [et,←MeasurableSpace.comap_comp,e.measurableEmbedding.comap_eq]
  have oq:Integrable Q P:=((ix.comp_fst (stdGaussian X)).smul b).add
    (((IsGaussian.memLp_two_id (μ:=stdGaussian X)).integrable (by norm_num)).comp_snd μ |>.smul σ)
  have mQ:Measurable Q:=(mx.comp measurable_fst).const_smul b|>.add (measurable_snd.const_smul σ)
  have hm:M ≤ (inferInstance:MeasurableSpace (A×X)):=((ms.comp measurable_fst).prodMk mQ).comap_le
  have hQ:StronglyMeasurable[M] Q:=measurable_snd.stronglyMeasurable.comp_measurable (measurable_iff_comap_le.mpr (le_refl M))
  have n:=V0903NestedScore.noise μ s x ms mx ix hv
  change P[g|m₀]=ᵐ[P] _ at n
  have hG:G=Q+b⁻¹ • g:=by
    funext z
    dsimp only [G,g,Pi.add_apply,Pi.smul_apply]
    change Q z-σ⁻¹ • z.2=Q z+b⁻¹ • (-(sqrt v)⁻¹ • z.2)
    rw [←scale,mul_inv_rev,smul_smul,mul_neg,neg_smul,sub_eq_add_neg,mul_comm]
  have ig:Integrable g P:=(((IsGaussian.memLp_two_id (μ:=stdGaussian X)).integrable (by norm_num)).comp_snd μ).smul _
  have h:=condExp_add oq (ig.smul b⁻¹) M
  rw [condExp_of_stronglyMeasurable hm hQ oq] at h
  rw [hG]
  filter_upwards [h,condExp_smul (μ:=P) b⁻¹ g M,eM.symm ▸ n] with z h₀ h₁ h₂
  change _=Q z+P[b⁻¹ • g|M] z at h₀
  rw [h₀,h₁,Pi.smul_apply,h₂]
  simp only [momentum,shift,smul_sub]
  abel

theorem difference (μ:Measure A)[IsProbabilityMeasure μ](s:A→S)(t:A→D)(x:A→X)
    (ms:Measurable s)(mt:Measurable t)(mx:Measurable x)(ix:Integrable x μ){b:ℝ}(hb:b∈Ioo (0:ℝ) 1):
    let P:=μ.prod (stdGaussian X)
    let Q:=fun z:A×X=>observe b (x z.1,z.2)
    let G:=fun z:A×X=>Q z-(sqrt (1-b^2))⁻¹ • z.2
    let M:=MeasurableSpace.comap (fun z:A×X=>(s z.1,Q z)) inferInstance
    let N:=MeasurableSpace.comap (fun z:A×X=>(t z.1,Q z)) inferInstance
    (fun z=>P[G|M] z-P[G|N] z)=ᵐ[P] fun z=>momentum μ s x b z-momentum μ t x b z := by
  intro P Q G M N
  filter_upwards [centered μ s x ms mx ix hb,centered μ t x mt mx ix hb] with z h₀ h₁
  rw [h₀,h₁];abel
end
end ColdStartV13.V0903TimePrecisionMarks
#assert_standard_axioms ColdStartV13.V0903TimePrecisionMarks.difference
