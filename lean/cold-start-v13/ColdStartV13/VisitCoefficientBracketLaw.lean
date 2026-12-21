import ColdStartV13.VisitCoefficientSplitArray
import ColdStartV13.ClockWholePathPrice
/-! Tonelli/disintegration under the literal V08.05 law into the exact
retained marginal and single standardized OU spare used by V08.03. -/
namespace ColdStartV13.VisitCoefficientBracketLaw
open MeasureTheory ProbabilityTheory Real Set Finset
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitRankOneGaussian ColdStartV13.WarmArrayLikelihood
open ColdStartV13.RetainedWarmLikelihood ColdStartV13.VisitFullArraySpareDerivative
open ColdStartV13.VisitCoefficientExactDisintegration ColdStartV13.VisitCoefficientSplitArray
open ColdStartV13.VisitSourceSpareFibreLaw ColdStartV13.VisitMomentumRegression
open private map_weighted_pullback from ColdStartV13.WarmArrayLikelihood
open scoped ENNReal
noncomputable section
variable {m d : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "Z" => ArraySpace (m+1) d
local notation "γ" => stdGaussian X
local notation "Γ" => stdGaussian Y

theorem retained_density (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hβ : β^2<1)
    (J : X→L[ℝ]Y) (hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ X) :
    (sourceRetainedJoint μ J β).fst= (stdGaussian Y).withDensity (fun A=>ENNReal.ofReal (exp (ell μ β (J.adjoint A)))) := by
  let f := fun a : X×Y => replaceProjection J a.1 a.2
  let obs := fun a : X×X => β • a.1+√(1-β^2) • a.2
  let D := fun x : X => ENNReal.ofReal (exp (ell μ β x))
  have hd : Measurable D := (Real.continuous_exp.comp (ell_contDiff μ hβ).continuous).measurable.ennreal_ofReal
  have hf : Measurable f := by unfold f replaceProjection; fun_prop
  have ho : Measurable obs := by unfold obs; fun_prop
  have hsource : (sourceRetainedJoint μ J β).fst = ((retainedLaw μ β).prod Γ).map f := by
    unfold sourceRetainedJoint Measure.fst retainedLaw
    rw [Measure.map_map measurable_fst (by unfold replaceProjection; fun_prop)]
    have hprod := Measure.map_prod_map (μ.prod γ) Γ ho measurable_id
    rw [Measure.map_id] at hprod
    rw [hprod,Measure.map_map hf (ho.prodMap measurable_id)]
    rfl
  rw [hsource,retainedLaw_eq_tilted_reference_density μ hβ,prod_withDensity_left hd]
  let d' := fun a : Y => D (J.adjoint a)
  have hdim : d' ∘ f = D ∘ Prod.fst := by
    funext a
    exact congrArg D (read_replacement J hJ a.1 a.2)
  change (((γ).prod Γ).withDensity (D ∘ Prod.fst)).map f = _
  have hd' : Measurable d' := hd.comp J.adjoint.continuous.measurable
  rw [← hdim,map_weighted_pullback _ hf hd']
  have hstd : ((γ).prod Γ).map f = Γ := replaceProjection_stdLaw J hJ
  rw [hstd]

theorem reference_noise (ν : Measure X) [IsProbabilityMeasure ν] (c p : ℝ) :
    retainedLaw ν (absoluteGain c p)=physicalMomentumLaw ν c p := by
  unfold retainedLaw physicalMomentumLaw ColdStartV13.HeatTail.heatLaw VisitMomentumRegression.scaledPrior
  let g := absoluteGain c p
  have hR : (ν.map (fun y : X=>g • y)).prod γ=(ν.prod γ).map (Prod.map (fun y : X=>g • y) id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map ν γ (show Measurable (fun y : X=>g • y) by fun_prop) measurable_id
  rw [hR,Measure.map_map (by unfold physicalNoiseVariance;fun_prop) (by fun_prop)]
  rfl

theorem test (μ : Measure X) [IsProbabilityMeasure μ] (v : Fin m→ℝ) (hv : (∑ i,v i^2)=1)
    {b r β : ℝ} (hb : b^2<1) (hb₀ : 0<β) (hβ : β^2<1) (hbr : β^2=b^2+r^2)
    (G : Y×X→ℝ≥0∞) (hm : Measurable G) :
    let e := coeff v b r
    let J := lift (d:=d) v
    let ν := fun A : Y=>fixedRetainedPrior (retainedPrior μ b (J.adjoint A)) (b^2) (b • J.adjoint A)
    (∫⁻ y,G (keep y,spare y) ∂(sourceRetainedJoint μ (axis β e) β).fst)=
      ∫⁻ A,(∫⁻ y,G (A,y) ∂retainedLaw (ν A) (r/√(1-b^2))) ∂(sourceRetainedJoint μ J b).fst := by
  intro e J ν
  let q := r/√(1-b^2)
  let pair := fun y : Z=>(keep y,spare y)
  let read := fun z : Y×X => spareRead b r β (J.adjoint z.1) z.2
  let W := fun z : Y×X=>ENNReal.ofReal (exp (ell μ β (read z)))
  let R := fun A : Y=>ENNReal.ofReal (exp (ell μ b (J.adjoint A)))
  let D := fun (A : Y) (y : X)=>ENNReal.ofReal (exp (ell (ν A) q y))
  have hq := (factor_pair (d:=d) hb hβ hbr).1
  have hread : Continuous read := by unfold read spareRead;fun_prop
  have hW : Measurable W := (continuous_exp.comp ((ell_contDiff μ hβ).continuous.comp hread)).measurable.ennreal_ofReal
  have hR : Measurable R := (continuous_exp.comp ((ell_contDiff μ hb).continuous.comp J.adjoint.continuous)).measurable.ennreal_ofReal
  have hpair : Measurable pair := keep.continuous.measurable.prodMk spare.continuous.measurable
  have hnu (A : Y) : IsProbabilityMeasure (ν A) := by
    let : IsProbabilityMeasure (retainedPrior μ b (J.adjoint A)) :=
      isProbabilityMeasure_tilted (integrable_relative_weight μ hb _)
    exact fixedRetainedPrior_probability _ _ _
  have hD (A : Y) : Measurable (D A) := by
    let : IsProbabilityMeasure (ν A) := hnu A
    exact (continuous_exp.comp (ell_contDiff (ν A) hq).continuous).measurable.ennreal_ofReal
  have hf (A : Y) (y : X) : W (A,y)=R A*D A y := by
    change ENNReal.ofReal (exp (ell μ β (spareRead b r β (J.adjoint A) y)))=_
    rw [exact_weight μ hb hb₀ hβ hbr,ENNReal.ofReal_mul (exp_nonneg _)]
  have hsrc : (sourceRetainedJoint μ (axis β e) β).fst=(stdGaussian Z).withDensity (W ∘ pair) := by
    rw [law_density μ hb₀ hβ e ((coeff_mass v hv b r).trans hbr.symm)]
    congr 1;funext y
    simp only [e,exact_read,W,read,pair,Function.comp_apply,J]
  have hret := retained_density μ hb J (lift_isometry v hv)
  have hsp (A : Y) : (∫⁻ y,G (A,y) ∂retainedLaw (ν A) q)=∫⁻ y,D A y*G (A,y) ∂γ := by
    let : IsProbabilityMeasure (ν A) := hnu A
    rw [retainedLaw_eq_tilted_reference_density (ν A) hq]
    exact lintegral_withDensity_eq_lintegral_mul γ (hD A) (show Measurable (fun y : X=>G (A,y)) from hm.comp (measurable_const.prodMk measurable_id))
  change (∫⁻ y,(G ∘ pair) y ∂(sourceRetainedJoint μ (axis β e) β).fst)=_
  rw [hsrc,lintegral_withDensity_eq_lintegral_mul _ (hW.comp hpair) (hm.comp hpair),hret,
    lintegral_withDensity_eq_lintegral_mul_non_measurable Γ hR (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top)) _]
  change (∫⁻ z,(W*G) (pair z) ∂stdGaussian Z)=∫⁻ A,R A*(∫⁻ y,G (A,y) ∂retainedLaw (ν A) q) ∂Γ
  rw [← lintegral_map (hW.mul hm) hpair,show (stdGaussian Z).map pair= (stdGaussian Y).prod γ from split_std,
    lintegral_prod (μ:=stdGaussian Y) (ν:=γ) (f:=W*G) (hW.mul hm).aemeasurable]
  apply lintegral_congr;intro A
  rw [hsp,←lintegral_const_mul' (R A) _ ENNReal.ofReal_ne_top]
  apply lintegral_congr;intro y
  simp only [Pi.mul_apply,hf,mul_assoc]
end
end ColdStartV13.VisitCoefficientBracketLaw
#print axioms ColdStartV13.VisitCoefficientBracketLaw.reference_noise
#print axioms ColdStartV13.VisitCoefficientBracketLaw.test
