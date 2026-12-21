import ColdStartV13.VisitTerminalActualHIntegration
namespace ColdStartV13.VisitTerminalGlobalObservedDensity
open MeasureTheory ProbabilityTheory Set
open ColdStartV13.VisitTerminalRowLikelihood (w num var)
open ColdStartV13.VisitTerminalPairedRow (dens marginal)
open ColdStartV13.VisitTerminalMarkedBayes (center)
open scoped ProbabilityTheory MeasureTheory ENNReal
noncomputable section
set_option maxHeartbeats 760000
variable {Θ A E:Type*}[MeasurableSpace Θ][MeasurableSpace A][Nonempty A][StandardBorelSpace A]
 [NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E][MeasurableSpace E][BorelSpace E]

/-- Pull the *true* side-tagged output law against Haar in O, at fixed h.
Its density is exactly the physical Gaussian row normalizer used by the
conditional scalar derivative, no multiplication by a side reference. -/
theorem actual (μ:Measure A)[IsProbabilityMeasure μ](S:A→Θ)(mS:Measurable S)
    (R:A→E×E)(mR:Measurable R){b χ p h:ℝ}(hv:0<var b χ p h):
    let π:=μ.map S
    let κ:=condDistrib id S μ
    let O:=fun z:A×E=>center b h (R z.1)+Real.sqrt (var b χ p h) • z.2
    let G:=fun z:A×E=>(S z.1,O z)
    let D:=fun z:Θ×E=>dens (κ z.1) R b χ p h z.2
    Measurable D ∧ (μ.prod (stdGaussian E)).map G=
      (π.prod (volume:Measure E)).withDensity (ENNReal.ofReal ∘ D) :=by
  intro π κ O G D
  let γ:=stdGaussian E
  let :IsProbabilityMeasure π:=(Measure.isProbabilityMeasure_map_iff mS.aemeasurable).2 inferInstance
  let :IsMarkovKernel κ:=inferInstanceAs (IsMarkovKernel (condDistrib id S μ))
  let k:=κ.prod (Kernel.const Θ γ)
  let H:=fun z:A×E=>(S z.1,z)
  let Q:=fun z:Θ×(A×E)=>(z.1,O z.2)
  have mO:Measurable O:=by dsimp [O,VisitTerminalMarkedBayes.center];fun_prop
  have mQ:Measurable Q:=measurable_fst.prodMk (mO.comp measurable_snd)
  let K:Kernel (Θ×E) A:=κ.comap Prod.fst measurable_fst
  have mW:Measurable (fun z:(Θ×E)×A=>w b χ p h (R z.2) z.1.2):=by
    unfold w VisitTerminalRowLikelihood.residual
    fun_prop
  have hN:Measurable (fun q:Θ×E=>num (κ q.1) R b χ p h q.2 (fun _=>1)):=by
    simpa only [K,num,Kernel.comap_apply,mul_one] using
      (mW.stronglyMeasurable.integral_kernel_prod_right' (κ:=K)).measurable
  have mD:Measurable D:=hN.const_mul _
  have hH:MeasurePreserving H (μ.prod γ) (π ⊗ₘ k):=VisitTerminalTrueSidePosterior.split μ S mS γ
  refine ⟨mD,?_⟩
  change (μ.prod γ).map (Q ∘ H)=_
  rw [←Measure.map_map mQ hH.measurable,hH.map_eq]
  ext U hU
  have hN₀:Measurable (ENNReal.ofReal ∘ D):=mD.ennreal_ofReal
  rw [Measure.map_apply mQ hU,Measure.compProd_apply (mQ hU),withDensity_apply _ hU,
    ←lintegral_indicator hU,lintegral_prod _ (hN₀.indicator hU).aemeasurable]
  apply lintegral_congr
  intro θ
  change (k θ) (O ⁻¹' (Prod.mk θ ⁻¹' U))=
    ∫⁻o,(U.indicator (ENNReal.ofReal ∘ D)) (θ,o)
  rw [Kernel.prod_apply,Kernel.const_apply,←Measure.map_apply mO (measurable_prodMk_left hU),
    marginal (μ:=κ θ) R mR hv,withDensity_apply _ (measurable_prodMk_left hU),
    ←lintegral_indicator (measurable_prodMk_left hU)]
  rfl
end
end ColdStartV13.VisitTerminalGlobalObservedDensity
#print axioms ColdStartV13.VisitTerminalGlobalObservedDensity.actual
