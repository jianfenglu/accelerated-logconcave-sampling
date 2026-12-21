import ColdStartV13.VisitTerminalActualGlobalHIntegrable
namespace ColdStartV13.VisitTerminalGlobalEndpointFTC
open Set Real MeasureTheory ProbabilityTheory Filter
open ColdStartV13.VisitTerminalPairedRow (dens)
open ColdStartV13.VisitTerminalRowMarkMoments (fibres four)
open scoped ENNReal ProbabilityTheory MeasureTheory
noncomputable section
set_option maxHeartbeats 1250000
variable {Θ A E:Type*}[MeasurableSpace Θ][MeasurableSpace A][Nonempty A][StandardBorelSpace A]
 [NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E][MeasurableSpace E][BorelSpace E]

private theorem fibre4 {V:Type*}[NormedAddCommGroup V][MeasurableSpace V][BorelSpace V][SecondCountableTopology V]
    (μ:Measure A)[IsProbabilityMeasure μ](S:A→Θ)(mS:Measurable S)(F:A→V)(mF:Measurable F)(hF:MemLp F 4 μ):
    ∀ᵐθ∂μ.map S,MemLp F 4 (condDistrib id S μ θ):=
  (fibres μ S mS _ (mF.norm.pow_const 4) (hF.integrable_norm_pow (by norm_num: (4:ℕ)≠0))).mono
    (fun _ H=>four mF.aestronglyMeasurable H)

/-- Exact original whole-side h endpoint equality from the genuine scalar
conditional theorem and one true joint Fubini proof. No price or cancellation
is done separately on a side stratum; the signed observable sum is integrated
before its manuscript absolute value. -/
theorem actual (μ:Measure A)[IsProbabilityMeasure μ](S:A→Θ)(mS:Measurable S)
    (R:A→E×E)(mR:Measurable R)(r4:MemLp R 4 μ)
    {b χ p:ℝ}(hp:10≤p)(hb:0<b)(hχ:0≤χ)(hχ₁:χ≤128/127)
    (U Z F:A→ℝ)(mU:Measurable U)(mZ:Measurable Z)(mF:Measurable F)
    (iU:MemLp U 4 μ)(iZ:MemLp Z 4 μ)(iF:MemLp F 4 μ):
    let P:=μ.map S
    let κ:=condDistrib id S μ
    let D:=fun h (q:Θ×E)=>dens (κ q.1) R b χ p h q.2*
      VisitTerminalPairVariation.price (κ q.1) R b χ p h q.2 U Z F
    let C:=fun h θ=>VisitTerminalPairedFTC.C (κ θ) R b χ p h U Z F
    Integrable (fun θ=>C (1/p) θ-C 0 θ) P ∧
    (∫θ,C (1/p) θ-C 0 θ ∂P)=∫h in (0:ℝ)..(1/p),∫q,D h q ∂P.prod (volume:Measure E) :=by
  intro P κ D C
  let ν:Measure E:=volume
  let σ:Measure ℝ:=volume.restrict (Ioc 0 (1/p))
  let :IsProbabilityMeasure P:=(Measure.isProbabilityMeasure_map_iff mS.aemeasurable).2 inferInstance
  let :IsMarkovKernel κ:=inferInstanceAs (IsMarkovKernel (condDistrib id S μ))
  let P₀:ℝ×(Θ×E)≃ᵐ(ℝ×Θ)×E:=MeasurableEquiv.prodAssoc.symm
  let P₁:((ℝ×Θ)×E)≃ᵐ((Θ×ℝ)×E):=MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl E)
  let P₂:((Θ×ℝ)×E)≃ᵐ(Θ×(ℝ×E)):=MeasurableEquiv.prodAssoc
  let Q:=P₀.trans (P₁.trans P₂)
  let K:=fun q:Θ×(ℝ×E)=>D q.2.1 (q.1,q.2.2)
  have h₀:MeasurePreserving P₀ (σ.prod (P.prod ν)) ((σ.prod P).prod ν):=
    MeasurePreserving.symm (MeasurableEquiv.prodAssoc : (ℝ×Θ)×E≃ᵐℝ×(Θ×E))
      (measurePreserving_prodAssoc σ P ν)
  have h₁:MeasurePreserving P₁ ((σ.prod P).prod ν) ((P.prod σ).prod ν):=
    (Measure.measurePreserving_swap (μ:=σ) (ν:=P)).prod (MeasurePreserving.id ν)
  have h₂:MeasurePreserving P₂ ((P.prod σ).prod ν) (P.prod (σ.prod ν)):=
    measurePreserving_prodAssoc P σ ν
  have hP:MeasurePreserving Q (σ.prod (P.prod ν)) (P.prod (σ.prod ν)):=
    (h₂.comp h₁).comp h₀
  have hI:Integrable (Function.uncurry D) (σ.prod (P.prod ν)):=
    VisitTerminalActualGlobalHIntegrable.actual μ S mS R mR r4 hp hb hχ hχ₁ U Z F mU mZ mF iU iZ iF
  have mK:Measurable K:=by
    obtain ⟨mD,mV⟩:=VisitTerminalDerivativeJointPrecision.actual κ R mR (fun _=>b) measurable_const χ U Z F mU mZ mF
    let f:=fun q:Θ×(ℝ×E)=>((q.1,(q.2.1,p)),q.2.2)
    have mf:Measurable f:=by dsimp [f];fun_prop
    exact (mD.comp mf).mul (mV.comp mf)
  have IK:Integrable K (P.prod (σ.prod ν)):=
    (hP.integrable_comp mK.aestronglyMeasurable).1 hI
  have hp₀:0<p:=by linarith
  have hp':0≤1/p:=by positivity
  have e:(fun θ=>C (1/p) θ-C 0 θ)=ᵐ[P] (fun θ=>∫z:ℝ×E,K (θ,z) ∂σ.prod ν):=by
    filter_upwards [fibre4 μ S mS R mR r4,fibre4 μ S mS U mU iU,
      fibre4 μ S mS Z mZ iZ,fibre4 μ S mS F mF iF] with θ r u z f
    obtain ⟨I,E⟩:=VisitTerminalIntegratedOriginal.actual (κ θ) R mR r hp hb hχ hχ₁ U Z F mU mZ mF u z f
    rw [E,intervalIntegral.integral_of_le hp']
    exact (integral_prod _ I).symm
  refine ⟨IK.integral_prod_left.congr e.symm,?_⟩
  calc
    _ = ∫ q:Θ×(ℝ×E),K q ∂P.prod (σ.prod ν) :=
      (integral_congr_ae e).trans (integral_prod _ IK).symm
    _ = ∫ q:ℝ×(Θ×E),K (Q q) ∂σ.prod (P.prod ν) := (hP.integral_comp' K).symm
    _ = _ := by
      change (∫ q:ℝ×(Θ×E),Function.uncurry D q ∂σ.prod (P.prod ν))=_
      rw [integral_prod _ hI,intervalIntegral.integral_of_le hp']
      rfl

end
end ColdStartV13.VisitTerminalGlobalEndpointFTC
#print axioms ColdStartV13.VisitTerminalGlobalEndpointFTC.actual
