import ColdStartV13.VisitTerminalGlobalObservedDensity
namespace ColdStartV13.VisitTerminalOriginalPairWholeSide
open Set Real MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalRowLikelihood (var post denom)
open ColdStartV13.VisitTerminalPairedRow (dens weightedPair)
open ColdStartV13.VisitTerminalMarkedBayes (center)
open ColdStartV13.VisitTerminalRowMarkMoments (fibres)
open scoped ENNReal ProbabilityTheory MeasureTheory
noncomputable section
set_option maxHeartbeats 1250000
variable {Θ A E:Type*}[MeasurableSpace Θ][MeasurableSpace A][Nonempty A][StandardBorelSpace A]
 [NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E][MeasurableSpace E][BorelSpace E]

/-- The unconditioned original scalar C_h is the average of the same
fixed-side endpoint carrier. No auxiliary squared estimate is used to
replace its signed product, and the same output density is retained. -/
theorem actual (μ:Measure A)[IsProbabilityMeasure μ](S:A→Θ)(mS:Measurable S)(R:A→E×E)(mR:Measurable R)
    {β χ p h:ℝ}(hv:0<var β χ p h)
    (U Z F:A→ℝ)(mU:Measurable U)(mZ:Measurable Z)(mF:Measurable F)
    (iU:MemLp U 2 μ)(iZ:MemLp Z 2 μ)(iF:MemLp F 2 μ):
    let P:=μ.map S
    let κ:=condDistrib id S μ
    let law:=μ.prod (stdGaussian E)
    let O:=fun z:A×E=>center β h (R z.1)+sqrt (var β χ p h) • z.2
    let H:=fun z:A×E=>(S z.1,O z)
    let CE:=fun M:A→ℝ=>law[(fun z=>M z.1)|MeasurableSpace.comap H inferInstance]
    let C:=fun θ=>VisitTerminalPairedFTC.C (κ θ) R β χ p h U Z F
    Integrable C P ∧ (∫x,CE U x*(CE Z x+(1+h)*CE F x) ∂law)=∫θ,C θ ∂P :=by
  intro P κ law O H CE C
  let ν:Measure (Θ×E):=P.prod (volume:Measure E)
  let D:=fun z:Θ×E=>dens (κ z.1) R β χ p h z.2
  let J:=fun M:A→ℝ=>fun z:Θ×E=>post (κ z.1) R β χ p h z.2 M
  let G:=fun z:Θ×E=>J U z*(J Z z+(1+h)*J F z)
  let V:=fun z:Θ×E=>weightedPair (κ z.1) R β χ p h z.2 U Z F
  let :IsProbabilityMeasure P:=(Measure.isProbabilityMeasure_map_iff mS.aemeasurable).2 inferInstance
  let :IsMarkovKernel κ:=inferInstanceAs (IsMarkovKernel (condDistrib id S μ))
  have mO:Measurable O:=by dsimp [O,VisitTerminalMarkedBayes.center];fun_prop
  have mH:Measurable H:=(mS.comp measurable_fst).prodMk mO
  obtain ⟨mD₀,hρ₀⟩:=VisitTerminalGlobalObservedDensity.actual μ S mS R mR hv
  have mD:Measurable D:=mD₀
  have hρ:law.map H=ν.withDensity (ENNReal.ofReal ∘ D):=hρ₀
  have mJ(M:A→ℝ)(mM:Measurable M):Measurable (J M):=
    (VisitTerminalSideBayes.measurable_post κ R mR M mM β χ p).comp
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have mG:Measurable G:=(mJ U mU).mul ((mJ Z mZ).add ((mJ F mF).const_mul _))
  have e(M:A→ℝ)(mM:Measurable M)(iM:MemLp M 2 μ):
      CE M=ᵐ[law] fun z=>J M (H z):=
    VisitTerminalTrueSidePosterior.original μ S mS R mR M mM (iM.integrable (by norm_num)) hv
  have eGG:(fun x=>CE U x*(CE Z x+(1+h)*CE F x))=ᵐ[law] G ∘ H:=by
    filter_upwards [e U mU iU,e Z mZ iZ,e F mF iF] with x a z f
    change _=J U (H x)*(J Z (H x)+(1+h)*J F (H x))
    rw [a,z,f]
  have lp(M:A→ℝ)(iM:MemLp M 2 μ):MemLp (CE M) 2 law:=
    OUProjection.memLp_condExp mH.comap_le (iM.comp_fst (stdGaussian E))
  have iGF:MemLp (fun x=>CE Z x+(1+h)*CE F x) 2 law:=by
    have H:= (lp Z iZ).add ((lp F iF).const_mul (1+h))
    exact H
  have iG:Integrable (G ∘ H) law:=(memLp_one_iff_integrable.mp ((lp U iU).mul iGF)).congr eGG
  have iGm:Integrable G (ν.withDensity (ENNReal.ofReal ∘ D)):=hρ ▸
    ((integrable_map_measure mG.aestronglyMeasurable mH.aemeasurable).2 iG)
  have d₀(z:Θ×E):0≤D z:=mul_nonneg (by unfold ColdStartV13.HeatEquation.prefactor;positivity)
    (denom R mR hv z.2 (μ:=κ z.1)).le
  have eq₀:(fun z:Θ×E=>(ENNReal.ofReal (D z)).toReal • G z)=V:=by
    funext z
    rw [ENNReal.toReal_ofReal (d₀ z)]
    rfl
  have iV:Integrable V ν:=by
    rw [←eq₀]
    exact (integrable_withDensity_iff_integrable_smul' mD.ennreal_ofReal (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))).1 iGm
  have eC:∀ᵐθ∂P,(∫o:E,V (θ,o))=C θ:=by
    filter_upwards [
      fibres μ S mS U mU (iU.integrable (by norm_num)),
      fibres μ S mS Z mZ (iZ.integrable (by norm_num)),
      fibres μ S mS F mF (iF.integrable (by norm_num))] with θ u z f
    exact (VisitTerminalPairCarrier.physical (κ θ) R mR hv U Z F mU mZ mF u z f).symm
  refine ⟨iV.integral_prod_left.congr eC,?_⟩
  calc
    _ = ∫x,G (H x) ∂law:=integral_congr_ae eGG
    _ = ∫z,G z ∂ν.withDensity (ENNReal.ofReal ∘ D):=(integral_map mH.aemeasurable mG.aestronglyMeasurable).symm.trans
      (congrArg (fun v:Measure (Θ×E)=>∫z,G z ∂v) hρ)
    _ = ∫z,(ENNReal.ofReal (D z)).toReal • G z ∂ν:=
      integral_withDensity_eq_integral_toReal_smul (μ:=ν) (f:=ENNReal.ofReal ∘ D)
        mD.ennreal_ofReal (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top)) G
    _ = ∫z,V z ∂ν:=congrArg (fun v:Θ×E→ℝ=>∫z,v z ∂ν) eq₀
    _ = _ := (integral_prod _ iV).trans (integral_congr_ae eC)
end
end ColdStartV13.VisitTerminalOriginalPairWholeSide
#print axioms ColdStartV13.VisitTerminalOriginalPairWholeSide.actual
