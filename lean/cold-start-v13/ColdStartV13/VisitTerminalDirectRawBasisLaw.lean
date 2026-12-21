import ColdStartV13.VisitTerminalGlobalObservedDensity
import ColdStartV13.VisitTerminalNativeWholeScoreVectorProjection
namespace ColdStartV13.VisitTerminalDirectRawBasisLaw
open Real MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitTerminalRowLikelihood (var post denom)
open ColdStartV13.VisitTerminalPairedRow (dens)
open ColdStartV13.VisitTerminalMarkedBayes (center)
open scoped ENNReal ProbabilityTheory MeasureTheory RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 910000
variable {Θ A X I:Type*}[MeasurableSpace Θ][MeasurableSpace A][Nonempty A][StandardBorelSpace A]
 [NormedAddCommGroup X][InnerProductSpace ℝ X][FiniteDimensional ℝ X][MeasurableSpace X][BorelSpace X][Fintype I]

/-- The raw jointly measurable basis sum used for the direct h term
is exactly the original signed conditional vector pairing. No absolute
is introduced before summing the genuine common conditional marks. -/
theorem actual (μ:Measure A)[IsProbabilityMeasure μ](S:A→Θ)(mS:Measurable S)(R:A→X×X)(mR:Measurable R)
    {b χ p h:ℝ}(hv:0<var b χ p h)
    (T:OrthonormalBasis I ℝ X)(U F:A→X)(mU:Measurable U)(mF:Measurable F)
    (iU:MemLp U 2 μ)(iF:MemLp F 2 μ):
    let P:=μ.map S
    let κ:=condDistrib id S μ
    let ν:=μ.prod (stdGaussian X)
    let O:=fun z:A×X=>(S z.1,center b h (R z.1)+sqrt (var b χ p h) • z.2)
    let B:=fun q:(Θ×X)=>(fun G:A→ℝ=>post (κ q.1) R b χ p h q.2 G)
    let D:=fun q:(Θ×X)=>dens (κ q.1) R b χ p h q.2
    let G:=fun q:(Θ×X)=>∑j:I,D q*(B q (fun x=>⟪U x,T j⟫_ℝ)*B q (fun x=>⟪F x,T j⟫_ℝ))
    (∫q,G q ∂P.prod (volume:Measure X))=
      ∫z,⟪ν[U ∘ Prod.fst|MeasurableSpace.comap O inferInstance] z,ν[F ∘ Prod.fst|MeasurableSpace.comap O inferInstance] z⟫_ℝ ∂ν:=by
  intro P κ ν O B D G
  let V:=P.prod (volume:Measure X)
  let _:IsMarkovKernel κ:=inferInstanceAs (IsMarkovKernel (condDistrib id S μ))
  have mO:Measurable O:=by dsimp [O,center];fun_prop
  obtain ⟨mD,hLaw⟩:=VisitTerminalGlobalObservedDensity.actual μ S mS R mR hv
  have d0(q:Θ×X):0≤D q:=mul_nonneg (by unfold ColdStartV13.HeatEquation.prefactor;positivity)
    (denom R mR hv q.2 (μ:=κ q.1)).le
  let G₀:=fun q:Θ×X=>∑j:I,B q (fun x=>⟪U x,T j⟫_ℝ)*B q (fun x=>⟪F x,T j⟫_ℝ)
  have mb(H:A→ℝ)(mH:Measurable H):Measurable (fun q=>B q H):=
    (VisitTerminalSideBayes.measurable_post κ R mR H mH b χ p).comp
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have mt (H:A→X)(mH:Measurable H)(j:I):Measurable (fun x=>⟪H x,T j⟫_ℝ):=
    (show Continuous (fun y:X=>⟪y,T j⟫_ℝ) from continuous_id.inner continuous_const).measurable.comp mH
  have gM:Measurable G₀:=Finset.measurable_sum Finset.univ (fun j _=>
    (mb _ (mt U mU j)).mul (mb _ (mt F mF j)))
  have eG(q:Θ×X):G q=D q*G₀ q:=by simp [G,G₀,Finset.mul_sum]
  have proj(H:A→X)(mH:Measurable H)(iH:MemLp H 2 μ)(j:I):
      (fun z:A×X=>⟪ν[H ∘ Prod.fst|MeasurableSpace.comap O inferInstance] z,T j⟫_ℝ)=ᵐ[ν]
        (fun z=>B (O z) (fun x=>⟪H x,T j⟫_ℝ)):=by
    let C:=innerSL ℝ (T j)
    have cm:=C.comp_condExp_comm (m:=MeasurableSpace.comap O inferInstance) ((iH.comp_fst (stdGaussian X)).integrable (by norm_num))
    have e₁:(C:X→ℝ) ∘ ν[H ∘ Prod.fst|MeasurableSpace.comap O inferInstance]=
        (fun z:A×X=>⟪ν[H ∘ Prod.fst|MeasurableSpace.comap O inferInstance] z,T j⟫_ℝ):=by
      funext z
      exact real_inner_comm _ _
    have e₂:(C:X→ℝ) ∘ (H ∘ (Prod.fst:A×X→A))=(fun x=>⟪H x,T j⟫_ℝ) ∘ Prod.fst:=
      funext fun _=>real_inner_comm _ _
    change (C:X→ℝ) ∘ ν[H ∘ Prod.fst|MeasurableSpace.comap O inferInstance]=ᵐ[ν]
      ν[(C:X→ℝ) ∘ (H ∘ Prod.fst)|MeasurableSpace.comap O inferInstance] at cm
    rw [e₁,e₂] at cm
    exact cm.trans (VisitTerminalTrueSidePosterior.original μ S mS R mR _ (mt H mH j)
      ((iH.inner_const (T j)).integrable (by norm_num)) hv)
  have ePair:(fun z=>G₀ (O z))=ᵐ[ν] (fun z=>⟪ν[U ∘ Prod.fst|MeasurableSpace.comap O inferInstance] z,ν[F ∘ Prod.fst|MeasurableSpace.comap O inferInstance] z⟫_ℝ):=by
    filter_upwards [ae_all_iff.2 (proj U mU iU),ae_all_iff.2 (proj F mF iF)] with z hu hf
    rw [←T.sum_inner_mul_inner]
    apply Finset.sum_congr rfl
    intro j _
    have hr:⟪T j,ν[F ∘ Prod.fst|MeasurableSpace.comap O inferInstance] z⟫_ℝ=
        ⟪ν[F ∘ Prod.fst|MeasurableSpace.comap O inferInstance] z,T j⟫_ℝ:=real_inner_comm _ _
    exact (congrArg₂ (fun a b:ℝ=>a*b) (hu j) (hr.trans (hf j))).symm
  calc
    _=∫q,(ENNReal.ofReal (D q)).toReal • G₀ q ∂V:=by
      apply integral_congr_ae
      filter_upwards with q
      rw [ENNReal.toReal_ofReal (d0 q),smul_eq_mul,eG]
    _=∫q,G₀ q ∂V.withDensity (ENNReal.ofReal ∘ D):=
      (integral_withDensity_eq_integral_toReal_smul mD.ennreal_ofReal
        (ae_of_all _ fun _=>ENNReal.ofReal_lt_top) G₀).symm
    _=∫z,G₀ (O z) ∂ν:=by rw [←hLaw];exact integral_map mO.aemeasurable gM.aestronglyMeasurable
    _=_:=integral_congr_ae ePair
end
end ColdStartV13.VisitTerminalDirectRawBasisLaw
#print axioms ColdStartV13.VisitTerminalDirectRawBasisLaw.actual
