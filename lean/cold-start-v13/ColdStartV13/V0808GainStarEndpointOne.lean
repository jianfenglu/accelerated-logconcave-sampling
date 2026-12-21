import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarPostPair
import ColdStartV13.V0808GainStarChartBinding
import ColdStartV13.V0808GainStarHeightCast
import ColdStartV13.V0106SharedMeasuredEndpoint
import ColdStartV13.V0903QuantitativeSignedSource
import ColdStartV13.V0903QuantitativeSignedPrice
import ColdStartV13.V0903QuantitativeOmegaSelected
import ColdStartV13.V0903QuantitativeLengthRealize
import ColdStartV13.V0808CanonicalOldLikelihood
import ColdStartV13.V0808StarCompactGainDerivative

/-! The θ=1 native angular endpoint is the original high projected
signed score pair, on the original full-tree length/precision law. -/
namespace ColdStartV13.V0808GainStarEndpointOne
open Set MeasureTheory ProbabilityTheory
open scoped ContDiff ENNReal BigOperators
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open VisitStackAuxiliaryCompactColumn (reduceAt)
open V0808GainNativeTangents (compactPath)
open V0808UniformGainColumn (uniformRetained)
open VisitStackAuxiliaryFullLabels (M size)
open VisitActualTraceSlots (physicalCount)
open VisitTerminalAllNodeTape (B)
open VisitTerminalFullArrayPack (native)
open VisitStackAuxiliaryBPNativeShear (shearPack shearAmbient)
open VisitNativeTraceRead (peek)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open VisitSubarrayCoordinates (spareCompletion)
open VisitJointPhaseWhite (Joint)
open VisitObservedPhaseWhite (momentumObservedLaw)
open VisitSparePhysical (precisionGain)
open VisitChartContinuity (obs)
open VisitAmbientGainPDE (raw raw_jets)
open VisitLengthDensity (law lo hi)
open VisitOuterArithmetic (sampleLength)
open VisitActualMixedGainTape VisitReducedInitialRow
open VisitReducedArrayGainGeometry (reduced)
open VisitTerminalUnitTaggedDensity (inputLaw)
open VisitStackAuxiliaryFullLabels (paths)
open VisitEdropNativeImpulseMap (chartMap)
open V0808GainEndpointStarMaterial (StarMaterial)
open V0808GainStarPreshearPayoff (starCoeff)
open V0808PaidGainHessian (prior)
open V0808StarCompactGainDerivative (expected)
open V0808StarCompactGainInputs (allowed allowed_eq)
open V0808UniformGainColumn (scaledReduction)
open V0903TimeUnitEndpoint (unit)
open V0903TimeOriginalFamily (fill)
open V0106SharedMeasuredEndpoint (fullPair)
open V0106PrefixReceiver (n theta)
open V0808CanonicalOldLikelihood (canonical)
open RelativeDeBruijn (densityLaw)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment length baseLaw)
open ComparisonPhysicalDraws (frozenImpulse)
open ComparisonMomentStep (beforeNoiseLaw)
open GaussianConvolution (smoothedPotential smoothedPotential_contDiff)
open OuterTableColumns (bracketMeasure)
open VisitPrecisionAverage (endPoint)
open VisitTerminalNativeTail (Kex)
open HeatTail (heatLaw)
open VisitTerminalOriginalPhaseVectors (position momentum)
open VisitTerminalCalibratedDirect (hi)
open VisitTerminalPaddedFrame (ldir)
open V0903QuantitativeSignedRead (signed)
open private tape_integrable old_moments from ColdStartV13.V0903QuantitativeSignedPrice
open private gamma_open from ColdStartV13.VisitEdropOriginalLikelihoodBorel
noncomputable section
local notation "r" => (1-(1/2:ℝ)^2)

private theorem shear_inj {d : ℕ} (C : Data d) :
    Function.Injective (shearAmbient (p:=C.p) (h:=n C) (d:=d) (1/2)) := by
  intro y z h
  let a := VisitTerminalAllLabels.slot (p:=C.p) (h:=n C) none
  change (y.1+(1/2:ℝ) • peek a y,y.2)=(z.1+(1/2:ℝ) • peek a z,z.2) at h
  have h₂ := congrArg Prod.snd h
  change y.2=z.2 at h₂
  have h₁ := congrArg Prod.fst h
  change y.1+(1/2:ℝ) • peek a y=z.1+(1/2:ℝ) • peek a z at h₁
  have he : peek a y=peek a z := congrArg (ComparisonPhysicalDraws.readBlock a) h₂
  rw [he] at h₁
  exact Prod.ext (add_right_cancel h₁) h₂

set_option maxHeartbeats 2250000 in
theorem actual :
    ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d),Amin≤C.A → 0<d →
    ∀ (H : C.H=n C+1) (E : State d (M C.p (n C))≃State d (M C.p (n C)))
      (c : Fin (M C.p (n C))→ℝ), StarMaterial C H E c →
    ∀(hist : ℕ→ℝ×ℝ) (step : ℕ),
    let Λ := phaseLaw C.frame (n C) (theta C) hist (step+1)
    letI := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
    let ℓ := length (hist step).1 (hist step).2
    let P := beforeNoiseLaw (phaseLaw C.frame (n C) (theta C) hist step) (baseLaw C.p (n C+1) d) ℓ
      (frozenImpulse C.frame (n C) (hist step).1 (hist step).2)
    let k := canonical P ℓ (theta C)
    let ζ := unit C.p (n C)
    ∀ᵐ s ∂law d step,
      Integrable (fun p=>expected Λ ζ s p E (k p) (prior C) r (lift c).adjoint 1) (bracketMeasure C.L) ∧
      fullPair C hist (step+1) s=∫p,expected Λ ζ s p E (k p) (prior C) r (lift c).adjoint 1 ∂bracketMeasure C.L := by
  obtain ⟨Amin,hOmega⟩ := V0903QuantitativeOmegaSelected.actual
  refine ⟨Amin,?_⟩
  intro d C hA hd H E c hStar hist step Λ ℓ P k ζ
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
  have hξ : 0<theta C := (VisitPostChartClockRank.parameters C.hA (zero_le_one.trans C.hk) C.hku).2.1
  let ζ₀ : Reduction C.p C.H := H.symm ▸ ζ
  let J := smoothedPotential (prior C) (Real.sqrt r)
  have hJ : ContDiff ℝ 2 J := smoothedPotential_contDiff (prior C) (Real.sqrt_pos.mpr (by norm_num : 0<r))
  obtain ⟨Es,hEs,hPost⟩ := V0808GainStarChartBinding.post_rows C H E c hStar 0 0
  let F := native (Es.trans (shearPack (1/2)))
  have hC : ⇑F=chartMap C.frame 0 0 :=
    V0903SelectedChart.actual C.frame C.p1 0 0 F (Es.trans (shearPack (1/2))) rfl hPost
  have hFac : ⇑F=shearAmbient (p:=C.p) (h:=n C) (1/2) ∘ ⇑E := by
    have he := VisitStackAuxiliaryBPNativeShear.factor Es (1/2)
    rw [←hEs] at he
    exact he
  have hF : F=V0106SharedMeasuredEndpoint.chart C :=
    Equiv.ext (fun y=>congrFun (hC.trans (V0106SharedMeasuredEndpoint.chart_is_physical C).symm) y)
  have hFC : ContDiff ℝ 3 F := hF.symm ▸ (V0106SharedMeasuredEndpoint.chart_smooth C).1
  have hFI : ContDiff ℝ 3 F.symm := hF.symm ▸ (V0106SharedMeasuredEndpoint.chart_smooth C).2
  have hMaterial : StarMaterial C H E c := hStar
  obtain ⟨Es',hEs',_,hEsC,hEsI,_⟩ := hMaterial
  have hE : ContDiff ℝ 3 E := hEs'.symm ▸ (VisitTerminalFullArrayPack.actual Es' hEsC hEsI).1
  have hI : ContDiff ℝ 3 E.symm :=
    hEs'.symm ▸ (VisitTerminalFullArrayPack.actual Es' hEsC hEsI).2.1
  obtain ⟨_H₀,E₀,F₀,hFac₀,hC₀,hPrices⟩ := hOmega C hA
  have hFF : F₀=F := Equiv.ext (fun y=>congrFun ((hC₀ 0 0).trans hC.symm) y)
  have hEE : E₀=E := by
    apply Equiv.ext
    intro y
    exact shear_inj C ((congrFun hFac₀ y).symm.trans ((congrArg (fun f : State d (M C.p (n C))≃State d (M C.p (n C))=>f y) hFF).trans
      (congrFun hFac y)))
  obtain ⟨_Q,k₀,_,hk₀,hP⟩ := hPrices hist step
  have hP₀ := (hP ζ₀ (fun _ _=>0) (fun _ _ _ _=>by simp)).2
  have hCast : (H ▸ ζ₀ : Reduction C.p (n C+1))=ζ := V0808GainStarHeightCast.round H ζ
  have hUnitScale : scaledReduction ζ (allowed (1:ℝ))=ζ := by
    have hh : (allowed (1:ℝ):ℝ)=1 := allowed_eq (show (1:ℝ)∈Icc 0 1 from ⟨by norm_num,le_rfl⟩)
    funext i
    apply Subtype.ext
    change (allowed (1:ℝ):ℝ)*((ζ i):ℝ)=((ζ i):ℝ)
    rw [hh,one_mul]
  have hsSupp : ∀ᵐ s ∂law d step,s∈Ioo lo hi := by
    rw [VisitLengthDensity.law_eq_density,ae_withDensity_iff VisitLengthDensity.density_measurable.ennreal_ofReal]
    apply ae_of_all
    intro s hs
    by_contra h
    simp [VisitLengthDensity.density,h] at hs
  filter_upwards [hsSupp] with s hs
  obtain ⟨g,hg⟩ := V0903QuantitativeLengthRealize.realize hs
  have hs₀ : s∈Icc (0:ℝ) (1/16) :=
    ⟨(by norm_num : (0:ℝ)≤1/32).trans hs.1.le,hs.2.le⟩
  let f := V0106SharedMeasuredEndpoint.observed C (V0106SharedMeasuredEndpoint.old C hist (step+1)) s
  have hOrig := V0106SharedMeasuredEndpoint.positiveOld_spec C hist step
  have hfLaw : (fill Λ (spareCompletion (physicalCoeffs ζ s))).map F=
      densityLaw (vol d (M C.p (n C))) f := by
    rw [hF]
    exact hOrig.2.2 s hs₀
  have hfR := raw_jets _ hOrig.1 hOrig.2.1 (spareCompletion (physicalCoeffs ζ s))
  let μ := vol d (M C.p (n C))
  let : μ.IsAddHaarMeasure := by unfold μ vol; infer_instance
  have hf := (VisitFullArrayChart.positive_C2_density_of_chart μ (V0106SharedMeasuredEndpoint.chart C)
    (V0106SharedMeasuredEndpoint.chart_smooth C).1 (V0106SharedMeasuredEndpoint.chart_smooth C).2
    _ hfR.1 hfR.2).2
  have hSample := V0903TimeOriginalFamily.sampled C hist step 0 g 0 ζ
  rw [hg] at hSample
  let e := paddedRows_length C.p (n C+1) (size C.p (n C)) g 0
  let R := fun j : Fin (paddedRows C.p (n C+1) (size C.p (n C)) g 0).length=>
    reduceAt ζ (j.cast e)
  have hOld :
      (reindex (congrArg (·+1) e)
        (inputLaw C.frame (n C) (theta C) hist step (n C+1) (size C.p (n C)) 0 g 0
          (paths C.p (n C)) R)).map F=densityLaw μ f :=
    (congrArg (Measure.map (⇑F)) hSample).trans hfLaw
  have hOld' := hOld
  dsimp only [R] at hOld'
  rw [←hCast] at hOld'
  have hη : (fun j : Fin (physicalCount C.p (n C)+size C.p (n C))=>reduced (paddedCoeff C.p (n C+1) (size C.p (n C)) g 0) R (j.cast e.symm))=
      physicalCoeffs ζ s := by
    have h := (VisitStackAuxiliaryCompactColumn.literal ζ g 0).symm
    rw [hg] at h
    exact h
  let i : Fin (physicalCount C.p (n C)+size C.p (n C)) := ⟨0,by
    change 0<(VisitProjectionWeights.physicalWeights C.p (n C+1)).length+1+size C.p (n C)
    omega⟩
  obtain ⟨_,allOld⟩ := VisitTerminalOriginalNoisyRealization.actual
  obtain ⟨_,_,F₁,⟨T₁,hT₁,_⟩,_,_,_,_,_,rows₁,old₁⟩ := allOld C
  have hF₁ : F=F₁ := Equiv.ext (fun y=>congrFun (hC.trans
    (V0903SelectedChart.actual C.frame C.p1 0 0 F₁ T₁ hT₁ (rows₁ 0 0)).symm) y)
  have aOld := old₁ hist step 0 g 0 ζ
  rw [←hF₁] at aOld
  obtain ⟨_,_,g₀,hg₀,hCg₀,hPg₀,_,_,_⟩ := aOld
  have hfA : ContDiff ℝ ω f := by
    have hfg : f=g₀ := VisitTerminalSameDensityTame.same μ f g₀ hf.1.continuous hCg₀.continuous
      (fun z=>(hf.2 z).le) (fun z=>(hPg₀ z).le) (hOld.symm.trans hg₀)
    exact hfg.symm ▸ hCg₀
  let U := (reindex (congrArg (·+1) e)
    (inputLaw C.frame (n C) (theta C) hist step (n C+1) (size C.p (n C)) 0 g 0
      (paths C.p (n C)) R)).map F
  let η := physicalCoeffs ζ s
  let oldU := position f J
  let oldZ := momentum f (ldir η)
  let A := fun p=>signed (U.prod (stdGaussian (Space d)))
    (VisitTerminalCalibratedDirect.hi (fun y : State d (M C.p (n C))=>y.1) (fun y j=>peek j.castSucc y)
      (peek (Fin.last (physicalCount C.p (n C)+size C.p (n C)))) η p)
    (oldU ∘ Prod.fst) (oldZ ∘ Prod.fst)
  obtain ⟨iU,hMom,h4⟩ := old_moments C hd F hC hist step 0 g 0 ζ f hOld hfA hf.2
  let _ : IsProbabilityMeasure U := iU
  obtain ⟨_,_,_,_,_,lj,_,_⟩ := VisitTerminalOriginalTargetReference.actual C.hk C.pars.1 C.hsc C.hU C.hlip C.x₀ C.hmode
    (Real.sqrt_pos.mpr (by norm_num : 0<r)) (Real.sqrt_le_one.mpr (by norm_num : r≤1))
  have hL : 1≤(C.L:ℝ) := by exact_mod_cast C.pars.2.2
  have iA : Integrable A (bracketMeasure C.L) :=
    (tape_integrable hL U hMom f hf.1 hf.2 h4 J lj η i).1
  have hAeq : A=ᵐ[bracketMeasure C.L] (fun p=>expected Λ ζ s p E (k p) (prior C) r (lift c).adjoint 1) := by
    filter_upwards [VisitCoefficientOmegaResidual.supportP C] with p hp
    obtain ⟨hK,hKp,hKL⟩ := (V0808CanonicalOldLikelihood.actual C.frame (n C) hξ hist step).2 p hp.1.le
    obtain ⟨hK₀,hK₀p,hK₀L⟩ := hk₀ p hp.1.le
    let _ : (stdGaussian (Joint (Space d))).IsOpenPosMeasure := gamma_open
    have eqK : k₀ p=k p :=
      VisitTerminalSameDensityTame.same _ _ _ hK₀.continuous hK.continuous
        (fun x=>(hK₀p x).le) (fun x=>(hKp x).le) (hK₀L.symm.trans hKL)
    have hΩ : V0903QuantitativeOmega.native C H Λ ζ₀ E F J (k p) s p 0≠⊤ := by
      have hBound := hP₀ s hs₀ p ⟨hp.1.le,by linarith only [hp.2]⟩
      change V0903QuantitativeOmega.native C _H₀ Λ ζ₀ E₀ F₀ J (k₀ p) s p 0 ≤ _ at hBound
      rw [hEE,hFF,eqK] at hBound
      have hKex : Kex Λ (heatLaw (prior C) 1)≠⊤ := by
        unfold Kex
        exact ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top
        (ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr
          ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ENNReal.add_ne_top.mpr ⟨by norm_num,hKex⟩),ENNReal.ofReal_ne_top⟩))
        hBound
    have hΩg : V0903QuantitativeOmega.native C H Λ ζ₀ E F J (k p)
        (sampleLength (1/16) g 0) p 0≠⊤ := by
      rw [hg]
      exact hΩ
    have hJoint := (V0903QuantitativeSignedSource.actual C hd H E F hC hFac hist step 0 g 0 ζ₀ i
      (p:=p) hp.1.le (k p) hK hKp 0 hKL f hf.1.continuous hf.2 hOld' hJ hΩg).1
    rw [hg,hCast,hη] at hJoint
    have hEq := V0808GainStarPostPair.actual C H Es (hEs ▸ hE) (hEs ▸ hI) hFC hFI
      Λ ζ₀ s p hp.1.le (k p) hK hKp c hStar.choose_spec.2.1
    dsimp only at hEq
    rw [←hEs,hCast] at hEq
    have hELaw : observed Λ ζ₀ s p H E=observed Λ ζ s p rfl E :=
      V0808GainStarHeightCast.observed_eq H Λ ζ s p E
    rw [hELaw] at hEq
    unfold expected
    simp only [hUnitScale]
    have hColumn : compactPath (h:=n C) p (uniformRetained ζ s) (1:ℝ)=column ζ s p := by
      have h := (V0808GainNativeTangents.auxiliary C.p1 ζ hs₀ hp.1.le (allowed (1:ℝ))).2.1
      have hh : (allowed (1:ℝ):ℝ)=1 := allowed_eq (show (1:ℝ)∈Icc 0 1 from ⟨by norm_num,le_rfl⟩)
      simpa only [hh,hUnitScale] using h
    have hFLaw : observed Λ ζ₀ s p H F =
        densityLaw μ (obs F (raw (k p) (column ζ s p))) := by
      have hh := (VisitStackAuxiliaryFixedLengthDensity.actual Λ C.p1 ζ₀ H hs₀ hp.1.le
        (k p) hK hKp hKL F hFC hFI).1
      simpa only [hCast] using hh
    rw [hColumn,←hEq,hFLaw]
    exact hJoint

  refine ⟨iA.congr hAeq,?_⟩
  have hU : U=V0106SharedMeasuredEndpoint.lifted C hist (step+1) s := by
    unfold U V0106SharedMeasuredEndpoint.lifted
    rw [hSample,hF]; rfl
  unfold fullPair V0903QuantitativeTerminalMeans.full
  rw [←hU]
  exact integral_congr_ae hAeq

end
end ColdStartV13.V0808GainStarEndpointOne
#assert_standard_axioms ColdStartV13.V0808GainStarEndpointOne.actual
