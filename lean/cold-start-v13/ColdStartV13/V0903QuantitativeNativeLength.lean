import ColdStartV13.V0903QuantitativeSignedSelected
import ColdStartV13.V0903QuantitativeLengthOmegaPaid
import ColdStartV13.V0903TimeOriginalFamily

/-! Integrate the signed first projection using a single authentic all-length
chart likelihood. Identify the sampled Haar law and every physical coefficient
before applying the common whole-tree cap. -/
namespace ColdStartV13.V0903QuantitativeNativeLength
open Set Real MeasureTheory ProbabilityTheory InformationTheory WithLp
open VisitArrayConditioning VisitNativeAncestralDensity VisitNativeTraceRead
open VisitReducedInitialRow VisitReducedArrayGainGeometry VisitActualMixedGainTape
open VisitTerminalUnitTaggedDensity VisitActualTraceSlots VisitController
open ClockScheduledRetainedColumn (Reduction)
open ClockScheduledHstarPrice (Data)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open VisitStackAuxiliaryCompactColumn (reduceAt reduceAt_mem)
open VisitStackAuxiliaryFullLabels (M paths paths_inj)
open VisitOuterArithmetic (sampleLength)
open VisitJointPhaseWhite (Joint)
open VisitObservedPhaseWhite (momentumObservedLaw)
open VisitSubarrayCoordinates (spareCompletion)
open VisitSparePhysical (observedColumn precisionGain)
open VisitTerminalActualUpperLaw (pack)
open VisitTerminalCalibratedDirect (lo hi)
open VisitTerminalPaddedFrame (rho)
open VisitTerminalComplementLift (vec)
open VisitAmbientGainPDE (raw)
open VisitChartContinuity (obs)
open VisitStackAuxiliaryBPNativeShear (shearAmbient)
open VisitEdropNativeImpulseMap (chartMap)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFixedLengthObservedLaw (wide take measurable_take)
open VisitActualNativeMomentumEnergy (observedMark)
open ExponentialSquareMoment
open RelativeDeBruijn (densityLaw)
open GibbsCurvature HeatTail GaussianConvolution
open VisitTerminalBetaPhysicalKeepRead (after)
open VisitTerminalPaddedFrame (ncol act ldir dirs)
open VisitTerminalOriginalPhaseVectors (momentum position)
open VisitTerminalCalibratedDirect (hi)
open V0903QuantitativeSignedRead (signed)
open VisitTerminalFrozenSide (Z side slot)
open VisitTerminalRankLift (gain)
open VisitTerminalBetaFlatWeakFrame (read)
open VisitTerminalBetaRowNormal (betaPath)
open V0903QuantitativeFirstSource (fullKL diagonalKL)
open V0903QuantitativeJointUpper (two)
open OuterTableColumns (bracketMeasure)
open VisitPrecisionAverage (average endPoint)
open VisitTerminalCombinedRoughCap (rms)
open VisitTerminalSourceRelativeDensity (dens)
open VisitTerminalSourcePositionFisher (intrinsic)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open ClockSurvivalTablePrice (survivalMeasure)
open OuterTableColumns (bracketMeasure)
open GibbsCurvature
open HeatTail (heatLaw)
open GaussianConvolution (smoothedPotential)
open ClockScheduledHstarPrice.Data (pricePolynomial)
open VisitTerminalAllMarkOmega (charge budget)
open VisitTerminalNativeTail (Kex)
open VisitPrecisionAverage (endPoint)
open RelativeDeBruijn (densityLaw)

open VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open VisitLengthEnds (cutoffConstant tailConstant)
open V0903TimeOriginalFamily (fill)
open scoped MeasureTheory ContDiff ENNReal
noncomputable section
local notation "Wn" => VisitStackAuxiliaryFullLabels.size


def cost {m d:ℕ}(L:ℝ)(μ:Measure (State d (m+1)))(f:State d (m+1)→ℝ)
    (J:Space d→ℝ)(η:Fin m→ℝ)(i:Fin m):ℝ≥0∞:=
  let γ:=stdGaussian (Space d)
  let B:=μ.prod γ
  let P:=B.prod γ
  let x:=peek (d:=d) (Fin.last m)
  let y:=fun t:State d (m+1)=>t.1
  let body:=fun t:State d (m+1)=>fun j:Fin m=>peek j.castSucc t
  let U:=position f J
  let Z₀:=momentum f (ldir η)
  let F₀:=momentum f (act η-ldir η)
  let A:=fun p=>signed B (hi y body x η p) (U ∘ Prod.fst) (Z₀ ∘ Prod.fst)
  let B₁:=fun p=>signed P (lo y body x η i (1/p) p) (fun t=>U t.1.1) (fun t=>Z₀ t.1.1+(1+1/p) • F₀ t.1.1)
  ENNReal.ofReal |average L A-average L B₁|

set_option maxHeartbeats 600000 in
theorem actual : ∃ Amin : ℕ,∀{d : ℕ}(D : Data d),Amin≤D.A →0<d→
    let X := Space d
    let h := D.H-1
    let T := State d (M D.p h)
    let ξ := Precision.ξ D.A D.k D.κ
    let μ := gibbs (scaledPotential D.U D.a)
    let ν := heatLaw μ 1
    let J₀ := smoothedPotential μ 1
    let J₁ := smoothedPotential μ (Real.sqrt (1-(1/2:ℝ)^2))
    ∃ (H : D.H=h+1) (C₀ C : T≃T),
      (⇑C=shearAmbient (p:=D.p) (h:=h) (1/2) ∘ ⇑C₀) ∧
      (∀a b,(C:T→T)=chartMap D.frame a b) ∧
      ∀(hist : ℕ→ℝ×ℝ)(step : ℕ),
      let Λ := phaseLaw D.frame h ξ hist (step+1)
      let _ : IsProbabilityMeasure Λ := (phaseLaw_hasMoment D.frame h ξ hist (step+1)).1
      ∃(P : Joint X→ℝ)(k : ℝ→Joint X→ℝ),
        (Λ.map (WithLp.toLp 2)=densityLaw volume P ∧ ContDiff ℝ 2 P ∧ ∀x,0<P x) ∧
        (∀p,10≤p→ContDiff ℝ 2 (k p) ∧ (∀z,0<k p z) ∧
          (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map (WithLp.toLp 2)=
            densityLaw (stdGaussian (Joint X)) (k p)) ∧
        let I := ENNReal.ofReal (rms Λ (intrinsic (dens P) J₀))
        ∀(ζ : Reduction D.p D.H)(v : ℝ→ℝ→Fin (M D.p h)→ℝ),
        (∀s∈Icc (0:ℝ) (1/16),∀p,10≤p→∑j,(v s p j)^2≤4) →

        let bill:=4*((((ENNReal.ofReal (D.q⁻¹^8)+1)*charge D.q+ENNReal.ofReal (D.q⁻¹^100)*pricePolynomial D.q⁻¹)*
            ENNReal.ofReal D.a*budget D step Λ ν I)+I)
        let cap:=4*(ENNReal.ofReal (D.q⁻¹^577)*(1+Kex Λ ν)+I)
        let R:=ENNReal.ofReal ((2:ℝ)^(-4*(D.L:ℝ))*(1+I.toReal+(Kex Λ ν).toReal))
        let ζh:Reduction D.p (h+1):=H ▸ ζ
        let η:=physicalCoeffs ζh
        let b:=fun s=>spareCompletion (η s)
        let old:=fun s=>(fill Λ (b s)).map C
        ∃ kOld:Joint X→ℝ,ContDiff ℝ 2 kOld ∧ (∀z,0<kOld z) ∧
          let f:=fun s=>obs C (raw kOld (b s))
          (∀s∈Icc (0:ℝ) (1/16),old s=densityLaw (vol d (M D.p h)) (f s)) ∧
          ∀i:Fin (physicalCount D.p h+Wn D.p h),
          let F:=fun s=>cost D.L (old s) (f s) J₁ (η s) i
          (∫⁻s,F s ∂VisitLengthDensity.law d step)+(∫⁻s,F s ∂V0903QuantitativeLengthDominance.slope)≤
            ENNReal.ofReal (cutoffConstant D.L)*(V0903QuantitativeLengthOmegaPaid.factor D.L*(bill+R))+
              ENNReal.ofReal (tailConstant D.L)*((V0903QuantitativeLengthOmegaPaid.factor D.L*(cap+R))*ENNReal.ofReal VisitLengthDensity.hi):=by
  obtain ⟨a,src⟩:=V0903QuantitativeSignedSelected.selected
  refine ⟨a,?_⟩
  intro d D hA hd X h T ξ prior ν J₀ J₁
  obtain ⟨H,C₀,C,es,ec,all⟩:=src D hA hd
  obtain ⟨C',⟨E,eC'⟩,rows,_,family⟩:=V0903TimeOriginalFamily.all_times D
  have eC:C=C':=Equiv.ext (fun x=>congrFun ((ec 0 0).trans
    (V0903SelectedChart.actual D.frame D.p1 0 0 C' E eC' (rows 0 0)).symm) x)
  rw [←eC] at family
  refine ⟨H,C₀,C,es,ec,?_⟩
  intro hist step Λ _
  obtain ⟨P,k,lP,hk,rest⟩:=all hist step
  refine ⟨P,k,lP,hk,?_⟩
  intro I ζ v hv bill cap R ζh η b old
  let Q:=fun s p=>V0903QuantitativeOmega.native D H Λ ζ C₀ C J₁ (k p) s p (v s p)
  obtain ⟨surv,rough,point⟩:=rest ζ v hv
  obtain ⟨kOld,dOld,pOld,_,family⟩:=family hist step ζh
  refine ⟨kOld,dOld,pOld,?_⟩
  intro f
  have law(s:ℝ)(hs:s∈Icc (0:ℝ) (1/16)):old s=densityLaw (vol d (M D.p h)) (f s):=
    ((family s hs).2.2.2.1.self_of_nhds).1
  refine ⟨law,?_⟩
  intro i F
  apply V0903QuantitativeLengthOmegaPaid.first d step (by exact_mod_cast D.pars.2.2 : 1≤(D.L:ℝ)) Q F surv rough
  intro g s m
  obtain ⟨f',lf',df',pf',pay⟩:=point 0 g 0 i
  have hs:s∈Icc (0:ℝ) (1/16):=VisitGaussianDirection.sampleLength_small g 0
  have eOld:=congrArg (fun u=>Measure.map C u) (V0903TimeOriginalFamily.sampled D hist step 0 g 0 ζh)
  have l:(old s)=densityLaw (vol d (M D.p h)) f':=eOld.symm.trans lf'
  have hpos : ∀z,0<f s z :=
    (VisitTerminalBetaTameLogGradient.actual (f s) (family s hs).1).1
  let : (vol d (M D.p h)).IsAddHaarMeasure:=by unfold vol;infer_instance
  have eq:f'=f s:=VisitTerminalSameDensityTame.same _ f' (f s) df'.continuous (family s hs).2.1.continuous
    (fun z=>(pf' z).le) (fun z=>(hpos z).le) (l.symm.trans (law s hs))
  have eη:=VisitStackAuxiliaryCompactColumn.literal ζh g 0
  change cost D.L _ f' J₁ _ i≤_ at pay
  rw [eq,eOld,←eη] at pay
  exact pay
end
end ColdStartV13.V0903QuantitativeNativeLength
#assert_standard_axioms ColdStartV13.V0903QuantitativeNativeLength.actual
