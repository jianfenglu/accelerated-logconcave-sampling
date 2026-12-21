import ColdStartV13.V0903QuantitativeNoisySample
import ColdStartV13.V0903QuantitativeCurvatureMaximum
import ColdStartV13.VisitGainTimeTableMaximumFinite
import ColdStartV13.V0903QuantitativeDiagonalLength
import ColdStartV13.V0903QuantitativeOmegaSelected
import ColdStartV13.V0903QuantitativeLengthOmegaPaid
import ColdStartV13.V0903TimeOriginalFamily
import ColdStartV13.V0903QuantitativeOriginal

/-! Integrate the genuine interpolated noisy-row price with the same
original fitted phase, selecting the terminal curvature comparison only
under the survival law. -/
namespace ColdStartV13.V0903QuantitativeNativeNoisyLength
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



def gap {m d:ℕ}(L:ℝ)(μ:Measure (State d (m+1)))(f:State d (m+1)→ℝ)
    (J:Space d→ℝ)(η:Fin m→ℝ)(i:Fin m):ℝ≥0∞:=
  ENNReal.ofReal (V0903QuantitativeNoisySample.signedGap L μ f J η i)

set_option maxHeartbeats 900000 in
theorem actual : ∃ Amin B₀ : ℕ,∀{d : ℕ}(D : Data d),Amin≤D.A →0<d→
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

          let i:Fin (physicalCount D.p h+Wn D.p h):=⟨0,by
            have h₀:0<physicalCount D.p h:=Nat.zero_lt_succ _
            omega⟩
          let F:=fun s=>gap D.L (old s) (f s) J₁ (η s) i
          let b:=|exp 2+2*((2*(4*VisitGeneralMixedNormalize.price B₀ D.L (1/8) (1/2))*exp 3)*(exp 2+1))|
          let Bk:=ENNReal.ofReal (5*D.a*VisitCoefficientPrecisionCeiling.cap D)*ClockScheduledHstarPrice.Data.excess Λ ν
          let c:=ENNReal.ofReal (cutoffConstant D.L)
          let z:=ENNReal.ofReal (tailConstant D.L)
          ∀ r:ℝ,0<r→
          (∫⁻s,F s ∂VisitLengthDensity.law d step)≤
            ENNReal.ofReal (b+8*r*b^2)*(c*(bill+R)+z*((cap+R)*ENNReal.ofReal VisitLengthDensity.hi))+
            ENNReal.ofReal ((32*r)⁻¹)*(c*(4*D.maximum step Λ)+z*(Bk*ENNReal.ofReal VisitLengthDensity.hi)+R):=by
  obtain ⟨a,src⟩:=V0903QuantitativeOmegaSelected.actual
  obtain ⟨a',B₀,noise⟩:=V0903QuantitativeOriginal.actual
  refine ⟨max a a',B₀,?_⟩
  intro d D hA hd X h T ξ prior ν J₀ J₁
  obtain ⟨H,C₀,C,es,ec,all⟩:=src D ((le_max_left _ _).trans hA)
  obtain ⟨_,C'',_,ec'',_,native⟩:=noise D ((le_max_right _ _).trans hA) hd
  have same:C=C'':=Equiv.ext (fun x=>congrFun ((ec 0 0).trans (ec'' 0 0).symm) x)
  rw [←same] at native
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
  obtain ⟨surv,rough⟩:=rest ζ v hv
  obtain ⟨kOld,dOld,pOld,_,family⟩:=family hist step ζh
  refine ⟨kOld,dOld,pOld,?_⟩
  intro f
  have law(s:ℝ)(hs:s∈Icc (0:ℝ) (1/16)):old s=densityLaw (vol d (M D.p h)) (f s):=
    ((family s hs).2.2.2.1.self_of_nhds).1
  refine ⟨law,?_⟩
  intro i F b₁ Bk c z r hr
  have hξ:0<ξ:=(VisitPostChartClockRank.parameters D.hA (zero_le_one.trans D.hk) D.hku).2.1
  obtain ⟨prob,_,_,hKL,nK,_⟩:=VisitTerminalRoughCanonicalSource.actual D h hξ hist step
  let : IsProbabilityMeasure ν:=prob
  let u:=VisitStackAuxiliaryBPDeckFits.oneClock D
  let row:=D.Z V0903QuantitativeCurvatureMaximum.time.2 u Λ ζ none
  obtain ⟨mRow,hM⟩:=V0903QuantitativeCurvatureMaximum.actual D step Λ u ζ
  let eStar:=(2:ℝ)^(-4*(D.L:ℝ))*(1+I.toReal+(Kex Λ ν).toReal)
  have ne:0≤eStar:=by dsimp only [eStar];positivity
  apply V0903QuantitativeDiagonalLength.actual d step (by exact_mod_cast D.pars.2.2 : 1≤(D.L:ℝ)) Q row F
    mRow (b:=b₁) (r:=r) (e:=eStar) (abs_nonneg _) hr ne surv rough hM
    (fun s _=>VisitGainTimeTableMaximumFinite.row D V0903QuantitativeCurvatureMaximum.time.2 u Λ ν hKL ζ none s)
  intro g s
  obtain ⟨_,ff,PP,lff,lPP,cPP,pPP,dff,pff,_,_,dJ,orig⟩:=native hist step 0 g 0 ζ
  have pEq:PP=P:=VisitTerminalSameDensityTame.same volume PP P cPP.continuous lP.2.1.continuous
    (fun x=>(pPP x).le) (fun x=>(lP.2.2 x).le) (lPP.symm.trans lP.1)
  subst PP
  have hs:s∈Icc (0:ℝ) (1/16):=VisitGaussianDirection.sampleLength_small g 0
  have eOld:=congrArg (fun t=>Measure.map C t) (V0903TimeOriginalFamily.sampled D hist step 0 g 0 ζh)
  have lf:old s=densityLaw (vol d (M D.p h)) ff:=eOld.symm.trans lff
  let : (vol d (M D.p h)).IsAddHaarMeasure:=by unfold vol;infer_instance
  have hpos : ∀z,0<f s z := (VisitTerminalBetaTameLogGradient.actual (f s) (family s hs).1).1
  have eq:ff=f s:=VisitTerminalSameDensityTame.same _ _ _ dff.continuous (family s hs).2.1.continuous
    (fun z=>(pff z).le) (fun z=>(hpos z).le) (lf.symm.trans (law s hs))
  let I₀:=rms Λ (intrinsic (dens P) J₀)
  let K₀:=(InformationTheory.klDiv Λ (ν.prod (stdGaussian X))).toReal-(InformationTheory.klDiv Λ.fst ν).toReal
  have nI:0≤I₀:=integral_nonneg fun _=>sq_nonneg _
  have ie:I.toReal=I₀:=ENNReal.toReal_ofReal nI
  have ke:(Kex Λ ν).toReal=K₀:=ENNReal.toReal_ofReal nK
  obtain ⟨j,nj,jb,bound⟩:=V0903QuantitativeNoisySample.actual_signedGap D hd H C₀ C (ec 0 0) es hist step 0 g 0 ζ i k (v s) u hk ff dff.continuous pff lff dJ B₀ I₀ K₀ nI nK orig
  have hEnd : (2:ℝ)^(-4*(D.L:ℝ))*(1+I₀+K₀)=eStar := by
    dsimp only [eStar]
    rw [ie,ke]
  have hOmega (p : ℝ) :
      V0903QuantitativeOmega.native D H
        (phaseLaw D.frame (D.H-1) (Precision.ξ D.A D.k D.κ) hist (step+1)) ζ C₀ C
        (smoothedPotential (gibbs (scaledPotential D.U D.a)) (sqrt (1-(1/2:ℝ)^2)))
        (k p) (sampleLength (1/16) g 0) p (v s p)=Q s p := rfl
  have hRowValue :
      (D.Z V0903QuantitativeCurvature.time.2 u
        (phaseLaw D.frame (D.H-1) (Precision.ξ D.A D.k D.κ) hist (step+1)) ζ none
        (sampleLength (1/16) g 0)).toReal=(row s).toReal := rfl
  let price := exp 2+2*((2*(4*VisitGeneralMixedNormalize.price B₀ D.L (1/8) (1/2))*exp 3)*(exp 2+1))
  have hprice : price≤b₁ := le_abs_self price
  refine ⟨j,nj,?_,?_⟩
  · dsimp only at jb
    simpa only [hOmega,hEnd] using jb
  · let e := paddedRows_length D.p (h+1) (Wn D.p h) g 0
    let R' := fun l=>reduceAt ζh (Fin.cast e l)
    let m := physicalCount D.p h+Wn D.p h
    let η' : Fin m→ℝ := fun l=>reduced (paddedCoeff D.p (h+1) (Wn D.p h) g 0) R' (l.cast e.symm)
    let μ' := (reindex (congrArg (·+1) e)
      (inputLaw D.frame h ξ hist step (h+1) (Wn D.p h) 0 g 0 (paths D.p h) R')).map C
    let row' := (D.Z V0903QuantitativeCurvature.time.2 u
      (phaseLaw D.frame (D.H-1) (Precision.ξ D.A D.k D.κ) hist (step+1)) ζ none
      (sampleLength (1/16) g 0)).toReal
    let amount := price*(j+sqrt (j*(row'+(2:ℝ)^(-4*(D.L:ℝ))*(1+I₀+K₀))))
    have hBound : V0903QuantitativeNoisySample.signedGap D.L μ' ff J₁ η' i≤amount := bound
    have en : gap D.L μ' ff J₁ η' i≤ENNReal.ofReal amount := ENNReal.ofReal_le_ofReal hBound
    have hμ' : μ'=old s := eOld
    have hη' : η'=η s := (VisitStackAuxiliaryCompactColumn.literal ζh g 0).symm
    have hGap : gap D.L μ' ff J₁ η' i=F s := by
      calc
        _ = gap D.L (old s) ff J₁ η' i := congrArg (fun N=>gap D.L N ff J₁ η' i) hμ'
        _ = gap D.L (old s) (f s) J₁ (η s) i :=
          congrArg₂ (fun u a=>gap D.L (old s) u J₁ a i) eq hη'
        _ = _ := rfl
    have hAmount : amount=price*(j+sqrt (j*((row s).toReal+eStar))) :=
      congrArg (fun u=>price*(j+sqrt (j*u))) (congrArg₂ (·+·) hRowValue hEnd)
    calc
      F s = gap D.L μ' ff J₁ η' i := hGap.symm
      _ ≤ ENNReal.ofReal amount := en
      _ = ENNReal.ofReal (price*(j+sqrt (j*((row s).toReal+eStar)))) :=
        congrArg ENNReal.ofReal hAmount
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hprice (add_nonneg nj (sqrt_nonneg _)))
end
end ColdStartV13.V0903QuantitativeNativeNoisyLength
#assert_standard_axioms ColdStartV13.V0903QuantitativeNativeNoisyLength.actual
