import ColdStartV13.V0903SelectedRates
import ColdStartV13.V0903SelectedChart
import ColdStartV13.VisitTerminalOriginalNoisyRealization
import ColdStartV13.VisitTerminalOriginalNoisyEndpointStatement
import ColdStartV13.VisitTerminalRoughOriginalFixedPrecisionCap
import ColdStartV13.VisitStackAuxiliaryBPOriginalHGeom
import ColdStartV13.VisitStackAuxiliaryBPSelectedDeck
import ColdStartV13.VisitTerminalRoughOriginalOrigins

namespace ColdStartV13.V0903QuantitativeOriginal
open Set Real MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitActualTraceSlots
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitTerminalAllNodeTape (N B level)
open ColdStartV13.VisitTerminalAllLayers (full)
open ColdStartV13.VisitTriangularTrace (extend)
open ColdStartV13.VisitTerminalFullArrayPack (native pack)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitLocalActualRayEnvelope (actualLocalReadout)
open ColdStartV13.VisitContinuousReadoutGrowth (rootReadout)
open ColdStartV13.VisitTerminalAllVisitChart (zeroGain)
open ColdStartV13.VisitStackAuxiliaryBPNativeShear (shearPack)
open ColdStartV13.VisitStackAuxiliaryBPDeckFits (oneClock)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M paths slot)
open ColdStartV13.VisitStackAuxiliaryCompactColumn (reduceAt)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.VisitTerminalUnitTaggedDensity ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitController
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open ColdStartV13.VisitTerminalNativeTail (gaussianLocal gaussianInitialScore)
open ColdStartV13.VisitTerminalCombinedRoughCap (rms)
open ColdStartV13.VisitTerminalSourceRelativeDensity (dens)
open ColdStartV13.VisitTerminalSourcePositionFisher (intrinsic)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitPostChartFourthTransport (fourth)
open ColdStartV13.GaussianConvolution (smoothedPotential)
open ColdStartV13.GibbsCurvature ColdStartV13.HeatTail
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ENNReal ContDiff ProbabilityTheory
noncomputable section
set_option maxHeartbeats 950000
local notation "Wn" => VisitStackAuxiliaryFullLabels.size

/-- The interpolated terminal bound and both actual entropy derivatives on one
old analytic density and one original fitted tape. The full chart's *function*
is identified with the explicitly scheduled chart for every address. -/
theorem actual : ∃ (Amin B₀:ℕ),∀{d:ℕ}(D:Data d),Amin≤D.A→0<d→
    let X:=Space d
    let h:=D.H-1
    let ξ:=Precision.ξ D.A D.k D.κ
    let m:=physicalCount D.p h+Wn D.p h
    let T:=gibbs (scaledPotential D.U D.a)
    let ν:=heatLaw T 1
    let J₀:=smoothedPotential T 1
    let r:=sqrt (1-(1/2:ℝ)^2)
    let J:=smoothedPotential T r
    ∃(H:D.H=h+1)(E:State d (M D.p h)≃State d (M D.p h)),
      (∃ E' : VisitTerminalAllNodeTape.B D.p h d≃VisitTerminalAllNodeTape.B D.p h d,
        E=native E') ∧
      (∀g₁ g₂ : ℝ, (E : State d (M D.p h) → State d (M D.p h)) =
        VisitEdropNativeImpulseMap.chartMap D.frame g₁ g₂) ∧
      (∀g₁ g₂ x,let z:=draw g₁ g₂ (pack D.p h d x)
        (E x).1=rootReadout D.frame g₁ g₂ 1 z ∧ (E x).1=x.1+(1/2:ℝ) • peek (slot none) (E x) ∧
        ∀w:N D.p h,(peek (slot (some (.inl w))) (E x),peek (slot (some (.inr w))) (E x))=
          actualLocalReadout D.frame g₁ g₂ w.val zeroGain z) ∧
      ∀ (hist:ℕ→ℝ×ℝ) (step time:ℕ) (g₁ g₂:ℝ) (ζ:Reduction D.p D.H),
        let Λ:=phaseLaw D.frame h ξ hist (step+1)
        let ζh:Reduction D.p (h+1):=H ▸ ζ
        let e:=paddedRows_length D.p (h+1) (Wn D.p h) g₁ g₂
        let R:=fun j=>reduceAt ζh (j.cast e)
        let η : Fin m→ℝ:=fun j=>reduced (paddedCoeff D.p (h+1) (Wn D.p h) g₁ g₂) R (j.cast e.symm)
        let i₀ : Fin m:=⟨0,by
          change 0<physicalCount D.p h+Wn D.p h
          have hp0:0<physicalCount D.p h:=Nat.zero_lt_succ _
          omega⟩
        let μ:=(reindex (congrArg (·+1) e)
          (inputLaw D.frame h ξ hist step (h+1) (Wn D.p h) time g₁ g₂ (paths D.p h) R)).map E
        ∃hμP:IsProbabilityMeasure μ, let : IsProbabilityMeasure μ := hμP
        ∃(f:State d (m+1)→ℝ)(P:Joint X→ℝ),
          μ=densityLaw (vol d (m+1)) f ∧ Λ.map (WithLp.toLp 2)=densityLaw volume P ∧
          ContDiff ℝ 2 P ∧ (∀x,0<P x) ∧
          ContDiff ℝ ω f ∧ (∀z,0<f z) ∧
          (∀(i:Fin m)(p:ℝ),10≤p→ V0903SelectedRates.Rates D μ f η i p) ∧
          η i₀=sampleLength (1/16) g₁ g₂ ∧
          ∃ hJ:ContDiff ℝ 4 J,
          let I:=rms Λ (intrinsic (dens P) J₀)
          let K:=(klDiv Λ (ν.prod (stdGaussian X))).toReal-(klDiv Λ.fst ν).toReal
          VisitTerminalOriginalNoisyEndpointStatement.Bound D μ f η i₀ B₀ I K J hJ := by
  obtain ⟨Amin,hOrigin⟩:=VisitTerminalRoughOriginalOrigins.selected
  obtain ⟨B₀,hReal⟩:=VisitTerminalOriginalNoisyRealization.actual
  refine ⟨Amin,B₀,?_⟩
  intro d D hA hd X h ξ m T ν J₀ r J
  obtain ⟨H,hξ,E,hNative,hE,hI,hInv,hS,hT,hRows,hOld⟩:=hReal D
  refine ⟨H,E,?_,?_,hRows,?_⟩
  · obtain ⟨E',eE,_⟩:=hNative
    exact ⟨E',eE⟩
  · obtain ⟨E',eE,_⟩:=hNative
    exact fun g₁ g₂=>V0903SelectedChart.actual D.frame D.p1 g₁ g₂ E E' eE (hRows g₁ g₂)
  intro hist step time g₁ g₂ ζ Λ ζh e R η i₀ μ
  obtain ⟨hμP,hm,f,hμ,hf,hf₀,ht,hJets,hFour⟩:=hOld hist step time g₁ g₂ ζh
  have hh:h≤D.k := by
    have hh' : D.H≤D.k := Nat.div_le_self _ _
    omega
  have hNative' : ∃E' : VisitTerminalAllNodeTape.B D.p h d≃VisitTerminalAllNodeTape.B D.p h d,E=native E' := by
    obtain ⟨E',eE,_⟩:=hNative
    exact ⟨E',eE⟩
  obtain ⟨c,θ₀,θ,hChart,hC₀,hI₀,hI₀R,hc,hc₀,hc₀I,hcL,hcLI,th₀,thone,th,hCenter,hCenterR⟩:=
    VisitStackAuxiliaryBPSelectedDeck.actual D H hh g₁ g₂ E hNative'
      (fun x=>(hRows g₁ g₂ x).1) (fun x=>(hRows g₁ g₂ x).2.1) (fun x=>(hRows g₁ g₂ x).2.2)
      hI hInv
  let u:=oneClock D
  let s:=sampleLength (1/16) g₁ g₂
  let : IsProbabilityMeasure Λ:=(phaseLaw_hasMoment D.frame h ξ hist (step+1)).1
  have ht₀:(1/2:ℝ)∈Icc (0:ℝ) (1/2):=⟨by norm_num,le_rfl⟩
  have gh₀:gaussianInitialScore D (1/2) Λ≤1 :=
    (hOrigin D hA u Λ ζ s (p:=10) ht₀ le_rfl).1
  have gh (p:ℝ) (hp:10≤p) (w:N D.p h) :
      gaussianLocal D u Λ ⟨root D w,branch D H w,false⟩ ζ s p .lag≤1 :=
    (hOrigin D hA u Λ ζ s ht₀ hp).2 (root D w) (branch D H w) false
  have hJet (j:ℕ):∃a≥0,∀z,‖iteratedFDeriv ℝ j f z‖≤a*(1+‖z‖)^((j+1)*j)*f z := by
    obtain ⟨a,ha,h⟩:=hJets j
    exact ⟨a,(by linarith),h⟩
  have hB₀ : (0:ℝ)≤B₀ := Nat.cast_nonneg _
  have hFour' : fourth μ f≤ENNReal.ofReal ((2:ℝ)^(D.L*(B₀:ℝ))) := by
    rw [←Nat.cast_mul,Real.rpow_natCast]
    exact hFour
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  let : IsProbabilityMeasure μ := hμP
  have rates : ∀(i:Fin m)(p:ℝ),10≤p→ V0903SelectedRates.Rates D μ f η i p := by
    intro i p hp
    have hr : 0<r := by dsimp [r]; positivity
    have hr1 : r≤1 := by dsimp only [r];exact Real.sqrt_le_one.mpr (by norm_num)
    have hrc : r^2+(1/2:ℝ)^2=1 := by dsimp [r];rw [Real.sq_sqrt (by norm_num)];ring
    have hη : ∑j,(η j)^2≤1/128 := (VisitTerminalOriginalCompactEta.actual D.p1 g₁ g₂ ζh).1
    let : IsProbabilityMeasure T := (SmoothGibbsCurvature.v13_normalized_posterior_curvature
      D.hk D.pars.1 hr hr1 D.hsc D.hU.differentiable_one D.hlip D.x₀ D.hmode).1
    exact ⟨V0903DiagonalKL.source μ hm f hμ hf hf₀ ht (fun j=>(j+1)*j) hJet
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hFour) η i hη D.hk D.pars.1 D.hsc D.hU D.hlip
        D.x₀ D.hmode hr hr1 hp,
      V0903OldPhysicalKL.source μ hm f hμ (hf.of_le (by simp)) hf₀ ht T η i hη hr (by norm_num) hrc (by linarith)⟩
  subst E
  obtain ⟨pν,cd₀,lip₀,hKL,nK,P,lP,cP,pP,nI⟩:=VisitTerminalRoughCanonicalSource.actual D h hξ hist step
  let : IsProbabilityMeasure ν:=pν
  have hr:0<r:=by dsimp [r];norm_num
  have hr':r≤1:=by dsimp only [r];exact Real.sqrt_le_one.mpr (by norm_num)
  let : IsProbabilityMeasure T:=gibbs_probability (scaled_integrable D.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le D.hk)) D.hsc D.hU.continuous D.x₀ D.hmode))
  obtain ⟨dJ,_,_,_,_,lJ,psd,bH⟩:=VisitTerminalOriginalTargetReference.actual D.hk D.pars.1 D.hsc D.hU D.hlip D.x₀ D.hmode hr hr'
  have nF:fourth μ f≠⊤:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top hFour
  have mass:∑j,(η j)^2≤1/128:=(VisitTerminalOriginalCompactEta.actual D.p1 g₁ g₂ ζh).1
  obtain ⟨hJ,finish⟩:=VisitTerminalOriginalNoisyEndpointStatement.ofPrice D hd μ hm f hμ hf hf₀ ht
    (fun j=>(j+1)*j) hJet hB₀ hFour' η i₀ mass nI nK
  have hEnd:=finish (fun p hp=>VisitTerminalRoughOriginalFixedPrecisionCap.actual D H u h hξ hist step time ν
    P cP.continuous (fun x=>(pP x).le) J₀ cd₀ lip₀ T hr J dJ psd lJ bH g₁ g₂ ζ hp θ₀ th₀ θ th _ hE hI hS hT
    f (hf.of_le (by simp)) hf₀ hμP hm nF hμ lP hKL nK gh₀ (gh p hp.1)
    (VisitStackAuxiliaryBPOriginalHGeom.actual D H u h hξ hist step time g₁ g₂ ζ hp c hc θ₀ θ hc₀ hc₀I
      hcL hcLI th₀ th thone f (hf.of_le (by simp)) hf₀ hCenter hCenterR hC₀ hI₀ hE hI hI₀R hS hT
      hμP hm hμ nF gh₀ (gh p hp.1)))
  have hRoot : η i₀=sampleLength (1/16) g₁ g₂ :=
    (VisitTerminalOriginalCompactEta.actual D.p1 g₁ g₂ ζh).2
  exact ⟨hμP,f,P,hμ,lP,cP,pP,hf,hf₀,rates,hRoot,hJ,hEnd⟩
end
end ColdStartV13.V0903QuantitativeOriginal
#assert_standard_axioms ColdStartV13.V0903QuantitativeOriginal.actual
