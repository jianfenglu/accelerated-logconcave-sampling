import ColdStartV13.VisitTerminalOriginalNoisyRealization
import ColdStartV13.VisitTerminalOriginalNoisyRowOnDeck
import ColdStartV13.VisitStackAuxiliaryBPSelectedDeck
import ColdStartV13.VisitTerminalRoughOriginalOrigins

namespace ColdStartV13.VisitTerminalOriginalNoisyRowSelected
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

/-- Original §6.4 one-noisy-momentum-row endpoint, on the selected
moderate v13 schedule with its actual whole-tree zero-gain fitted
deck, original refreshed phase, original p/h sequence and original
terminal reference. The selection threshold is absolute. The only
inputs are the original schedule data, draw and history. -/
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
        ∃(f:State d (m+1)→ℝ)(P:Joint X→ℝ),
          μ=densityLaw (vol d (m+1)) f ∧ Λ.map (WithLp.toLp 2)=densityLaw volume P ∧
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
  refine ⟨H,E,?_,hRows,?_⟩
  · obtain ⟨E',eE,_⟩:=hNative
    exact ⟨E',eE⟩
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
  subst E
  obtain ⟨P,lP,hJ,hEnd⟩ := VisitTerminalOriginalNoisyRowOnDeck.actual D hd H u h hξ hist step time
    g₁ g₂ ζ c hc θ₀ th₀ θ hc₀ hc₀I hcL hcLI th thone
    f hf hf₀ ht (fun j=>(j+1)*j) hJet hB₀
    hCenter hCenterR hC₀ hI₀ hE hI hI₀R hS hT hμP hm hμ hFour' gh₀ gh
  have hRoot : η i₀=sampleLength (1/16) g₁ g₂ :=
    (VisitTerminalOriginalCompactEta.actual D.p1 g₁ g₂ ζh).2
  exact ⟨f,P,hμ,lP,hRoot,hJ,hEnd⟩
end
end ColdStartV13.VisitTerminalOriginalNoisyRowSelected
#print axioms ColdStartV13.VisitTerminalOriginalNoisyRowSelected.actual
