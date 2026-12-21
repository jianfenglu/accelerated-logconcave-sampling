import ColdStartV13.VisitTerminalOriginalNativeOldPrice
import ColdStartV13.VisitStackAuxiliaryFullLabels
import ColdStartV13.VisitStackAuxiliaryCompactColumn

namespace ColdStartV13.VisitTerminalOriginalNoisyRealization
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitActualTraceSlots
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryCompactColumn (reduceAt reduceAt_mem)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M paths slot)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitTerminalFullArrayPack (native pack)
open ColdStartV13.VisitTerminalAllVisitChart ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.GainActualForwardClock ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitTerminalUnitTaggedDensity ColdStartV13.VisitTerminalRealizeInput
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitController
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.VisitPostChartFourthTransport (fourth)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ENNReal ContDiff ProbabilityTheory
noncomputable section
set_option maxHeartbeats 850000
local notation "Wn" => VisitStackAuxiliaryFullLabels.size

/-- Original chosen terminal chart, scheduled refreshed source, and
one old positive analytic Haar density. The labels, root clock and
actual post-fit readouts are exactly those borne by the noisy-row
receiver with the same Data frame, not a reselected isomorphism. -/
theorem actual : ∃B:ℕ, ∀{d:ℕ}(D:Data d),
    let h:=D.H-1
    let ξ:=Precision.ξ D.A D.k D.κ
    let n:=physicalCount D.p h+Wn D.p h
    let last:=Fin.last n
    (D.H=h+1) ∧ 0<ξ ∧
    ∃ C : State d (M D.p h)≃State d (M D.p h),
      (∃ E : VisitTerminalAllNodeTape.B D.p h d≃VisitTerminalAllNodeTape.B D.p h d,
        C=native E ∧ LipschitzWith 8 E.symm) ∧
      ContDiff ℝ 3 C ∧ ContDiff ℝ 3 C.symm ∧
      (∀x,‖fderiv ℝ (⇑C.symm) x‖≤1+9*((M D.p h:ℝ)+1)) ∧
      (∀x,peek last (C x)=peek last x) ∧
      (∀x w,C (x+atom last w)=C x+atom last w) ∧
      (∀g₁ g₂ x,let z:=draw g₁ g₂ (pack D.p h d x)
        (C x).1=VisitContinuousReadoutGrowth.rootReadout D.frame g₁ g₂ 1 z ∧ (C x).1=x.1+(1/2:ℝ) • peek (slot none) (C x) ∧
        ∀w:N D.p h,(peek (slot (some (.inl w))) (C x),peek (slot (some (.inr w))) (C x))=
          actualLocalReadout D.frame g₁ g₂ w.val zeroGain z) ∧
      ∀(hist:ℕ→ℝ×ℝ)(step time:ℕ)(g₁ g₂:ℝ)(ζ:Reduction D.p (h+1)),
        let e:=paddedRows_length D.p (h+1) (Wn D.p h) g₁ g₂
        let R:=fun j=>reduceAt ζ (j.cast e)
        let μ:=(reindex (congrArg (·+1) e)
          (inputLaw D.frame h ξ hist step (h+1) (Wn D.p h) time g₁ g₂ (paths D.p h) R)).map C
        IsProbabilityMeasure μ ∧ HasMoment μ ∧
        ∃f,μ=densityLaw (vol d (M D.p h)) f ∧ ContDiff ℝ ω f ∧ (∀z,0<f z) ∧ TameRatio f 1 ∧
          (∀j,∃D₀≥1,∀z,‖iteratedFDeriv ℝ j f z‖≤D₀*(1+‖z‖)^((j+1)*j)*f z) ∧
          fourth μ f≤ENNReal.ofReal ((2:ℝ)^(D.L*B)) := by
  obtain ⟨B,hOld⟩:=VisitTerminalOriginalNativeOldPrice.actual
  refine ⟨B,?_⟩
  intro d D h ξ n last
  have hH:D.H=h+1 := by
    have hK:=D.k16
    dsimp only [h,Data.H]
    omega
  have hξ:0<ξ :=
    (VisitPostChartClockRank.parameters D.hA (zero_le_one.trans D.hk) D.hku).2.1
  obtain ⟨C,F,hF,hNative,hC,hI,hD,hS,hT,hRows,hOld⟩:=
    hOld D.hA D.hk D.hku D.hsc D.hU D.hlip D.x₀ D.hmode
  obtain ⟨hA,hK,hcut,eF⟩:=hF
  have eFrame:F=D.frame := eF
  subst F
  refine ⟨hH,hξ,C,hNative,hC,hI,hD,hS,hT,hRows,?_⟩
  intro hist step time g₁ g₂ ζ e R μ
  have hR₀(j):0≤R j := (reduceAt_mem ζ (j.cast e)).1
  have hR₁(j):R j≤1 := (reduceAt_mem ζ (j.cast e)).2
  exact hOld hist step time g₁ g₂ R hR₀ hR₁
end
end ColdStartV13.VisitTerminalOriginalNoisyRealization
#print axioms ColdStartV13.VisitTerminalOriginalNoisyRealization.actual
