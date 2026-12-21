import ColdStartV13.V0808OriginalGainTimeBudget
import ColdStartV13.V0808TimeOriginalPrefix
import ColdStartV13.V0808OldMomentumIdentity
import ColdStartV13.V0106SuccessorPair

/-! The literal zero clock mean is the canonical incoming pairing on
the same positive history. This is an equality of signed means, not a
replacement by a Fisher or absolute score bound. -/
namespace ColdStartV13.V0808OriginalGainTimeAnchor
open Set MeasureTheory ProbabilityTheory InnerProductSpace WithLp
open scoped ProbabilityTheory RealInnerProductSpace
open ClockScheduledHstarPrice (Data)
open VisitArrayConditioning (Space)
open VisitJointPhaseWhite (Joint)
open VisitSparePhysical (precisionGain)
open VisitObservedPhaseWhite (momentumObservedLaw)
open V0106PrefixReceiver (Hist n theta p V)
open V0808MixedT4WeightedQ (canonical)
open V0808OldPositionFisher (prior potential)
open V0808ZeroClockPosition (compact)
open V0808ZeroClockProduct (oldProduct momentum)
open V0808OldBracketL1 (mean likelihood)
open V0808TimeOriginalPrefix (C₀)
open V0808SharpPositionDensity (position)
open VisitRawFullDensity (fixed_ambient_density)
open VisitEdropInitialConditionalMarks (sourceZ)
open SourceScheduledFisher (scheduledPreNoise)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment length length_pos)
open RandomLengthDisintegration (pastLengths)
open OuterTableColumns (bracketMeasure)
open VisitPrecisionAverage (endPoint)
open FisherHeatPointwise (logDensity_contDiff)
open HeatTail (heatLaw)
noncomputable section

set_option maxHeartbeats 950000 in
theorem actual {d : ℕ} (C : Data d) (hist : Hist) (step time : ℕ) :
    C₀ (canonical C (n C) hist step time 0 0) = p C (step+1) (pastLengths (step+1) hist) := by
  let Λ := phaseLaw C.frame (n C) (theta C) hist (step+1)
  let Q := scheduledPreNoise C.frame (n C) (theta C) hist step
  let b := length (hist step).1 (hist step).2
  let J := potential C
  let k := likelihood C (n C) (theta C) hist step
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
  let : IsProbabilityMeasure (prior C) := (V0808OldPositionFisher.reference C).1
  let : IsProbabilityMeasure (heatLaw (prior C) 1) := HeatEndpoint.isProbabilityMeasure_heatLaw _ _
  have hJ : ContDiff ℝ 1 J := (logDensity_contDiff (prior C) (by norm_num : (0:ℝ)<1) 1).neg
  have hLip := (V0808OldPositionFisher.reference C).2
  have hL : (1:ℝ)≤C.L := by exact_mod_cast C.pars.2.2
  have hξ : 0<theta C := (V0808DirectFourthWidth.actual_inputs C).2.1
  have hFin := V0808GainOldEntropy.actual C.frame (n C) hξ hist step (prior C)
  have hPair := V0106SuccessorPair.successor C.frame (n C) (theta C) C.L hL hist step
    hJ hLip (heatLaw (prior C) 1) hFin
  change p C (step+1) (pastLengths (step+1) hist) = _ at hPair
  change (∫ r,mean C (n C) (theta C) hist step r ∂bracketMeasure C.L) = _
  refine Eq.trans ?_ hPair.symm
  have hSupp : ∀ᵐ r ∂bracketMeasure C.L, r∈Ioc (10:ℝ) (endPoint C.L) := by
    unfold bracketMeasure
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  apply integral_congr_ae
  filter_upwards [hSupp] with r hr
  have hr₀ : 0<r := (by norm_num : (0:ℝ)<10).trans_le hr.1.le
  obtain ⟨hk,hkP,hLaw⟩ :=
    (V0808CanonicalOldLikelihood.actual C.frame (n C) hξ hist step).2 r hr.1.le
  let σ := momentumObservedLaw Λ (precisionGain r) (√(1-(precisionGain r)^2))
  let : IsProbabilityMeasure Q := inferInstance
  have hDensity := V0808OldPositionFisher.compact_law (k r) hk hkP σ hLaw
  obtain ⟨_,hCompact,hCompactPos⟩ := fixed_ambient_density
    (fun y : Space d × Space d=>k r (WithLp.toLp 2 y))
    (hk.comp (WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) (Space d)).symm.contDiff)
    (fun y=>hkP _)
  have hX : position (compact (k r)) J =ᵐ[σ]
      V0808RetainedFisherRealization.mark Q b (theta C) r J :=
    V0808SharpPositionDensity.identifies Q (length_pos _ _) (theta C) hr₀ J (compact (k r))
      (hCompact.differentiable (by norm_num)) hCompactPos hDensity
  have hZ : (fun y=>momentum (k r) (precisionGain r) y)=ᵐ[σ] sourceZ Λ r :=
    V0808OldMomentumIdentity.actual Λ hr.1.le (k r) hk hkP hLaw
  change (∫y,oldProduct (prior C) (k r) (precisionGain r) y ∂σ)=
      ∫y,⟪V0808RetainedFisherRealization.mark Q b (theta C) r J y,sourceZ Λ r y⟫ ∂σ
  apply integral_congr_ae
  filter_upwards [hX,hZ] with z hz hw
  exact congrArg₂ (inner ℝ) hz hw

end
end ColdStartV13.V0808OriginalGainTimeAnchor
#assert_standard_axioms ColdStartV13.V0808OriginalGainTimeAnchor.actual
