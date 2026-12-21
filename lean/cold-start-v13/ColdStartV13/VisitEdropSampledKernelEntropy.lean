import ColdStartV13.VisitEdropNativePreNoiseLaw
import ColdStartV13.VisitImpulseNativeEntropySampledActual
import ColdStartV13.VisitLengthDensity

namespace ColdStartV13.VisitEdropSampledKernelEntropy
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitGaussianSupply
open ColdStartV13.OuterTableColumns ColdStartV13.VisitOuterArithmetic
open ColdStartV13.HeatTail ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitImpulseNativeCompactDefectRead
open ColdStartV13.VisitImpulseNativeStaticPhaseLog
open ColdStartV13.VisitImpulseNativeRootAvLog ColdStartV13.VisitImpulseNativeEntropyClockTerms
open ColdStartV13.VisitLengthDensity ColdStartV13.ComparisonEndpointKernels
open ColdStartV13.RandomLengthDisintegration
open scoped BigOperators ENNReal
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

/-- Genuine scheduled pre-noise KL receives the exact same finite
signed static endpoint bound under the original fresh length law.
The ENNReal inequality is in the correct direction even before invoking
the separately established joint Borel entropy kernel. -/
theorem actual (C : Data d) (hH : h+1=C.H) (hh : h≤C.k) (ξ : ℝ)
    (history : ℕ→ℝ×ℝ) (jstep time step : ℕ) :
    let Λ := phaseLaw C.frame h ξ history (jstep+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (jstep+1)).1
    let ν := ref C
    let old := klDiv Λ ((heatLaw ν 1).prod (stdGaussian X))
    old≠⊤ →
    let ζ : Reduction C.p C.H := fun _=>⟨1,by norm_num⟩
    let A := fun s : ℝ=>klDiv
      (preNoiseKernel C.frame h ξ (jstep+1) (pastLengths (jstep+1) history,s))
      ((heatLaw ν (1-((1/2:ℝ)*s)^2)).prod (stdGaussian X))
    let W := fun v : Realization d×ℝ=>
      VisitImpulseNativeRootOuterEndpoint.endpoint (h:=h) C ξ history jstep time step v+
        ∑ u : N C.p h,VisitImpulseNativeLocalOuterEndpoint.endpoint C Λ step (root C u) (addr C hH u) ζ v
    (∫⁻ s,A s ∂VisitLengthDensity.law d step)≠⊤ ∧
      (∫⁻ s,A s ∂VisitLengthDensity.law d step).toReal-old.toReal≤
        ∫ o,∫ u,W (o,u) ∂bracketMeasure (C.L:ℝ) ∂baseMeasure d := by
  intro Λ ν old hOld ζ A W
  let E := fun o : Realization d=>klDiv
    (VisitImpulseNativeExactClockTerms.impulseLaw C h ξ history jstep time
      (readScalar o step 0) (readScalar o step 1))
    ((heatLaw ν (1-((1/2:ℝ)*sample step o)^2)).prod (stdGaussian X))
  obtain ⟨hFin,hBound⟩ := VisitImpulseNativeEntropySampledActual.actual C hH hh ξ history jstep time step hOld
  change (∫⁻ o,E o ∂baseMeasure d)≠⊤ at hFin
  change (∫⁻ o,E o ∂baseMeasure d).toReal-old.toReal≤
    ∫ o,∫ u,W (o,u) ∂bracketMeasure (C.L:ℝ) ∂baseMeasure d at hBound
  have hLaw (o : Realization d) :
      VisitImpulseNativeExactClockTerms.impulseLaw C h ξ history jstep time
        (readScalar o step 0) (readScalar o step 1) =
      preNoiseKernel C.frame h ξ (jstep+1) (pastLengths (jstep+1) history,sample step o) :=
    VisitEdropNativePreNoiseLaw.actual C hh ξ history jstep time (readScalar o step 0) (readScalar o step 1)
  have hE (o : Realization d) : A (sample step o)=E o :=
    congrArg (fun σ=>klDiv σ
      ((heatLaw ν (1-((1/2:ℝ)*sample step o)^2)).prod (stdGaussian X))) (hLaw o).symm
  have hDom : (∫⁻ s,A s ∂VisitLengthDensity.law d step)≤∫⁻ o,E o ∂baseMeasure d := by
    change (∫⁻ s,A s ∂(baseMeasure d).map (sample step)) ≤ _
    exact (lintegral_map_le A (sample_measurable step).aemeasurable).trans
      (le_of_eq (lintegral_congr_ae (ae_of_all _ hE)))
  exact ⟨ne_top_of_le_ne_top hFin hDom,
    (sub_le_sub_right (ENNReal.toReal_mono hFin hDom) _).trans hBound⟩

end
end ColdStartV13.VisitEdropSampledKernelEntropy
#print axioms ColdStartV13.VisitEdropSampledKernelEntropy.actual
