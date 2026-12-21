import ColdStartV13.VisitImpulseNativeExactClockTerms
import ColdStartV13.VisitImpulseNativeRootOuterEndpoint
import ColdStartV13.VisitImpulseNativeLocalOuterEndpoint
import ColdStartV13.VisitImpulseNativeProjectionAv

namespace ColdStartV13.VisitImpulseNativeEntropySampledActual
open ColdStartV13.VisitTerminalAllNodeTape
open MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitLengthDensity
open ColdStartV13.VisitImpulseNativeEntropyClockTerms ColdStartV13.VisitImpulseNativeExactClockTerms
open ColdStartV13.VisitImpulseNativeRootAvLog ColdStartV13.OuterTableColumns
open ColdStartV13.FisherHeatPointwise ColdStartV13.HeatTail ColdStartV13.ExponentialSquareMoment
open scoped ENNReal BigOperators ProbabilityTheory
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

/-- The actual sampled impulse entropy bound in §6.5. Both the output
KL and every signed log are evaluated on the literal original input,
physical Φ⁰/root shear and the same original length bank. -/
theorem actual (C : Data d) (hH : h+1=C.H) (hd : h≤C.k) (ξ : ℝ) (history : ℕ→ℝ×ℝ)
    (jstep time step : ℕ) :
    let Λ := phaseLaw C.frame h ξ history (jstep+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (jstep+1)).1
    let ν := ref C
    let old := klDiv Λ ((heatLaw ν 1).prod (stdGaussian X))
    old≠⊤ →
    let π := bracketMeasure (C.L:ℝ)
    let ζ : Reduction C.p C.H := fun _=>⟨1,by norm_num⟩
    let E := fun o : Realization d=>
      let s := sample step o
      klDiv (impulseLaw C h ξ history jstep time (readScalar o step 0) (readScalar o step 1))
        ((heatLaw ν (1-((1/2:ℝ)*s)^2)).prod (stdGaussian X))
    let W := fun v : Realization d×ℝ=>
      VisitImpulseNativeRootOuterEndpoint.endpoint (h:=h) C ξ history jstep time step v+
        ∑ u : N C.p h,VisitImpulseNativeLocalOuterEndpoint.endpoint C Λ step (root C u) (addr C hH u) ζ v
    (∫⁻ o,E o ∂baseMeasure d)≠⊤ ∧
      (∫⁻ o,E o ∂baseMeasure d).toReal-old.toReal≤
        ∫ o,∫ p,W (o,p) ∂π ∂baseMeasure d := by
  intro Λ ν old hKL π ζ E W
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (jstep+1)).1
  let : IsProbabilityMeasure π := VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  have hΛ : HasMoment Λ := (phaseLaw_hasMoment C.frame h ξ history (jstep+1)).2
  have hR := VisitImpulseNativeRootOuterEndpoint.actual C hH ξ history jstep time step
  have hLocal (u : N C.p h) := VisitImpulseNativeLocalOuterEndpoint.actual C Λ hΛ step
    (root C u) (addr C hH u) ζ
  have hW : Integrable W ((baseMeasure d).prod π) :=
    hR.add (integrable_finsetSum _ (fun u _=>hLocal u))
  apply VisitImpulseNativeProjectionAv.actual (baseMeasure d) π old.toReal E W hW
  apply ae_of_all
  intro v
  exact VisitImpulseNativeExactClockTerms.actual C hH hd ξ history jstep time
    (readScalar v.1 step 0) (readScalar v.1 step 1) (max 10 v.2) (le_max_left _ _) hKL

end
end ColdStartV13.VisitImpulseNativeEntropySampledActual
#print axioms ColdStartV13.VisitImpulseNativeEntropySampledActual.actual
