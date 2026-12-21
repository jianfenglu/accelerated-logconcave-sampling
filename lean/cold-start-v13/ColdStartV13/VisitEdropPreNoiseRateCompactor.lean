import ColdStartV13.VisitEdropStaticRateCore
import ColdStartV13.VisitEdropPreNoiseAverage

/-! The exact native predecessor of manuscript (agg). Reuse the
already verified same-address static/Fubini equality rather than
replaying any geometric or sampled transport proof. -/
namespace ColdStartV13.VisitEdropPreNoiseRateCompactor
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitImpulseNativeRootAvLog
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.HeatTail
open ColdStartV13.OuterTableColumns ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitEdropStaticRateCompactor
open scoped ENNReal
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

theorem actual (C : Data d) (hH : h+1=C.H) (hh : h≤C.k) (ξ : ℝ)
    (history : ℕ→ℝ×ℝ) (jstep time step : ℕ) :
    let Λ := phaseLaw C.frame h ξ history (jstep+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (jstep+1)).1
    let old := klDiv Λ ((heatLaw (ref C) 1).prod (stdGaussian X))
    old≠⊤ →
    let A := VisitEdropPreNoiseAverage.entropy C h ξ history jstep
    (∀ᵐ s ∂VisitLengthDensity.law d step,A s<⊤) ∧
      Integrable (fun s=>(A s).toReal) (VisitLengthDensity.law d step) ∧
      (∫ s,(A s).toReal ∂VisitLengthDensity.law d step)-old.toReal≤
        (∫ o,∫ w,VisitEdropRootClockClip.clipped (h:=h) C ξ history jstep time step (o,w)
          ∂bracketMeasure (C.L:ℝ) ∂baseMeasure d)+localTotal C step Λ := by
  intro Λ old hOld A
  obtain ⟨hFin,hAi,hBound⟩ := VisitEdropPreNoiseAverage.actual C hH hh ξ history jstep time step hOld
  exact ⟨hFin,hAi,hBound.trans_eq (ColdStartV13.VisitEdropStaticRateCompactor.compact C hH ξ history jstep time step)⟩

end
end ColdStartV13.VisitEdropPreNoiseRateCompactor
#print axioms ColdStartV13.VisitEdropPreNoiseRateCompactor.actual
