import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainAvTail
import ColdStartV13.VisitTerminalAllMarkOmega
import ColdStartV13.VisitTerminalNativeTail

/-! Shared monotone transport of the exact original nonnegative
profile, extracted from V0808GainStarAv.av_of_bounds. -/
namespace ColdStartV13.V0808GainAvOfBounds
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitTerminalAllMarkOmega (budget)
open ColdStartV13.VisitTerminalNativeTail (Kex)
open ColdStartV13.VisitLengthEnds (cutoffConstant)
open ColdStartV13.VisitLengthDensity (law hi)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure)
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- Lower Lebesgue integration permits using the exact payoff as
written, without hypothesizing a new joint choice of densities.
Each measurable minorant inherits the *same* two price bounds. -/
theorem actual (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) (Ipos P : ℝ≥0∞) (F : ℝ→ℝ≥0∞)
    (hΩ : (∫⁻s,F s ∂survivalMeasure d step)≤P*ENNReal.ofReal C.a*budget C step Λ ν Ipos)
    (hTail : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) hi),
      F s≤ENNReal.ofReal (C.q⁻¹^660)*(1+Kex Λ ν)) :
    (∫⁻s,F s ∂law d step)≤
      (ENNReal.ofReal (cutoffConstant C.L)*P+V0808GainTailNumerics.coeff C)*
        ENNReal.ofReal C.a*budget C step Λ ν Ipos := by
  rw [←iSup_lintegral_measurable_le_eq_lintegral F]
  refine iSup_le fun f=>iSup_le fun hf=>iSup_le fun hle=>?_
  exact V0808GainAvTail.actual C step Λ ν Ipos P (ENNReal.ofReal C.a) le_rfl f hf
    ((lintegral_mono hle).trans hΩ) (hTail.mono (fun s hs=>(hle s).trans hs))

#assert_standard_axioms ColdStartV13.V0808GainAvOfBounds.actual
end
end ColdStartV13.V0808GainAvOfBounds
