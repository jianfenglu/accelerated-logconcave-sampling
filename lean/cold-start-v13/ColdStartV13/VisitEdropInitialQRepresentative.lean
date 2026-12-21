import ColdStartV13.VisitEdropInitialCompactSigned
import ColdStartV13.VisitEdropInitialActualGeometry
import ColdStartV13.VisitEdropInitialLengthTransport

namespace ColdStartV13.VisitEdropInitialPaidSignedQ
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitOuterArithmetic
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitInitialEntropyInitialSignedAverage
open ColdStartV13.VisitEdropInitialCompactSigned
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "Ω" => Realization d

def sample (C : Data d) (step : ℕ) (v : Ω×ℝ) : ℝ×ℝ :=
  (sampleLength (1/16) (readScalar v.1 step 0) (readScalar v.1 step 1),clip C v.2)

theorem sample_measurable (C : Data d) (step : ℕ) : Measurable (sample C step) := by
  have hw : Measurable (fun v : Ω×ℝ=>clip C v.2) := by
    unfold clip
    fun_prop
  have hs : Measurable (fun v : Ω×ℝ=>VisitLengthDensity.sample step v.1) :=
    (VisitLengthDensity.sample_measurable (d:=d) step).comp measurable_fst
  exact hs.prodMk hw

def Q (C : Data d) (depth : ℕ) (ξ : ℝ) (history : ℕ→ℝ×ℝ)
    (jstep step : ℕ) (v : Ω×ℝ) : ℝ :=
  let Λ := phaseLaw C.frame depth ξ history (jstep+1)
  letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ history (jstep+1)).1
  value (h:=h) C.frame Λ (sample C step v)

theorem measurable_Q (C : Data d) (depth : ℕ) (ξ : ℝ) (history : ℕ→ℝ×ℝ)
    (jstep step : ℕ) : Measurable (Q (h:=h) C depth ξ history jstep step) := by
  let Λ := phaseLaw C.frame depth ξ history (jstep+1)
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ history (jstep+1)).1
  obtain ⟨hF,hK⟩ := VisitEdropInitialActualGeometry.actual C
  exact (value_measurable (h:=h) C.frame Λ hF hK).comp (sample_measurable C step)

end
end ColdStartV13.VisitEdropInitialPaidSignedQ
#print axioms ColdStartV13.VisitEdropInitialPaidSignedQ.sample_measurable
#print axioms ColdStartV13.VisitEdropInitialPaidSignedQ.measurable_Q
