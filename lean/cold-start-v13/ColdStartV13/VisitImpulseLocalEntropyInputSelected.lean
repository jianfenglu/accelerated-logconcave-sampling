import ColdStartV13.VisitImpulseLocalSignedObservables
import ColdStartV13.VisitImpulseLocalEntropyInputTransport
import ColdStartV13.VisitImpulseLocalClockActualSelected

/-! True signed coordinate input in the original entropy payoff, summed over
the native selection and averaged at the actual sampled length.  The raw
conditional tape, earlier centre, finite precision and sign are not changed. -/
namespace ColdStartV13.VisitImpulseLocalEntropyInputSelected
open Set Finset MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitInitialEntropyActualAverage ColdStartV13.VisitInitialLengthAvPrimitive
open ColdStartV13.VisitLengthDensity ColdStartV13.VisitCoefficientOmegaResidual
open ColdStartV13.VisitImpulseLocalClockJointSelection ColdStartV13.VisitImpulseLocalClockSelectedSum
open ColdStartV13.VisitImpulseLocalEntropyInputBridge
open ColdStartV13.VisitImpulseLocalClockActualSelected
open scoped ENNReal
noncomputable section
variable {d:ℕ}
local notation "E" => V (Fin d)

theorem manuscript : ∃Amin:ℕ,∀{d:ℕ} (C:Data d) (_hA:Amin≤C.A)
    (Λ:Measure (V (Fin d)×V (Fin d))) [IsProbabilityMeasure Λ] (ν:Measure (V (Fin d))) [IsProbabilityMeasure ν]
    (_hKL:klDiv Λ (ν.prod (stdGaussian (V (Fin d))))≠⊤) (step:ℕ) (Ipos:ℝ≥0∞)
    {t₀:ℝ} (_ht₀:t₀∈Icc (0:ℝ) (1/2)) (ζ:Reduction C.p C.H),
    actualAvg C step Λ (fun s x p=>ENNReal.ofReal |tested C Λ ζ s x p|)≤
      ENNReal.ofReal (4*C.q⁻¹^4)*onePolynomial C*ENNReal.ofReal C.a*manuscriptT C step Λ ν Ipos :=by
  obtain ⟨Amin,HA⟩:=VisitImpulseLocalClockActualSelected.manuscript
  refine ⟨Amin,?_⟩
  intro d C hA Λ _ ν _ hKL step Ipos t₀ ht₀ ζ
  rw [sampled_eq C Λ ν hKL step ζ]
  exact HA C hA Λ ν hKL step Ipos ht₀ ζ

end
end ColdStartV13.VisitImpulseLocalEntropyInputSelected
#print axioms ColdStartV13.VisitImpulseLocalEntropyInputSelected.manuscript
