import ColdStartV13.VisitImpulseLocalSignedObservables
import ColdStartV13.VisitImpulseLocalEntropyInputFubini
import ColdStartV13.VisitImpulseLocalObservedContribution
import ColdStartV13.VisitInitialEntropyActualAverage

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
open scoped ENNReal
noncomputable section
variable {d:ℕ}
local notation "E" => V (Fin d)

theorem pointwise (C:Data d) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ]
    (ζ:Reduction C.p C.H) {s p:ℝ} {x:E}
    (hs:s∈Icc (0:ℝ) (1/16)) (hp:10≤p)
    (hx:klDiv (Λ.condKernel x) (stdGaussian E)≠⊤):
    tested C Λ ζ s x p=selectedSigned C Λ ζ s x p:=by
  unfold tested selectedSigned
  apply Finset.sum_congr rfl
  intro j _
  exact VisitImpulseLocalEntropyInputFubini.actual C Λ x hx j.1 j.2 ζ hs hp

theorem sampled_eq (C:Data d) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ]
    (ν:Measure E) [IsProbabilityMeasure ν] (hKL:klDiv Λ (ν.prod (stdGaussian E))≠⊤)
    (step:ℕ) (ζ:Reduction C.p C.H):
    actualAvg C step Λ (fun s x p=>ENNReal.ofReal |tested C Λ ζ s x p|)=
      actualAvg C step Λ (fun s x p=>ENNReal.ofReal |selectedSigned C Λ ζ s x p|):=by
  unfold actualAvg
  apply lintegral_congr_ae
  filter_upwards [length_support d step] with s hs
  apply lintegral_congr_ae
  filter_upwards [fibre_finite Λ ν hKL] with x hx
  apply lintegral_congr
  intro p
  have hs':s∈Icc (0:ℝ) (1/16):=hs
  rw [pointwise C Λ ζ hs' (le_max_left (10:ℝ) p) hx]

end
end ColdStartV13.VisitImpulseLocalEntropyInputSelected
#print axioms ColdStartV13.VisitImpulseLocalEntropyInputSelected.pointwise
#print axioms ColdStartV13.VisitImpulseLocalEntropyInputSelected.sampled_eq
