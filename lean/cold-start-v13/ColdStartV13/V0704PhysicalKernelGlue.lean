import ColdStartV13.V0704PhysicalFibreLaw
import ColdStartV13.V0704FullLengthFibre
import ColdStartV13.V0704RandomLengthKernel

/-! Assemble the fixed-length and independently length-averaged versions of
the same local bound, without modifying the original driver kernel. -/
namespace ColdStartV13.V0704PhysicalKernelGlue
open MeasureTheory ProbabilityTheory
open VisitArrayConditioning VisitOuterArithmetic VisitController VisitDriverReadout
open VisitDriverTape VisitPhysicalFibreReadout VisitIdealDriverStep
open ComparisonTableTree ComparisonPhysicalDraws ScheduledComparisonLaw
open V0704PhaseArithmetic TVTransfer
noncomputable section
variable {p d : ℕ} {q L : ℝ}
local notation "E" => Space d

theorem actual (F : Frame p q L E) (hp : 1≤p) (n : ℕ) (θ : ℝ)
    {g : Vec d→Vec d} (hg : Measurable g) (j : ℕ) (w : E×E) {c : ℝ}
    (h : ∀ u v : ℝ,
      let s := sampleLength (1/16) u v
      eventTV (blockKernel (fixedRead (p:=p) q L θ n g j w) s)
        (phaseRead w.1 (s/2) θ ((baseLaw p (n+1) d).map
          (fun z=>frozenImpulse F n u v (w,z))))≤c) :
    (∀ s∈Set.Ico (1/32:ℝ) (1/16),
      eventTV (blockKernel (fixedRead (p:=p) q L θ n g j w) s) (fixedStep F n θ s w)≤c) ∧
    eventTV (blockKernel (implementedStep (p:=p) q L θ n g j) w) (idealStep F n θ w)≤c := by
  let A := blockKernel (fixedRead (p:=p) q L θ n g j w)
  let : IsMarkovKernel A := blockKernel_markov (fixedRead_measurable _ _ _ _ hg j w)
  refine ⟨V0704FullLengthFibre.of_seed_fibres F n θ w A h,?_⟩
  have hAvg := V0704RandomLengthKernel.compare F n θ w A h
  simpa only [A,actual_length_fibre_law hp q L θ n hg j w] using hAvg

end
end ColdStartV13.V0704PhysicalKernelGlue
#print axioms ColdStartV13.V0704PhysicalKernelGlue.actual
