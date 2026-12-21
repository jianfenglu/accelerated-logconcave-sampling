import ColdStartV13.StandardAxiomAudit
import ColdStartV13.KineticSourceClockSelector
import ColdStartV13.KineticSourceClockFamilyRead

/-! Stage-consistent transport plans and measurable current for the
actual physical history. -/
namespace ColdStartV13.KineticSourceClockFamily
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.PhysicalLengthReplay
open ColdStartV13.RandomLengthDisintegration ColdStartV13.KineticSourceClockSelector
open ColdStartV13.KineticSourcePhaseClock ColdStartV13.KineticVariancePlan
open ColdStartV13.TransportFromLSI ColdStartV13.HeatTail ColdStartV13.KineticVarianceCurrent
open ColdStartV13.KineticReferencePair ColdStartV13.KineticJointCurrent
open scoped ProbabilityTheory MeasureTheory ENNReal
noncomputable section

variable {p d : ℕ} {q L : ℝ}

theorem exists_source_clock_family (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (ρ : Measure (Space d)) [IsProbabilityMeasure ρ] (hρ : MemLp id 2 ρ)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ClockFamily d, (∀ j, IsMarkovKernel (C j)) ∧
      ∀ (j : ℕ) (h : ℕ→ℝ×ℝ) (v : ℝ), 0 ≤ v →
        (selectedStagePlan F n ξ C j h v).snd = heatLaw ρ v ∧
        planCost (selectedStagePlan F n ξ C j h v) ≤
          primalHalfW2Sq (phaseClockMeasure F n ξ j h v) (heatLaw ρ v)+ENNReal.ofReal η := by
  classical
  have H (j : ℕ) := exists_source_clock_selector F n ξ j ρ hρ hη
  choose J C hJ hC h using H
  refine ⟨C,hC,fun j k v hv => ?_⟩
  obtain ⟨_,hs,hplan,hcost⟩ := h j k v hv
  have hplan' : selectedStagePlan F n ξ C j k v = J j (pastLengths j k,v) := by
    exact hplan
  rw [hplan']
  exact ⟨hs,hcost⟩


end
end ColdStartV13.KineticSourceClockFamily

#print axioms ColdStartV13.KineticSourceClockFamily.exists_source_clock_family

#assert_standard_axioms ColdStartV13.KineticSourceClockFamily.exists_source_clock_family
