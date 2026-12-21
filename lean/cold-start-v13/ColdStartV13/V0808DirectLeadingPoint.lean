import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialHEBRootStarTable
import ColdStartV13.VisitInitialLengthAvPrimitive
import ColdStartV13.VisitTerminalCharts

/-! The leading time score has exactly the sampled length coefficient from
the written initial table, not just an upper bound by the full table bank.
Finite old KL already implies that the entire half-clock integral is finite. -/
namespace ColdStartV13.V0808DirectLeadingPoint
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.VisitCoefficientPhysicalPath (full retained)
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.VisitCoefficientReadJets (z normalizedRead)
open ColdStartV13.VisitRetainedArrayBayes (sourceRetainedJoint)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitLengthDensity (law)
open ColdStartV13.VisitInitialLengthAvPrimitive (length_support)
open ColdStartV13.VisitTerminalCharts (clip clip_eq clip_mem)
open ColdStartV13.V0808InitialHEBRootStarTable (star)
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "I" => Icc (0:ℝ) (1/2)

def raw (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (t r : ℝ) : ℝ≥0∞ :=
  ∫⁻ x,∫⁻ p,let β := gain (max 10 p)
    let e := full β (retained C.p C.H ζ r)
    ∫⁻ y,ENNReal.ofReal r *
      star C t (x,(readBlock 0 y,z (Λ.condKernel x) β (normalizedRead β e y)))
      ∂(sourceRetainedJoint (Λ.condKernel x) (axis β e) β).fst
    ∂bracketMeasure C.L ∂Λ.fst

def cut (t : ℝ) : I := ⟨clip (1/2) t,clip_mem (by norm_num) t⟩

def written (C : Data d) (step : ℕ) (u : C.ClockChoice) (Λ : Measure (X×X))
    [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) : ℝ≥0∞ :=
  ∫⁻ t in I,∫⁻ r,ENNReal.ofReal r*C.Z (cut t).property u Λ ζ none r ∂law d step

theorem point (C : Data d) {t r : ℝ} (ht : t∈I)
    (hr : r∈Icc (0:ℝ) (1/16)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) :
    raw C Λ ζ t r=ENNReal.ofReal r*C.Z ht u Λ ζ none r := by
  unfold raw
  rw [←V0808InitialHEBRootStarTable.actual C ht u Λ ζ hr]
  rw [←lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top : ENNReal.ofReal r≠⊤)]
  apply lintegral_congr
  intro x
  rw [←lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top : ENNReal.ofReal r≠⊤)]
  apply lintegral_congr
  intro p
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end
end ColdStartV13.V0808DirectLeadingPoint

#assert_standard_axioms ColdStartV13.V0808DirectLeadingPoint.point
#print axioms ColdStartV13.V0808DirectLeadingPoint.point
