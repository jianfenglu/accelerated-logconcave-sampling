import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808DirectLeadingRawId
import ColdStartV13.V0808DirectPositiveRealMass
import ColdStartV13.V0808DirectLeadingWindow
import ColdStartV13.V0808DirectStarMeas
import ColdStartV13.VisitTerminalBorelJets

/-! Original joint absolute leading curvature payment. The signed conditional
expectation contracts history and the actual array only; its absolute value is
taken before integrating physical precision, and is paid by the written B_*.
This is the leading summand, not the direct remainder or mixed clock row. -/
namespace ColdStartV13.V0808DirectLeadingSignedL1
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitCoefficientReadJets (normalizedRead z)
open ColdStartV13.VisitTerminalBorelSource (read_joint)
open ColdStartV13.VisitTerminalBorelJets (z_joint)
open ColdStartV13.VisitTerminalCharts (clip clip_eq)
open ColdStartV13.V0808InitialHEBRootStarTable (star)
open ColdStartV13.V0808DirectLeadingWindow (written raw)
open ColdStartV13.V0808DirectNativeWindow (Tape Shared)
open ColdStartV13.V0808DirectNativeKernel (Param β e s x)
open ColdStartV13.V0808DirectNativeProject (native window)
open ColdStartV13.VisitLengthDensity (law)
open ColdStartV13.VisitInitialLengthAvPrimitive (length_support)
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Q" => X×(X×X)
local notation "I" => Icc (0:ℝ) (1/2)


export V0808DirectLeadingReadFields (cost reads reads_meas)

theorem actual (C : Data d) (step : ℕ) (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (ζ : Reduction C.p C.H) :
    let L := fun a : Tape C=>(cost C Λ ζ a).toReal
    let B := written C step u Λ ζ
    B≠⊤ ∧ Integrable (native C Λ ζ L) (window C step) ∧
      (∫ w,|native C Λ ζ L w| ∂window C step)≤B.toReal := by
  intro L B
  obtain ⟨M,hM⟩ := V0808DirectNativeWindow.shared C step Λ ζ
  have hFin := (V0808DirectLeadingWindow.actual C step u Λ ν hKL ζ).2
  have hPaid := V0808DirectLeadingRawId.actual C step u Λ ν hKL ζ M hM
  have hm := V0808DirectLeadingReadFields.cost_meas C Λ ζ
  obtain ⟨hI,hEq⟩ := V0808DirectPositiveRealMass.actual M (cost C Λ ζ) hm
    (V0808DirectLeadingReadFields.cost_finite C Λ ζ) hPaid hFin
  obtain ⟨_,hn,hprice⟩ := V0808DirectNativeProject.actual C step Λ ζ M hM L
    (ENNReal.measurable_toReal.comp hm) hI
  exact ⟨hFin,hn,hprice.trans_eq hEq⟩

end
end ColdStartV13.V0808DirectLeadingSignedL1
#assert_standard_axioms ColdStartV13.V0808DirectLeadingSignedL1.actual
#print axioms ColdStartV13.V0808DirectLeadingSignedL1.actual
