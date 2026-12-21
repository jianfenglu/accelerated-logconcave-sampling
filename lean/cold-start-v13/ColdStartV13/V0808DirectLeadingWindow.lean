import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808DirectLeadingPoint
import ColdStartV13.V0808GainTableRowFinite
import ColdStartV13.VisitInitialLengthAvPrimitive
import ColdStartV13.VisitTerminalCharts

/-! The leading time score has exactly the sampled length coefficient from
the written initial table, not just an upper bound by the full table bank.
Finite old KL already implies that the entire half-clock integral is finite. -/
namespace ColdStartV13.V0808DirectLeadingWindow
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

export V0808DirectLeadingPoint (raw cut written point)

theorem actual (C : Data d) (step : ℕ) (u : C.ClockChoice) (Λ : Measure (X×X))
    [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (ζ : Reduction C.p C.H) :
    (∫⁻ t in I,∫⁻ r,raw C Λ ζ t r ∂law d step)=written C step u Λ ζ ∧
      written C step u Λ ζ≠⊤ := by
  let D := ENNReal.ofReal (5*C.a*VisitCoefficientPrecisionCeiling.cap C)*Data.excess Λ ν
  have hD : D≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  constructor
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc : MeasurableSet I)] with t ht
    apply lintegral_congr_ae
    filter_upwards [length_support d step] with r hr
    have hct : cut t=⟨t,ht⟩ := Subtype.ext (clip_eq ht)
    change raw C Λ ζ t r=ENNReal.ofReal r*C.Z (cut t).property u Λ ζ none r
    rw [hct]
    exact V0808DirectLeadingPoint.point C ht hr u Λ ζ
  · have hTime : (∫⁻ _t in I,D)≠⊤ := by
      rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero]
      exact ENNReal.mul_ne_top hD ENNReal.ofReal_ne_top
    refine ne_top_of_le_ne_top hTime (lintegral_mono (fun t=>?_))
    change (∫⁻ r,ENNReal.ofReal r*C.Z (cut t).property u Λ ζ none r ∂law d step)≤D
    calc
      _ ≤ ∫⁻ _r,D ∂law d step := by
        apply lintegral_mono_ae
        filter_upwards [length_support d step] with r hr
        have hr' : r≤1/16 := hr.2
        have hc : ENNReal.ofReal r≤1 := ENNReal.ofReal_le_one.mpr (by linarith)
        have hZ := V0808GainTableRowFinite.row C (cut t).property u Λ ν hKL ζ none r
        exact (mul_le_mul' hc hZ).trans_eq (one_mul _)
      _ = D := by simp

end
end ColdStartV13.V0808DirectLeadingWindow

#assert_standard_axioms ColdStartV13.V0808DirectLeadingWindow.actual
#print axioms ColdStartV13.V0808DirectLeadingWindow.actual
