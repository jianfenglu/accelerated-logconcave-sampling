import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808DirectLeadingReadFields
import ColdStartV13.V0808DirectLeadingWindow
import ColdStartV13.V0808DirectStarMeas
import ColdStartV13.VisitTerminalBorelJets

/-! Original joint absolute leading curvature payment. The signed conditional
expectation contracts history and the actual array only; its absolute value is
taken before integrating physical precision, and is paid by the written B_*.
This is the leading summand, not the direct remainder or mixed clock row. -/
namespace ColdStartV13.V0808DirectLeadingRawId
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


open ColdStartV13.V0808DirectLeadingReadFields (reads cost cost_meas)

theorem rawId (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    {t r : ℝ} (ht : t∈I) (hr : r∈Icc (0:ℝ) (1/16)) :
    (∫⁻ x,∫⁻ p,let q : Param d := ((r,x),p)
      ∫⁻ y,cost C Λ ζ ((t,q),y) ∂(VisitRetainedArrayBayes.sourceRetainedJoint
        (Λ.condKernel x) (VisitCoefficientSourceBochner.axis (β q) (e C ζ q)) (β q)).fst
        ∂OuterTableColumns.bracketMeasure C.L ∂Λ.fst)=raw C Λ ζ t r := by
  simp only [cost,reads,raw,V0808DirectNativeKernel.x,β,e,s,V0808DirectNativeKernel.p,
    clip_eq ht,clip_eq hr]

theorem actual (C : Data d) (step : ℕ) (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (ζ : Reduction C.p C.H) (M : Measure (Tape C)) (hM : Shared C step Λ ζ M) :
    (∫⁻ a,cost C Λ ζ a ∂M)=written C step u Λ ζ := by
  rw [hM (cost C Λ ζ) (cost_meas C Λ ζ),←(V0808DirectLeadingWindow.actual C step u Λ ν hKL ζ).1]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc : MeasurableSet I)] with t ht
  apply lintegral_congr_ae
  filter_upwards [length_support d step] with r hr
  exact rawId C Λ ζ ht hr

end
end ColdStartV13.V0808DirectLeadingRawId
#assert_standard_axioms ColdStartV13.V0808DirectLeadingRawId.rawId
#print axioms ColdStartV13.V0808DirectLeadingRawId.rawId
#assert_standard_axioms ColdStartV13.V0808DirectLeadingRawId.actual
#print axioms ColdStartV13.V0808DirectLeadingRawId.actual
