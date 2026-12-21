import ColdStartV13.VisitImpulseLocalClockLengthSlice
import ColdStartV13.VisitImpulseLocalPositivePrefixCap

/-! The literal positive momentum-clock prefix at one fixed physical
length, through a separately named observed source. -/
namespace ColdStartV13.VisitImpulseLocalClockShapedPrefix
open Set Finset MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.Quadrature ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitTerminalCharts ColdStartV13.OuterTableColumns
open ColdStartV13.VisitImpulseLocalClockLengthSlice ColdStartV13.VisitImpulseLocalClockPrefixAverage
open ColdStartV13.VisitImpulseLocalClockFixedLengthCap
open scoped ENNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "A"=>E×ℝ

def shaped (C:Data d) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ]
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) (s:ℝ) (h:A):ℝ≥0∞ :=
  ∑j:Clock C.p,ENNReal.ofReal (clenshawCurtis (gridN C.p) j)*
    ENNReal.ofReal |∫t in Ioc (0:ℝ) (node ((2^C.p)^2) j),observe C Λ i a ζ s h t|

theorem same_prefix (C:Data d) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ]
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) {s:ℝ} (hs:s∈Icc (0:ℝ) (1/16)) (h:A):
    shaped C Λ i a ζ s h=prefixCost C Λ i a ζ s h.1 (max 10 h.2):=by
  simp only [shaped,prefixCost,observe,clip_eq hs]

theorem shaped_bound (C:Data d) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ]
    (ν:Measure E) [IsProbabilityMeasure ν] (hKL:klDiv Λ (ν.prod (stdGaussian E))≠⊤)
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) {s:ℝ} (hs:s∈Icc (0:ℝ) (1/16))
    (B:ℝ≥0∞) (hB:∀t∈Icc (0:ℝ) 1,
      (∫⁻h:A,ENNReal.ofReal |observe C Λ i a ζ s h t| ∂law C Λ)≤B):
    (∫⁻h:A,shaped C Λ i a ζ s h ∂law C Λ)≤B :=
  VisitImpulseLocalPositivePrefixCap.actual (law C Λ) C.p C.p1 (observe C Λ i a ζ s)
    (observe_meas C Λ i a ζ hs) (observe_integrable C Λ ν hKL i a ζ hs) B hB

end
end ColdStartV13.VisitImpulseLocalClockShapedPrefix
#print axioms ColdStartV13.VisitImpulseLocalClockShapedPrefix.same_prefix
#print axioms ColdStartV13.VisitImpulseLocalClockShapedPrefix.shaped_bound
