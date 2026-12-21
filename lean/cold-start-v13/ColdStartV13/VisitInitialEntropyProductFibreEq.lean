import ColdStartV13.VisitInitialEntropyProductParams

namespace ColdStartV13.VisitInitialEntropyProductFibreEq
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitTerminalCharts
open ColdStartV13.VisitTerminalBorelSource ColdStartV13.VisitTerminalBorelJets
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientInitialEndpoint
open ColdStartV13.VisitInitialEntropyLagPrice ColdStartV13.VisitInitialEntropyCompactLag
open ColdStartV13.VisitInitialEntropyCompactColumn ColdStartV13.VisitInitialEntropyOriginalFibre
open ColdStartV13.VisitCoefficientInitialNativeLag ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientSourceBochner
open scoped ENNReal
noncomputable section

variable {d : ℕ}
local notation "X" => Space d

/-- The original absolute coefficient product on an exact native
fixed physical conditional fibre, rewritten as a genuine measurable
momentum/mark test under its unchanged retained law. -/
theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (x : X) (s : ℝ) {p : ℝ} (hp : 10≤p) (θ : X→X≃ᵐX) (hθ : Matches C t θ) :
    let μ := Λ.condKernel x
    let β := gain p
    let e := full β (retained C.p C.H ζ s)
    let r := (0:Fin (Total C.p C.H)).castSucc
    absProduct C t Λ ζ s x p=
      ∫⁻ y,slotProduct C t x s θ (readBlock r y) (z μ β (normalizedRead β e y))
        ∂(sourceRetainedJoint μ (axis β e) β).fst := by
  intro μ β e r
  unfold absProduct
  apply lintegral_congr
  intro y
  exact VisitInitialEntropyProductParams.body_eq C ht μ ζ (s,x) hp θ hθ y

#print axioms actual
end
end ColdStartV13.VisitInitialEntropyProductFibreEq
