import ColdStartV13.VisitMeanForceOriginalConditional
import ColdStartV13.VisitMeanForceFrontierPressure

namespace ColdStartV13.VisitMeanForceLiteralPressureRead
open Set Finset MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitMeanForcePhysicalImpulse
open ColdStartV13.ComparisonLengthContinuous
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitMeanForcePressureGeometry (rootOf prior)
open ColdStartV13.VisitMeanForceUnitActiveLaw (unitActive)
open ColdStartV13.VisitMeanForceUnitCenterLaw (centerActive)
open ColdStartV13.VisitMeanForceOriginalPairColumn (ones)
open ColdStartV13.VisitMeanForceOriginalConditional (conditionalInput)
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ExponentialSquareMoment ColdStartV13.HeatFlowVelocity ColdStartV13.ScoreAlgebra
open scoped ENNReal
noncomputable section
variable {p d : ℕ} {q L : ℝ}
local notation "X" => Space d

/-- Original g_S at fixed physical X: normalized original momentum
impulse under the same conditional momentum and Gaussian pair law.
Height elimination only fixes the type of the actual physical input. -/
def g (F : Frame p q L X) (H : ℕ) (μ : Measure X) (x : X) (S : ℝ) : X :=
  match H with
  | 0 => 0
  | h+1 =>
    ∫ z:Input p (h+1) d,(S/2)⁻¹ • (z.1.2-impulseAtLength F h S z)
      ∂conditionalInput (p:=p) (h:=h) μ x

/-- The manuscript writes the same quantity as its true conditional
expectation divided by the fixed half-length b=S/2. -/
theorem expected_divided (F : Frame p q L X) (h : ℕ) (μ : Measure X)
    (x : X) (S : ℝ) :
    g F (h+1) μ x S = (S/2)⁻¹ •
      (∫ z : Input p (h+1) d,z.1.2-impulseAtLength F h S z
        ∂conditionalInput (p:=p) (h:=h) μ x) := by
  change (∫ z : Input p (h+1) d,(S/2)⁻¹ • (z.1.2-impulseAtLength F h S z)
      ∂conditionalInput (p:=p) (h:=h) μ x) = _
  rw [integral_smul]

theorem actual_read (F : Frame p q L X) {H : ℕ} (hH : 0<H)
    (μ : Measure X) [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    (x : X) {S : ℝ} (hS : S≠0) :
    g F H μ x S = ∑ i : Index p (H-1),weight i •
      (∫ y,F.force (leafRadius q i) (centerActive F (rootOf i) (entry i).1.2 x y)
        ∂unitActive μ (retained p H (ones p H) S)) := by
  cases H with
  | zero => omega
  | succ h => exact VisitMeanForceOriginalConditional.actual (h:=h) F μ hμ x hS

/-- The quantity priced at the native weighted frontier is exactly
the literal manuscript conditional comparison gain, on one common
full-X set for every physically nonzero sampled length. -/
theorem actual (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (hΛ : HasMoment Λ) :
    ∀ᵐ x ∂Λ.fst,∀ S : ℝ,S≠0 → ∀ ξ : ℝ,
      VisitMeanForceFrontierPressure.pressure C (ones C.p C.H) (Λ.condKernel x) x S ξ =
      ENNReal.ofReal (ξ*forceGap (heatPotential (prior C) 1) x
        (gradient (heatPotential (prior C) 1) x) (g C.frame C.H (Λ.condKernel x) x S) ξ) := by
  filter_upwards [VisitMeanForceUnitCenterMoments.conditional_moment Λ hΛ] with x hx
  intro S hS ξ
  have hH : 0<C.H := by unfold Data.H; have := C.k16; omega
  have hMean : VisitMeanForceFrontierPressure.mean C (ones C.p C.H) (Λ.condKernel x) x S =
      g C.frame C.H (Λ.condKernel x) x S := by
    rw [actual_read C.frame hH (Λ.condKernel x) hx x hS]; rfl
  unfold VisitMeanForceFrontierPressure.pressure
  rw [hMean]

end
end ColdStartV13.VisitMeanForceLiteralPressureRead
#print axioms ColdStartV13.VisitMeanForceLiteralPressureRead.expected_divided
#print axioms ColdStartV13.VisitMeanForceLiteralPressureRead.actual_read
#print axioms ColdStartV13.VisitMeanForceLiteralPressureRead.actual
