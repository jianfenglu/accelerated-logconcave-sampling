import ColdStartV13.VisitMeanForceLiteralPressureRead
import ColdStartV13.VisitLengthDensity

namespace ColdStartV13.VisitMeanForceLiteralPressureSample
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitLengthDensity ColdStartV13.VisitOuterArithmetic
open ColdStartV13.VisitMeanForceOriginalPairColumn (ones)
open ColdStartV13.VisitMeanForcePressureGeometry (prior)
open ColdStartV13.VisitMeanForceLiteralPressureRead (g)
open ColdStartV13.ExponentialSquareMoment ColdStartV13.HeatFlowVelocity ColdStartV13.ScoreAlgebra
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- The actual sampled length, not only its closed support, never
uses the zero-length branch of the literal pressure normalization. -/
theorem ae_nonzero (d step : ℕ) : ∀ᵐ S ∂law d step,S≠0 := by
  change ∀ᵐ S ∂(ColdStartV13.VisitGaussianSupply.baseMeasure d).map (sample step),S≠0
  apply (ae_map_iff (p:=fun S:ℝ=>S≠0) (sample_measurable step).aemeasurable
    (measurableSet_singleton (0:ℝ)).compl).mpr
  refine ae_of_all _ (fun ω=>?_ )
  have h : 0<sample step ω := by
    unfold sample sampleLength hi
    positivity
  exact h.ne'

/-- The source of the paid positive average is literally the
manuscript conditional g_S, without replacing the sampled length,
the conditional physical momentum, or the two comparison draws. -/
theorem same_average (C : Data d) (step : ℕ) (Λ : Measure (X×X))
    [IsProbabilityMeasure Λ] (hΛ : HasMoment Λ) (ξ : ℝ) :
    (∫⁻S,∫⁻x,VisitMeanForceFrontierPressure.pressure C
      (ones C.p C.H) (Λ.condKernel x) x S ξ ∂Λ.fst ∂law d step) =
    ∫⁻S,∫⁻x,ENNReal.ofReal (ξ*forceGap (heatPotential (prior C) 1) x
      (gradient (heatPotential (prior C) 1) x) (g C.frame C.H (Λ.condKernel x) x S) ξ)
      ∂Λ.fst ∂law d step := by
  apply lintegral_congr_ae
  filter_upwards [ae_nonzero d step] with S hS
  apply lintegral_congr_ae
  filter_upwards [VisitMeanForceLiteralPressureRead.actual C Λ hΛ] with x hx
  exact hx S hS ξ

end
end ColdStartV13.VisitMeanForceLiteralPressureSample
#print axioms ColdStartV13.VisitMeanForceLiteralPressureSample.ae_nonzero
#print axioms ColdStartV13.VisitMeanForceLiteralPressureSample.same_average
