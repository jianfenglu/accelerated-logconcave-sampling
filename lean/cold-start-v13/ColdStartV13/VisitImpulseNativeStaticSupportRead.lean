import ColdStartV13.VisitImpulseNativeStaticSampleRead
import ColdStartV13.VisitCoefficientOmegaResidual

namespace ColdStartV13.VisitImpulseNativeStaticSupportRead
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitImpulseNativeTrueAvSource ColdStartV13.OuterTableColumns
open ColdStartV13.VisitCoefficientOmegaResidual ColdStartV13.VisitLengthDensity
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitGaussianDirection
open ColdStartV13.VisitOuterArithmetic
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- The exact conditional integral can be rewritten on the original
length and precision supports. This substitution, by itself, does
not assume or use any integrability of the nested payoff. -/
theorem actual (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (step : ℕ) (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) :
    let ρ := VisitLengthDensity.law d step
    let π := bracketMeasure (C.L:ℝ)
    let f := VisitImpulseNativeTrueAvClock.logAt C i a 1
    let K := tape C Λ ζ
    (∫ s,∫ p,∫ x,∫ y,f (((s,x),p),y) ∂K ((s,x),p) ∂Λ.fst ∂π ∂ρ) =
      ∫ s,∫ p,∫ x,∫ y,VisitImpulseNativeStaticPhaseLog.logAt C i a 1 (x,y)
        ∂VisitImpulseNativeTypedCovector.law C (Λ.condKernel x) ζ s p ∂Λ.fst ∂π ∂ρ := by
  intro ρ π f K
  have hS : ∀ᵐ s ∂ρ,s∈Icc (0:ℝ) (1/16) := by
    change ∀ᵐ s ∂(baseMeasure d).map (sample step),s∈Icc (0:ℝ) (1/16)
    apply (ae_map_iff (p:=fun s : ℝ=>s∈Icc (0:ℝ) (1/16))
      (sample_measurable step).aemeasurable measurableSet_Icc).mpr
    exact ae_of_all _ (fun ω=>sampleLength_small (readScalar ω step 0) (readScalar ω step 1))
  apply integral_congr_ae
  filter_upwards [hS] with s hs
  apply integral_congr_ae
  filter_upwards [supportP C] with p hp
  apply integral_congr_ae
  apply ae_of_all
  intro x
  let h : Param d := ((s,x),p)
  have hs' : sRead h=s := sRead_eq h hs
  have hp' : pRead h=p := max_eq_right hp.1.le
  exact VisitImpulseNativeStaticSampleRead.actual C Λ i a ζ h s p hs' hp'

end
end ColdStartV13.VisitImpulseNativeStaticSupportRead
#print axioms ColdStartV13.VisitImpulseNativeStaticSupportRead.actual
