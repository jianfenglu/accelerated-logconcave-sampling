import ColdStartV13.VisitEdropLocalRateMean
import ColdStartV13.VisitEdropLocalClockSampled

/-! The literal original sampled static local endpoint is the real
joint integral of the physical conditional rate mean. This step has
no momentum/lag price or cross-owner assumption. -/
namespace ColdStartV13.VisitEdropLocalEndpointMean
open Set Filter MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitImpulseNativeTypedCovector ColdStartV13.VisitImpulseNativeTrueAvSource
open ColdStartV13.VisitImpulseNativeTrueAvClock ColdStartV13.ExponentialSquareMoment
open ColdStartV13.VisitGaussianSupply ColdStartV13.OuterTableColumns
open scoped ProbabilityTheory
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "τ" => volume.restrict (Ioc (0:ℝ) 1)

theorem actual (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (hΛ : HasMoment Λ)
    (step : ℕ) (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) :
    (∫ o,∫ w,VisitImpulseNativeLocalOuterEndpoint.endpoint C Λ step i a ζ (o,w)
      ∂bracketMeasure (C.L:ℝ) ∂baseMeasure d) =
      ∫ z,VisitEdropLocalRateMean.mean C Λ i a ζ z ∂(Measure.prod τ (parameters C step Λ)) := by
  let P := parameters C step Λ
  let K := tape C Λ ζ
  let M := VisitEdropLocalRateMean.mean C Λ i a ζ
  have hM : Integrable M (Measure.prod τ P) := (VisitEdropLocalRateMean.actual C Λ hΛ step i a ζ).2
  have hE := (VisitImpulseNativeTrueAvClock.endpoint C Λ hΛ step ζ i a
    (b:=1) (by norm_num)).2
  rw [VisitEdropLocalClockSampled.actual C Λ hΛ step i a ζ,hE,
    intervalIntegral.integral_of_le (show (0:ℝ)≤1 by norm_num),integral_prod M hM]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht' : t∈Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
  have hR : Integrable (rate C i a t) (P ⊗ₘ K) :=
    (rate_l1 C Λ hΛ step ζ i a ht').2
  change (∫ y,rate C i a t y ∂P ⊗ₘ K)=∫ z,M (t,z) ∂P
  rw [Measure.integral_compProd hR]
  apply integral_congr_ae (ae_of_all _ (fun z=>?_))
  exact (VisitEdropLocalRateMean.mean_eq C Λ i a ζ (t,z) ht').symm

end
end ColdStartV13.VisitEdropLocalEndpointMean
#print axioms ColdStartV13.VisitEdropLocalEndpointMean.actual
