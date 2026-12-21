import ColdStartV13.VisitImpulseNativeLocalOuterEndpoint

namespace ColdStartV13.VisitEdropLocalClockSampled
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitImpulseNativeTrueAvSource ColdStartV13.VisitImpulseNativeTypedCovector
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitGaussianDirection
open ColdStartV13.VisitLengthDensity ColdStartV13.VisitOuterArithmetic
open ColdStartV13.ExponentialSquareMoment ColdStartV13.OuterTableColumns
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- The exact same signed local endpoint occurring in the true scheduled
entropy inequality equals the native joint tape endpoint in the clock FTC.
No optimizing or conditioning of the original physical sample is added. -/
theorem actual (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (hΛ : HasMoment Λ) (step : ℕ) (i : Root C.p) (a : Prefix C.p C.H)
    (ζ : Reduction C.p C.H) :
    (∫ o,∫ w,VisitImpulseNativeLocalOuterEndpoint.endpoint C Λ step i a ζ (o,w)
      ∂bracketMeasure (C.L:ℝ) ∂baseMeasure d)=
      ∫ z,VisitImpulseNativeTrueAvClock.logAt C i a 1 z ∂joint C step Λ ζ := by
  let ρ := VisitLengthDensity.law d step
  let π := bracketMeasure (C.L:ℝ)
  let : IsProbabilityMeasure π :=
    VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  let K := tape C Λ ζ
  let f := VisitImpulseNativeTrueAvClock.logAt C i a 1
  let G := fun z : ℝ×ℝ => ∫ x,∫ y,f (((z.1,x),z.2),y) ∂K ((z.1,x),z.2) ∂Λ.fst
  let T : Realization d×ℝ → ℝ×ℝ := Prod.map (sample step) id
  let H := VisitImpulseNativeLocalOuterEndpoint.endpoint C Λ step i a ζ
  have hT : Measurable T := (sample_measurable step).prodMap measurable_id
  have hMap : ((baseMeasure d).prod π).map T=ρ.prod π := by
    unfold T
    rw [← Measure.map_prod_map _ _ (sample_measurable step) measurable_id,Measure.map_id]
    rfl
  have hf : Measurable f := VisitImpulseNativeStaticLogMeas.actual C i a 1
  have hb : (1:ℝ)∈Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hI : Integrable f (joint C step Λ ζ) :=
    (VisitImpulseNativeTrueAvClock.endpoint C Λ hΛ step ζ i a hb).1
  have hG : Integrable G (ρ.prod π) :=
    VisitImpulseFixedMeanOuterL1.actual ρ Λ.fst π K f hf hI
  have hH : Integrable H ((baseMeasure d).prod π) :=
    VisitImpulseNativeLocalOuterEndpoint.actual C Λ hΛ step i a ζ
  have hEq (v : Realization d×ℝ) : G (T v)=H v := by
    apply integral_congr_ae (ae_of_all _ fun x=>?_ )
    let s := sample step v.1
    let w := max 10 v.2
    let z : Param d := ((s,x),v.2)
    have hs : s∈Icc (0:ℝ) (1/16) :=
      sampleLength_small (readScalar v.1 step 0) (readScalar v.1 step 1)
    exact VisitImpulseNativeStaticSampleRead.actual C Λ i a ζ z s w (sRead_eq z hs) rfl
  have hJoint : (∫ z,f z ∂joint C step Λ ζ) = ∫ z,G z ∂ρ.prod π := by
    rw [integral_prod G hG]
    exact VisitImpulseFixedMeanProductJoin.actual ρ Λ.fst π K f hf hI
      (fun a=>∫ y,f (a,y) ∂K a) (ae_of_all _ fun _ => ae_of_all _ fun _ => ae_of_all _ fun _ => rfl)
  calc
    _ = ∫ v,H v ∂(baseMeasure d).prod π := (integral_prod H hH).symm
    _ = ∫ v,G (T v) ∂(baseMeasure d).prod π :=
      integral_congr_ae (ae_of_all _ (fun v=>(hEq v).symm))
    _ = ∫ z,G z ∂ρ.prod π := by
      have hM : AEStronglyMeasurable G (((baseMeasure d).prod π).map T) :=
        hMap.symm ▸ hG.aestronglyMeasurable
      exact (integral_map hT.aemeasurable hM).symm.trans
        (by rw [hMap])
    _ = _ := hJoint.symm

end
end ColdStartV13.VisitEdropLocalClockSampled
#print axioms ColdStartV13.VisitEdropLocalClockSampled.actual
