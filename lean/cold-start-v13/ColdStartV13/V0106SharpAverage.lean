import ColdStartV13.V0106SharpLinear
import ColdStartV13.V0106EntropyFunctionalCore
import ColdStartV13.V0106SourceHeat

/-! Exact fresh-length averaging for the canonical outgoing physical pair.
No absolute-value relaxation and no integrability of the vector marks in
the length variable is assumed. -/
namespace ColdStartV13.V0106SharpAverage
open Set MeasureTheory ProbabilityTheory InformationTheory
open VisitArrayConditioning ClockScheduledHstarPrice KineticActualHistoryAveraging
open KineticSourceHistoryParam KineticLengthHistoryLaw KineticSourceClockSelector
open ComparisonEntropySchedule ScheduledComparisonLaw RandomLengthDisintegration
open ModerateInitializationEntropy GibbsCurvature HeatTail V0106NativeSourceEntropy
open KineticPhaseEntropyBudget VisitSharpObservationKernel ComparisonMixedMoment
open VisitImpulseNativeRootAvLog VisitSharpSeed VisitSharpPhysicalHistory Precision
open V0106EntropyFunctional
open scoped ENNReal
noncomputable section
variable {d : ℕ} [Nontrivial (Space d)]

theorem actual (C : Data d) (h0 : C.U 0=0) (hMode : ∀x,C.U 0≤C.U x)
    (hist : ℕ→ℝ×ℝ) (j : ℕ) :
    letI : IsProbabilityMeasure (ref C) := prior_probability C
    let F := C.frame
    let n := C.H-1
    let θ := ξ C.A C.k C.κ
    let V := J (scaledPotential C.U C.a)
    let a := fun s : ℝ=>(pastLengths j hist,s)
    let h' := fun s => appendScalar j (a s)
    let H := fun s=>(sourcePhaseEntropy F n θ (j+1) (gibbs V) (h' s)).toReal
    let R := fun s=>sourceRegularizer F n θ V (1/32) (j+1) (h' s)
    let P := fun s=>VisitCanonicalSharpPair.pair (bracketLaw F n θ C.L)
      (VisitSharpPosition.mark F n θ V) (VisitSharpMomentum.mark F n θ) (j+1) (h' s)
    (∫⁻s,preNoiseEntropy F n θ (ref C) j (a s) ∂lengthScalarLaw)≠⊤ →
    Integrable P lengthScalarLaw ∧ Integrable (fun s=>functional C (j+1) (h' s)) lengthScalarLaw ∧
      (∫s,functional C (j+1) (h' s) ∂lengthScalarLaw)=
        ScoreAlgebra.sharp (∫s,H s ∂lengthScalarLaw) (∫s,R s ∂lengthScalarLaw)
          (alpha C) (∫s,P s ∂lengthScalarLaw) := by
  intro F n θ V a h' H R P hf
  let : IsProbabilityMeasure (ref C) := prior_probability C
  let ν := gibbs V
  let : IsProbabilityMeasure ν := by
    change IsProbabilityMeasure (gibbs (J (scaledPotential C.U C.a)))
    rw [←physical_heat_target C]
    exact HeatEndpoint.isProbabilityMeasure_heatLaw _ _
  let X := fun s=>sourcePositionEntropy F n θ (j+1) ν (h' s)
  let K := fun s=>sourceMomentumEntropy F n θ (j+1) ν (h' s)
  have hθ := (VisitMeanForceManuscriptPressure.parameter_range C).1
  have hc := V0106EntropyFunctional.comparisons C h0 hMode
  have hhM : Measurable h' := (appendScalar_measurePreserving j).measurable.comp
    (measurable_const.prodMk measurable_id)
  have hm := (hc.1 (j+1)).comp hhM
  obtain ⟨hiR,hiH,_⟩ := V0106SourceHeat.averaged C n hθ.le hist j hf
  apply V0106SharpLinear.average lengthScalarLaw (alpha_pos C).ne' H X K R P hiH hiR
    hm.aestronglyMeasurable
  have hAM : Measurable (fun s=>preNoiseEntropy F n θ (ref C) j (a s)) := (preNoiseEntropy_measurable F n θ (ref C) j).comp
    (measurable_const.prodMk (measurable_id : Measurable (id : ℝ→ℝ)))
  filter_upwards [fresh_scalar_supported,ae_lt_top hAM hf] with s hs ha
  obtain ⟨h',he₁,he₂⟩ := exists_realized_fresh_scalar j hist hs
  have hlen : lengthParameters j h'=a s := Prod.ext he₁ he₂
  have he : pastLengths (j+1) h'=appendScalar j (a s) := by
    rw [←appendScalar_eq_pastLengths_succ,hlen]
  have hsupp := (supported_realized (j+1) h' (v:=0) le_rfl).1
  rw [he] at hsupp
  have hHeat := V0106SourceHeat.retained C n hθ.le hist j hs ha
  have hl := hc.2 (j+1) (appendScalar j (a s)) hsupp
  let Q := pastKernel F n θ (j+1) (appendScalar j (a s))
  let : IsProbabilityMeasure Q := (pastKernel_markov F n θ (j+1)).isProbabilityMeasure _
  have hK : 0≤K s := by
    change 0≤(klDiv Q (ν.prod (stdGaussian (Space d)))).toReal-(klDiv Q.fst ν).toReal
    rw [←(phase_conditional_entropy_eq Q ν (stdGaussian (Space d)) hHeat.1.ne).2.2]
    exact ENNReal.toReal_nonneg
  refine ⟨ENNReal.toReal_nonneg,hK,hHeat.2.1,?_,hl⟩
  unfold H X K sourceMomentumEntropy
  ring

end
end ColdStartV13.V0106SharpAverage
#assert_standard_axioms ColdStartV13.V0106SharpAverage.actual

#print axioms ColdStartV13.V0106SharpAverage.actual
