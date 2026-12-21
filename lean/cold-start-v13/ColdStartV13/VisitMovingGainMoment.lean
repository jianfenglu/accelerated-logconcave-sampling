import ColdStartV13.VisitGaussianArrayLikelihood
import ColdStartV13.VisitObservedPhaseDensityEnvelope
namespace ColdStartV13.VisitMovingGainMoment
open MeasureTheory ProbabilityTheory InnerProductSpace WithLp
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitFullArrayChart ColdStartV13.VisitJointPhaseWhite
open ColdStartV13.VisitJointPhaseDensityPullback ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitGaussianArrayLikelihood ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.ExponentialSquareMoment ColdStartV13.ComparisonMomentStep
open scoped ENNReal RealInnerProductSpace
noncomputable section
variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E]

theorem raw_hasMoment (Q : X→L[ℝ] E) (hQ : Q.adjoint.comp Q = ContinuousLinearMap.id ℝ X)
    (k : Joint X→ℝ) (hk : Measurable k) [IsProbabilityMeasure (densityLaw (stdGaussian (Joint X)) k)]
    (h : HasMoment (densityLaw (stdGaussian (Joint X)) k)) :
    HasMoment (densityLaw ((stdGaussian X).prod (stdGaussian E))
      (fun z => k (WithLp.toLp 2 (z.1,Q.adjoint z.2)))) := by
  let B := coordinates Q hQ
  let like := fun z : Joint X×Complement Q => k z.1
  let m := densityLaw ((stdGaussian X).prod (stdGaussian E)) (like ∘ B)
  have hm : Measurable like := hk.comp measurable_fst
  have hlaw : m.map B = (densityLaw (stdGaussian (Joint X)) k).prod (stdGaussian (Complement Q)) := by
    unfold m densityLaw
    rw [prod_withDensity_left hk.ennreal_ofReal]
    rw [show (fun x => ENNReal.ofReal ((like ∘ B) x)) = (fun y => ENNReal.ofReal (like y)) ∘ B from rfl,
      map_density_pullback _ B.continuous.measurable hm.ennreal_ofReal,gaussian_native_chart_law]
  have hs : HasMoment (m.map B) := hlaw ▸ prod_hasMoment h std_hasMoment
  have hi := map_lipschitz B.symm.toContinuousLinearMap.lipschitzWith hs
  change HasMoment ((m.map B).map B.symm) at hi
  rw [Measure.map_map B.symm.continuous.measurable B.continuous.measurable] at hi
  rw [show ⇑B.symm ∘ ⇑B = id from funext (fun z => B.symm_apply_apply z)] at hi
  rw [Measure.map_id] at hi
  have hem : m = densityLaw ((stdGaussian X).prod (stdGaussian E)) (fun z => k (WithLp.toLp 2 (z.1,Q.adjoint z.2))) := by
    unfold m
    congr 1
  exact hem ▸ hi

theorem observed_law_hasMoment (μ : Measure (X×X)) [IsProbabilityMeasure μ] (h : HasMoment μ) (β σ : ℝ) :
    IsProbabilityMeasure ((momentumObservedLaw μ β σ).map (WithLp.toLp 2)) ∧
    HasMoment ((momentumObservedLaw μ β σ).map (WithLp.toLp 2)) := by
  let U := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm
  let A := ContinuousLinearMap.fst ℝ (X×X) X
  let C := ContinuousLinearMap.snd ℝ (X×X) X
  let P := ContinuousLinearMap.fst ℝ X X
  let V := ContinuousLinearMap.snd ℝ X X
  let O := (P.comp A).prod (β • (V.comp A) + σ • C)
  let ρ := momentumObservedLaw μ β σ
  have hρ : ρ = (μ.prod (stdGaussian X)).map O := rfl
  let : IsProbabilityMeasure ρ := hρ ▸ (Measure.isProbabilityMeasure_map_iff O.continuous.measurable.aemeasurable).2 inferInstance
  have hM : HasMoment ρ := hρ ▸ map_lipschitz O.lipschitzWith (prod_hasMoment h std_hasMoment)
  exact ⟨(Measure.isProbabilityMeasure_map_iff U.continuous.measurable.aemeasurable).2 (inferInstance : IsProbabilityMeasure ρ),
    map_lipschitz U.toContinuousLinearMap.lipschitzWith hM⟩
end
end ColdStartV13.VisitMovingGainMoment
#print axioms ColdStartV13.VisitMovingGainMoment.raw_hasMoment
#print axioms ColdStartV13.VisitMovingGainMoment.observed_law_hasMoment