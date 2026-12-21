import ColdStartV13.VisitActualUniformGainLikelihood
import ColdStartV13.VisitRawFullDensity
namespace ColdStartV13.VisitTerminalUnitSource
open Set MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitGaussianArrayLikelihood ColdStartV13.VisitRawFullDensity ColdStartV13.VisitFullArrayChart
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitController ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitObservedPhaseWhite ColdStartV13.VisitObservedPhaseDensityEnvelope
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.RelativeDeBruijn
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree
noncomputable section
set_option maxHeartbeats 1200000
theorem literal_phase {rows d : ℕ} {q L : ℝ}
    (F : Frame rows q L (Space d)) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep:ℕ) :
    let μ := phaseLaw F depth ξ history (jstep+1)
    ∃ f : Joint (Space d)→ℝ, μ.map (WithLp.toLp 2) = densityLaw volume f ∧ ContDiff ℝ 2 f ∧
    (∀y,0<f y) ∧ ∃ C>0,∀y,‖fderiv ℝ f y‖≤C*(1+‖y‖)*f y := by
  intro μ
  let : IsProbabilityMeasure μ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  obtain ⟨H,hs,hp,hD⟩ := actual_observed_phase_density_envelope F depth hξ history jstep (β:=1) zero_le_one le_rfl
  have h1 : momentumObservedLaw μ 1 (√(1-(1:ℝ)^2))=μ := by
    rw [show √(1-(1:ℝ)^2)=0 by norm_num, momentumObservedLaw]
    have he : observeMomentum (E:=Space d) 1 0=Prod.fst := by funext z; simp [observeMomentum]
    rw [he,measurePreserving_fst.map_eq]
  exact ⟨_,h1 ▸ H,hs,hp,hD⟩
variable {X E Ω : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
 [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
 [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
theorem unit_law (μ:Measure (X×X)) [IsProbabilityMeasure μ] (ν:Measure Ω) [IsProbabilityMeasure ν]
    (U:Ω→E) (hUm : Measurable U) (hU : HasLaw U (stdGaussian E) ν) (Q:X→L[ℝ]E) (hQ:Q.adjoint.comp Q=ContinuousLinearMap.id ℝ X)
    (f:Joint X→ℝ) (hf:ContDiff ℝ 2 f) (hμ:μ.map (WithLp.toLp 2)=densityLaw volume f) :
    let B := fun z:(X×X)×Ω=>(z.1.1,replaceProjection Q z.1.2 (U z.2))
    let lik := fun z:X×E=>f (WithLp.toLp 2 (z.1,Q.adjoint z.2))/stdDensity (WithLp.toLp 2 (z.1,Q.adjoint z.2))
    (μ.prod ν).map B = densityLaw ((stdGaussian X).prod (stdGaussian E)) lik := by
  intro B lik
  have hB : Measurable B := by dsimp [B,replaceProjection]; fun_prop
  have hRQ (w:X) : remComp Q hQ (Q w)=0 := by
    apply Subtype.ext
    change Q w-Q (Q.adjoint (Q w))=0
    have hw : Q.adjoint (Q w)=w := congrArg (fun T:X→L[ℝ]X=>T w) hQ
    rw [hw,sub_self]
  have hR (P:X) (w:E) : remComp Q hQ (replaceProjection Q P w)=remComp Q hQ w := by
    rw [replaceProjection_split,map_add,remComp_remainder,hRQ,add_zero]
  apply raw_gaussian_likelihood Q hQ _ f hf.continuous.measurable
  rw [Measure.map_map (coordinates Q hQ).continuous.measurable hB]
  have he : (coordinates Q hQ) ∘ B = Prod.map (WithLp.toLp 2) ((remComp Q hQ) ∘ U) := by
    funext z
    change (WithLp.toLp 2 (z.1.1,Q.adjoint (replaceProjection Q z.1.2 (U z.2))),remComp Q hQ (replaceProjection Q z.1.2 (U z.2)))=_
    rw [read_replacement Q hQ,hR]; rfl
  rw [he, ←Measure.map_prod_map _ _ (WithLp.measurable_toLp 2 _) ((remComp Q hQ).continuous.measurable.comp hUm), hμ,
    ←Measure.map_map (remComp Q hQ).continuous.measurable hUm,hU.map_eq,remComp_stdGaussian]
end
end ColdStartV13.VisitTerminalUnitSource
#print axioms ColdStartV13.VisitTerminalUnitSource.literal_phase
#print axioms ColdStartV13.VisitTerminalUnitSource.unit_law
