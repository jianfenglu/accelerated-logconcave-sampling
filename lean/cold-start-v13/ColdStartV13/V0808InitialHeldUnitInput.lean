import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitActualRawGaussianBounds
import ColdStartV13.VisitGaussianArrayLikelihood
import ColdStartV13.VisitNativeAncestralDensity
import ColdStartV13.VisitChartContinuity

set_option maxHeartbeats 1500000

/-! Positive Gaussian-envelope density of the literal beta=1 tagged
input draw, before the selected chart. The argument does not extrapolate
finite p to infinity or choose a new projected distribution. -/
namespace ColdStartV13.V0808InitialUnitInputEnvelope
open Set MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitGaussianArrayLikelihood ColdStartV13.VisitRawFullDensity ColdStartV13.VisitFullArrayChart
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitController ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitObservedPhaseWhite ColdStartV13.VisitObservedPhaseTwoSided ColdStartV13.VisitAmbientGaussianBounds
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.RelativeDeBruijn
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree ColdStartV13.VisitNativeAncestralDensity
noncomputable section

section generic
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
end generic
variable {grid rows d : ℕ} {q L : ℝ}
local notation "X" => Space d

def unitInput (F : Frame rows q L X) (depth : ℕ) (ξ : ℝ)
    (history : ℕ→ℝ×ℝ) (jstep H nw time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge grid)) (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ) :
    Measure (State d ((paddedRows grid H nw g₁ g₂).length+1)) :=
  let Q := lift (d:=d) (spareCompletion (reduced (paddedCoeff grid H nw g₁ g₂) ζ))
  let tags := actualMixedTags H time g₁ g₂ paths
  ((phaseLaw F depth ξ history (jstep+1)).prod (baseMeasure d)).map
    (fun z=>(z.1.1,replaceProjection Q z.1.2 (taggedArray tags z.2)))

theorem actual (F : Frame rows q L X) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep H nw time : ℕ) (hg : 1≤grid) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge grid)) (hi : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ) (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1) :
    let n := (paddedRows grid H nw g₁ g₂).length+1
    let Γ := unitInput F depth ξ history jstep H nw time g₁ g₂ paths ζ
    ∃ f : State d n→ℝ,Γ=densityLaw (vol d n) f ∧ ContDiff ℝ 2 f ∧
      (∀y,0<f y) ∧ ∃ C b : ℝ,0<C ∧ 0<b ∧ ∀y,f y≤C*Real.exp (-b*‖y‖^2) := by
  intro n Γ
  let ν := phaseLaw F depth ξ history (jstep+1)
  let : IsProbabilityMeasure ν := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
  let tags := actualMixedTags H time g₁ g₂ paths
  let Q := lift (d:=d) (spareCompletion η)
  let T : State d n→L[ℝ]Joint X :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.fst ℝ _ _).prod (Q.adjoint.comp (ContinuousLinearMap.snd ℝ _ _)))
  have h1 : momentumObservedLaw ν 1 (√(1-(1:ℝ)^2))=ν := by
    rw [show √(1-(1:ℝ)^2)=0 by norm_num, momentumObservedLaw]
    have he : observeMomentum (E:=X) 1 0=Prod.fst := by funext z; simp [observeMomentum]
    rw [he,measurePreserving_fst.map_eq]
  have hTwo := actual_observed_two_sided F depth hξ history jstep (β:=1) zero_le_one le_rfl
  dsimp only at hTwo
  change momentumObservedLaw (phaseLaw F depth ξ history (jstep+1)) 1 (√(1-(1:ℝ)^2))=ν at h1
  rw [h1] at hTwo
  obtain ⟨f,hν,hf,hpos,_,C,c,B,b,hC,hc,hB,hb,hUp,hLow⟩ :
      ∃ f : Joint X→ℝ,
        ν.map (WithLp.toLp 2)=densityLaw volume f ∧ ContDiff ℝ 2 f ∧ (∀y,0<f y) ∧
        (∃ D>0,∀y,‖fderiv ℝ f y‖≤D*(1+‖y‖)*f y) ∧
        ∃ C c B b : ℝ,0<C ∧ 0<c ∧ 0<B ∧ 0<b ∧
          (∀ y,f y≤C*Real.exp (-c*‖y‖^2)) ∧ (∀ y,B*Real.exp (-b*‖y‖^2)≤f y) := ⟨_,hTwo⟩
  let k := fun x=>f (T x)/stdDensity (T x)
  have hkC : ContDiff ℝ 2 k := (hf.comp T.contDiff).div (stdDensity_contDiff.comp T.contDiff)
    (fun x=>(stdDensity_pos _).ne')
  have hkP (x : State d n) : 0<k x := div_pos (hpos _) (stdDensity_pos _)
  have hs := taggedArray_standard (d:=d) tags (actualMixedTags_injective H time g₁ g₂ paths hi)
  have hQ := reduced_complement_complete (d:=d) _ _ (paddedCoeff_mass _ _ _ hg _ _) hζ₀ hζ₁
  have h := unit_law ν (baseMeasure d) (taggedArray tags) (taggedArray_measurable tags) hs Q hQ f hf hν
  obtain ⟨H₀,H₂,Hpos⟩ := fixed_ambient_density k hkC hkP
  obtain ⟨C',c',B',b',hC',hc',hB',hb',hUp',hLow'⟩ := ambient_two_sided Q hQ f hC hc hB hb hUp hLow
  refine ⟨_,h.trans H₀,H₂,?_,C',c',hC',hc',hUp'⟩
  intro y
  exact (mul_pos hB' (Real.exp_pos _)).trans_le (hLow' y)

end
end ColdStartV13.V0808InitialUnitInputEnvelope
#assert_standard_axioms ColdStartV13.V0808InitialUnitInputEnvelope.actual
#print axioms ColdStartV13.V0808InitialUnitInputEnvelope.actual

namespace ColdStartV13.V0808InitialHeldUnitInput
export ColdStartV13.V0808InitialUnitInputEnvelope (actual unit_law)
end ColdStartV13.V0808InitialHeldUnitInput
