import ColdStartV13.VisitGaussianArrayLikelihood
import ColdStartV13.VisitActualMixedArrayDensity
namespace ColdStartV13.VisitActualMovingGainLikelihood
open MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitActualPositionSourceLaw ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitController
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitSpareRead ColdStartV13.VisitSpareAttenuation
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitObservedPhaseWhite ColdStartV13.VisitObservedPhaseDensityEnvelope
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.RelativeDeBruijn
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree
open private precisionGain_bounds column_geometry from ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitGaussianArrayLikelihood ColdStartV13.VisitFullArrayChart
open ColdStartV13.VisitActualMixedArrayDensity
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1500000

theorem native_likelihood_from_retained {grid d : ℕ} (μ : Measure (Space d×Space d)) [IsProbabilityMeasure μ]
    (H nw time : ℕ) (hgrid : 1 ≤ grid) (g₁ g₂ : ℝ)
    (paths : Fin nw → List (Edge grid)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length → ℝ)
    (hζ₀ : ∀ i, 0 ≤ ζ i) (hζ₁ : ∀ i, ζ i ≤ 1)
    {p : ℝ} (hp : 10 ≤ p) (f : Joint (Space d)→ℝ) (hf : Measurable f)
    (hLaw : (momentumObservedLaw μ (precisionGain p) (√(1-(precisionGain p)^2))).map (WithLp.toLp 2) = densityLaw volume f) :
    let ρ := μ.map (Prod.swap : Space d×Space d → Space d×Space d)
    let n := (paddedRows grid H nw g₁ g₂).length
    let tags := actualMixedTags H time g₁ g₂ paths
    let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
    let e := spareCompletion η
    let β := precisionGain p
    let j := Fin.last n
    let a := spareGain e j β
    let Q₁ := lift (d:=d) e
    let Q := lift (d:=d) (observedColumn e j β)
    let G := stdGaussian (Space d)
    let raw := fun z : (Space d×Space d)×(Realization d×Space d) =>
      let y := attenuateSample Q₁ (lift (basis j)) a (√(1-a^2)) z.1.1
        (taggedArray tags z.2.1,z.2.2)
      (z.1.2,y)
    let mraw := (ρ.prod ((baseMeasure d).prod G)).map raw
    mraw = densityLaw ((stdGaussian (Space d)).prod (stdGaussian (ArraySpace (n+1) d)))
      (fun z => f (WithLp.toLp 2 (z.1,Q.adjoint z.2)) / stdDensity (WithLp.toLp 2 (z.1,Q.adjoint z.2))) := by
  intro ρ n tags η e β j a Q₁ Q G raw mraw
  have hQ : Q.adjoint.comp Q = ContinuousLinearMap.id ℝ (Space d) := actual_mixed_observed_isometry (d:=d) H nw hgrid g₁ g₂ ζ hζ₀ hζ₁ hp
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  let A := fun z : (Space d×Space d)×(Realization d×Space d) =>
    let y := attenuateSample Q₁ (lift (basis j)) a (√(1-a^2)) z.1.1
      (taggedArray tags z.2.1,z.2.2)
    ((Q.adjoint y,z.1.2),remainder Q y)
  let A' := fun z : (Space d×Space d)×ArraySpace (n+1) d => (WithLp.toLp 2 (Prod.swap z.1),z.2)
  let B := fun z : (Space d×Space d)×Space d => (gainRead β (√(1-β^2)) z.1.1 z.2,z.1.2)
  have hA : Measurable A := by
    let L := fun x : (Space d×Space d)×(ArraySpace (n+1) d×Space d) =>
      let y := attenuateSample Q₁ (lift (basis j)) a (√(1-a^2)) x.1.1 x.2
      ((Q.adjoint y,x.1.2),remainder Q y)
    have hL : Continuous L := by unfold L attenuateSample replaceProjection; fun_prop
    let K : (Space d×Space d)×(Realization d×Space d) → (Space d×Space d)×(ArraySpace (n+1) d×Space d) := fun z =>
      (z.1, taggedArray (d:=d) tags z.2.1,z.2.2)
    have hK : Measurable K := measurable_fst.prodMk
      (((taggedArray_measurable (d:=d) tags).comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))
    change Measurable (L ∘ K)
    exact hL.measurable.comp hK
  have hA' : Measurable (A' : (Space d×Space d)×ArraySpace (n+1) d →
      Joint (Space d)×ArraySpace (n+1) d) :=
    ((WithLp.measurable_toLp _ _).comp measurable_swap).prodMap measurable_id
  have hExact := actual_mixed_position_chart_law ρ H nw time hgrid g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  change (ρ.prod ((baseMeasure d).prod G)).map A =
    ((ρ.prod G).map B).prod ((stdGaussian (ArraySpace (n+1) d)).map (remainder Q)) at hExact
  let m := (ρ.prod ((baseMeasure d).prod G)).map (A' ∘ A)
  have hM : m = ((momentumObservedLaw μ β (√(1-β^2))).map (WithLp.toLp 2)).prod
      ((stdGaussian (ArraySpace (n+1) d)).map (remainder Q)) := by
    unfold m
    rw [← Measure.map_map hA' hA,hExact]
    change (((ρ.prod G).map B).prod
      ((stdGaussian (ArraySpace (n+1) d)).map (remainder Q))).map
        (Prod.map ((WithLp.toLp 2) ∘ Prod.swap) id) = _
    rw [← Measure.map_prod_map _ _ ((WithLp.measurable_toLp _ _).comp measurable_swap) measurable_id,
      Measure.map_id, swap_momentum_read μ β (√(1-β^2))]
  change (momentumObservedLaw μ β (√(1-β^2))).map (WithLp.toLp 2) = densityLaw volume f at hLaw
  rw [hLaw] at hM
  have hRaw : Measurable raw := by
    let l := fun x : (Space d×Space d)×(ArraySpace (n+1) d×Space d) =>
      (x.1.2,attenuateSample Q₁ (lift (basis j)) a (√(1-a^2)) x.1.1 x.2)
    let k : (Space d×Space d)×(Realization d×Space d) → (Space d×Space d)×(ArraySpace (n+1) d×Space d) :=
      fun z => (z.1,taggedArray tags z.2.1,z.2.2)
    have hl : Continuous l := by unfold l attenuateSample replaceProjection; fun_prop
    have hk : Measurable k := measurable_fst.prodMk
      (((taggedArray_measurable (d:=d) tags).comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))
    change Measurable (l ∘ k)
    exact hl.measurable.comp hk
  apply raw_gaussian_likelihood Q hQ mraw f hf
  have he : mraw.map (coordinates Q hQ) = m.map (Prod.map id (remComp Q hQ)) := by
    unfold mraw m
    rw [Measure.map_map (coordinates Q hQ).continuous.measurable hRaw,
       Measure.map_map (measurable_id.prodMap (remComp Q hQ).continuous.measurable) (hA'.comp hA)]
    congr 1
    funext z
    change (WithLp.toLp 2 (z.1.2,Q.adjoint (raw z).2),remComp Q hQ (raw z).2) = _
    simp [raw,A,A',Function.comp_def,remComp_remainder]
  have ho : Measurable (observeMomentum (E:=Space d) β (√(1-β^2))) := by unfold observeMomentum; fun_prop
  let : IsProbabilityMeasure (momentumObservedLaw μ β (√(1-β^2))) := (Measure.isProbabilityMeasure_map_iff ho.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (densityLaw volume f) := hLaw ▸ (Measure.isProbabilityMeasure_map_iff (WithLp.measurable_toLp 2 _).aemeasurable).2 inferInstance
  rw [he,hM,← Measure.map_prod_map _ _ measurable_id (remComp Q hQ).continuous.measurable,Measure.map_id,
    Measure.map_map (remComp Q hQ).continuous.measurable (remainder Q).continuous.measurable]
  rw [show remComp Q hQ ∘ remainder Q = remComp Q hQ from funext (remComp_remainder Q hQ),remComp_stdGaussian]

end
end ColdStartV13.VisitActualMovingGainLikelihood
#print axioms ColdStartV13.VisitActualMovingGainLikelihood.native_likelihood_from_retained

namespace ColdStartV13.VisitActualMovingGainLikelihood
open MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitActualPositionSourceLaw ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitController
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitSpareRead ColdStartV13.VisitSpareAttenuation
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitObservedPhaseWhite ColdStartV13.VisitObservedPhaseDensityEnvelope
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.RelativeDeBruijn
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree
open private precisionGain_bounds column_geometry from ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitGaussianArrayLikelihood ColdStartV13.VisitFullArrayChart
open ColdStartV13.VisitActualMixedArrayDensity
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1500000

/-- One positive C² retained likelihood works at *every* admissible reduction
row, cutoff, and tag schedule; its choice precedes all gain data. -/
theorem actual_uniform_gain_likelihood {grid rows d : ℕ} {q L : ℝ}
    (F : Frame rows q L (Space d)) (depth : ℕ) {ξ : ℝ} (hξ : 0 < ξ)
    (history : ℕ → ℝ×ℝ) (jstep : ℕ) {p : ℝ} (hp : 10 ≤ p) :
    ∃ k : Joint (Space d) → ℝ, ContDiff ℝ 2 k ∧ (∀ y,0 < k y) ∧
      (momentumObservedLaw (phaseLaw F depth ξ history (jstep+1)) (precisionGain p)
          (√(1-(precisionGain p)^2))).map (WithLp.toLp 2) = densityLaw (stdGaussian _) k ∧
      ∀ (H nw time : ℕ) (_hgrid : 1 ≤ grid) (g₁ g₂ : ℝ)
        (paths : Fin nw → List (Edge grid)) (_hpaths : Function.Injective paths)
        (ζ : Fin (paddedRows grid H nw g₁ g₂).length → ℝ)
        (_hζ₀ : ∀ i, 0 ≤ ζ i) (_hζ₁ : ∀ i, ζ i ≤ 1),
    let ρ := (phaseLaw F depth ξ history (jstep+1)).map (Prod.swap : Space d×Space d → Space d×Space d)
    let n := (paddedRows grid H nw g₁ g₂).length
    let tags := actualMixedTags H time g₁ g₂ paths
    let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
    let e := spareCompletion η
    let β := precisionGain p
    let j := Fin.last n
    let a := spareGain e j β
    let Q₁ := lift (d:=d) e
    let Q := lift (d:=d) (observedColumn e j β)
    let G := stdGaussian (Space d)
    let raw := fun z : (Space d×Space d)×(Realization d×Space d) =>
      let y := attenuateSample Q₁ (lift (basis j)) a (√(1-a^2)) z.1.1
        (taggedArray tags z.2.1,z.2.2)
      (z.1.2,y)
    let mraw := (ρ.prod ((baseMeasure d).prod G)).map raw
    mraw = densityLaw ((stdGaussian (Space d)).prod (stdGaussian (ArraySpace (n+1) d)))
      (fun z => k (WithLp.toLp 2 (z.1,Q.adjoint z.2))) := by
  let μ := phaseLaw F depth ξ history (jstep+1)
  let β := precisionGain p
  let : IsProbabilityMeasure μ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  obtain ⟨hb,_,hβ₁⟩ := precisionGain_bounds hp
  have hβL : 0 ≤ β := hb.le
  have hβU : β ≤ 1 := (sq_le_sq₀ hb.le (by norm_num : 0 ≤ (1:ℝ))).1 (by simpa using hβ₁)
  obtain ⟨h₁,h₂,h₃,_⟩ := actual_observed_phase_density_envelope F depth hξ history jstep hβL hβU
  obtain ⟨f,hLaw,hDiff,hPos⟩ : ∃ f : Joint (Space d)→ℝ,
      (momentumObservedLaw μ β (√(1-β^2))).map (WithLp.toLp 2) = densityLaw volume f ∧
      ContDiff ℝ 2 f ∧ (∀ z,0 < f z) := ⟨_,h₁,h₂,h₃⟩
  refine ⟨fun z => f z/stdDensity z, hDiff.div stdDensity_contDiff (fun z => (stdDensity_pos z).ne'),
    fun z => div_pos (hPos z) (stdDensity_pos z),?_,?_⟩
  · exact hLaw.trans (volume_relative_gaussian _ hDiff.continuous.measurable)
  · intro H nw time hgrid g₁ g₂ paths hpaths ζ hζ₀ hζ₁
    exact native_likelihood_from_retained μ H nw time hgrid g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp f hDiff.continuous.measurable hLaw
end
end ColdStartV13.VisitActualMovingGainLikelihood
#print axioms ColdStartV13.VisitActualMovingGainLikelihood.actual_uniform_gain_likelihood