import ColdStartV13.VisitActualPositionSourceLaw
import ColdStartV13.VisitPositionSourceCondExp

namespace ColdStartV13.VisitActualPositionMarks
open MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitController ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitSpareRead ColdStartV13.VisitSpareAttenuation
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitActualPositionSourceLaw ColdStartV13.VisitPositionSourceCondExp
open ColdStartV13.HeatNoiseScore
noncomputable section

set_option maxHeartbeats 1800000 in
/-- Actual source relative-position mark at lower precision: the Gaussian
score of the sufficient moving column is exactly the full-array
conditional mean of the same position-noise mark. -/
theorem actual_mixed_lower_absolute_mark {grid d : ℕ}
    (ρ : Measure (Space d×Space d)) [IsProbabilityMeasure ρ]
    (hX₀ : Integrable (Prod.snd : Space d×Space d → Space d) ρ)
    (H nw time : ℕ) (hgrid : 1 ≤ grid) (g₁ g₂ : ℝ)
    (paths : Fin nw → List (Edge grid)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length → ℝ)
    (hζ₀ : ∀ i, 0 ≤ ζ i) (hζ₁ : ∀ i, ζ i ≤ 1)
    {p v : ℝ} (hp : 10 ≤ p) (hv : 0<v) :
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
    let ν₀ := ρ.prod ((baseMeasure d).prod G)
    let μ := ν₀.prod G
    let q := (ρ.prod G).map (fun z => (gainRead β (√(1-β^2)) z.1.1 z.2,z.1.2))
    let Y := fun z : (Space d×Space d)×(Realization d×Space d) =>
      attenuateSample Q₁ (lift (basis j)) a (√(1-a^2)) z.1.1 (taggedArray tags z.2.1,z.2.2)
    let X := fun z : ((Space d×Space d)×(Realization d×Space d))×Space d =>
      heatObservation v (z.1.1.2,z.2)
    letI : IsProbabilityMeasure q := (Measure.isProbabilityMeasure_map_iff
      (by unfold gainRead; fun_prop)).2 inferInstance
    μ[fun z => -(Real.sqrt v)⁻¹ • z.2 |
      (inferInstance : MeasurableSpace (ArraySpace (n+1) d×Space d)).comap
        (fun z => (Y z.1,X z))] =ᵐ[μ]
      fun z => logDensityScore (q.condKernel (Q.adjoint (Y z.1))) v (X z) := by
  intro n tags η e β j a Q₁ Q G ν₀ μ q Y X
  let R : (Space d×Space d)×Space d → Space d×Space d :=
    fun z => (gainRead β (√(1-β^2)) z.1.1 z.2,z.1.2)
  have hR : Measurable R := by unfold R gainRead; fun_prop
  let : IsProbabilityMeasure q :=
    (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance
  have hQ : Integrable (Prod.snd : Space d×Space d → Space d) q :=
    (integrable_map_measure measurable_snd.stronglyMeasurable.aestronglyMeasurable hR.aemeasurable).2
      (hX₀.comp_fst G)
  let C := (stdGaussian (ArraySpace (n+1) d)).map (remainder Q)
  let : IsProbabilityMeasure C :=
    (Measure.isProbabilityMeasure_map_iff (remainder Q).continuous.aemeasurable).2 inferInstance
  have hY : Measurable Y := by
    let f : Space d×(ArraySpace (n+1) d×Space d) → ArraySpace (n+1) d :=
      fun z => attenuateSample Q₁ (lift (basis j)) a (√(1-a^2)) z.1 z.2
    have hf : Continuous f := by unfold f attenuateSample replaceProjection; fun_prop
    let g : (Space d×Space d)×(Realization d×Space d) →
        Space d×(ArraySpace (n+1) d×Space d) :=
      fun z => (z.1.1,taggedArray (d:=d) tags z.2.1,z.2.2)
    have hg : Measurable g := by
      unfold g
      exact (measurable_fst.comp measurable_fst).prodMk
        (((taggedArray_measurable (d:=d) tags).comp (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd))
    change Measurable (f ∘ g)
    exact hf.measurable.comp hg
  have hLat : Measurable (fun z : (Space d×Space d)×(Realization d×Space d) => z.1.2) :=
    measurable_snd.comp measurable_fst
  have hLaw : ν₀.map (fun z => ((Q.adjoint (Y z),z.1.2),remainder Q (Y z))) = q.prod C :=
    actual_mixed_position_chart_law ρ H nw time hgrid g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  exact position_score_source_pullback ν₀ q C Q hY hLat hLaw hQ hv

end
end ColdStartV13.VisitActualPositionMarks
