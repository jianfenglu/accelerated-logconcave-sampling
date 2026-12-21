import ColdStartV13.VisitActualMixedGainTape
import ColdStartV13.VisitPositionSufficientChart

/-! Joint source law for the literal mixed retained/auxiliary/spare tape;
the latent position is preserved under the canonical observed-column chart. -/
namespace ColdStartV13.VisitActualPositionSourceLaw
open MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitController ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitSpareRead ColdStartV13.VisitSpareAttenuation
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
noncomputable section

set_option maxHeartbeats 1500000 in
theorem actual_mixed_position_chart_law {grid d : ℕ}
    (ρ : Measure (Space d×Space d)) [IsProbabilityMeasure ρ]
    (H nw time : ℕ) (hgrid : 1 ≤ grid) (g₁ g₂ : ℝ)
    (paths : Fin nw → List (Edge grid)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length → ℝ)
    (hζ₀ : ∀ i, 0 ≤ ζ i) (hζ₁ : ∀ i, ζ i ≤ 1)
    {p : ℝ} (hp : 10 ≤ p) :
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
    let O := fun z : (Space d×Space d)×(Realization d×Space d) =>
      readAndComplement Q (attenuateSample Q₁ (lift (basis j)) a (√(1-a^2)) z.1.1
        (taggedArray tags z.2.1,z.2.2))
    (ρ.prod ((baseMeasure d).prod G)).map
      (fun z => (((O z).1,z.1.2),(O z).2)) =
      ((ρ.prod G).map (fun z => (gainRead β (√(1-β^2)) z.1.1 z.2,z.1.2))).prod
        ((stdGaussian (ArraySpace (n+1) d)).map (remainder Q)) := by
  intro n tags η e β j a Q₁ Q G O
  let C := (stdGaussian (ArraySpace (n+1) d)).map (remainder Q)
  let W := fun z : (Space d×Space d)×Space d => (gainRead β (√(1-β^2)) z.1.1 z.2,z.1.2)
  let I := fun z : (Space d×Space d)×(Realization d×Space d) =>
    (((O z).1,z.1.2),(O z).2)
  have hO : Measurable O := by
    let f := fun z : Space d×(ArraySpace (n+1) d×Space d) =>
      readAndComplement Q (attenuateSample Q₁ (lift (basis j)) a (√(1-a^2)) z.1 z.2)
    have hf : Continuous f := by
      unfold f readAndComplement attenuateSample replaceProjection
      fun_prop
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
  have hI : Measurable I :=
    ((measurable_fst.comp hO).prodMk (measurable_snd.comp measurable_fst)).prodMk
      (measurable_snd.comp hO)
  have hW : Measurable W := by unfold W gainRead; fun_prop
  change (ρ.prod ((baseMeasure d).prod G)).map I = ((ρ.prod G).map W).prod C
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hI]
  rw [lintegral_prod _ hf.aemeasurable]
  have hfR : Measurable (fun z : Space d×Space d => ∫⁻ c, f (z,c) ∂C) :=
    hf.lintegral_prod_right'
  rw [lintegral_map hfR hW]
  change (∫⁻ z, (f ∘ I) z ∂ρ.prod ((baseMeasure d).prod G)) =
    ∫⁻ z, ((fun x => ∫⁻ c, f (x,c) ∂C) ∘ W) z ∂ρ.prod G
  rw [lintegral_prod _ (hf.comp hI).aemeasurable,
    lintegral_prod _ (hfR.comp hW).aemeasurable]
  apply lintegral_congr
  intro x
  let F := fun z : Space d×ArraySpace (n+1) d => f ((z.1,x.2),z.2)
  have hF : Measurable F :=
    hf.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hOx : Measurable (fun z : Realization d×Space d => O (x,z)) :=
    hO.comp (measurable_const.prodMk measurable_id)
  have hx := (actual_mixed_reduced_gain_law  H nw time hgrid g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp x.1).2.2
  change ((baseMeasure d).prod G).map (fun z => O (x,z)) =
    (G.map (gainRead β (√(1-β^2)) x.1)).prod C at hx
  change (∫⁻ z, F (O (x,z)) ∂((baseMeasure d).prod G)) =
    ∫⁻ y, ∫⁻ c, f (W (x,y),c) ∂C ∂G
  rw [← lintegral_map hF hOx,hx,lintegral_prod _ hF.aemeasurable,
    lintegral_map hF.lintegral_prod_right' (by unfold gainRead; fun_prop)]

open ColdStartV13.VisitPositionSufficientChart in
/-- Full-precision source: the sufficient chart reads the actual momentum
and independently preserves the standard residual array, jointly in the
latent position. -/
theorem actual_mixed_full_position_chart_law {grid d : ℕ}
    (ρ : Measure (Space d×Space d)) [IsProbabilityMeasure ρ]
    (H nw time : ℕ) (hgrid : 1 ≤ grid) (g₁ g₂ : ℝ)
    (paths : Fin nw → List (Edge grid)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length → ℝ)
    (hζ₀ : ∀ i, 0 ≤ ζ i) (hζ₁ : ∀ i, ζ i ≤ 1) :
    let n := (paddedRows grid H nw g₁ g₂).length
    let tags := actualMixedTags H time g₁ g₂ paths
    let e := spareCompletion (reduced (paddedCoeff grid H nw g₁ g₂) ζ)
    let Q := lift (d:=d) e
    let O := fun z : (Space d×Space d)×Realization d =>
      readAndComplement Q (replaceProjection Q z.1.1 (taggedArray tags z.2))
    (ρ.prod (baseMeasure d)).map (fun z => (((O z).1,z.1.2),(O z).2)) =
      ρ.prod ((stdGaussian (ArraySpace (n+1) d)).map (remainder Q)) := by
  intro n tags e Q O
  have hmass := paddedCoeff_mass grid H nw hgrid g₁ g₂
  have hIso := reduced_complement_complete (d:=d) (paddedCoeff grid H nw g₁ g₂) ζ
      hmass hζ₀ hζ₁
  let φ := fun z : (Space d×Space d)×ArraySpace (n+1) d =>
    ((Q.adjoint (replaceProjection Q z.1.1 z.2),z.1.2),remainder Q (replaceProjection Q z.1.1 z.2))
  let R := Prod.map (id : Space d×Space d → Space d×Space d) (taggedArray (d:=d) tags)
  have hφ : Measurable φ := by unfold φ replaceProjection; fun_prop
  have ht : Function.Injective tags := actualMixedTags_injective H time g₁ g₂ paths hpaths
  have hTag := taggedArray_measurable (d:=d) tags
  have hR : Measurable R := measurable_id.prodMap hTag
  change (ρ.prod (baseMeasure d)).map (φ ∘ R) = _
  rw [← Measure.map_map hφ hR]
  change ((ρ.prod (baseMeasure d)).map (Prod.map id (taggedArray (d:=d) tags))).map φ = _
  rw [← Measure.map_prod_map ρ (baseMeasure d) measurable_id hTag,
    Measure.map_id,(taggedArray_standard (d:=d) tags ht).map_eq]
  exact chart_replacement_law ρ Q hIso


end
end ColdStartV13.VisitActualPositionSourceLaw
