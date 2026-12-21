import ColdStartV13.VisitRankOneGaussian
import Mathlib.Probability.Kernel.Composition.WithDensity

/-! Replacing the standard retained projection by its actual observed
law has exactly the source likelihood on the unrotated array.
The density is carried by the readout; the residual is genuinely
Gaussian and independent, and is not collapsed on a fictitious slice. -/
namespace ColdStartV13.WarmArrayLikelihood
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitRankOneGaussian
open scoped ENNReal

noncomputable section
variable {H E F : Type*} [MeasurableSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

private theorem map_weighted_pullback {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) {f : A→B} (hf : Measurable f) {d : B→ℝ≥0∞} (hd : Measurable d) :
    (μ.withDensity (d∘f)).map f = (μ.map f).withDensity d := by
  ext s hs
  rw [Measure.map_apply hf hs,withDensity_apply _ (hf hs),withDensity_apply _ hs]
  exact (setLIntegral_map hs hd hf).symm

theorem replaceProjection_stdLaw (J : F→L[ℝ]E)
    (hJ : J.adjoint.comp J = ContinuousLinearMap.id ℝ F) :
    ((stdGaussian F).prod (stdGaussian E)).map (fun pr : F×E => replaceProjection J pr.1 pr.2) =
      stdGaussian E := by
  let R := remainder J
  let Γ := stdGaussian E
  let Y := fun pr : F×E => pr.2+J pr.1
  have hY : Measurable Y := by unfold Y; fun_prop
  have hpair := projection_joint_splits J hJ
  have hh := congrArg (fun μ : Measure (F×E) => μ.map Prod.snd) hpair
  rw [Measure.map_map measurable_snd (by fun_prop), Measure.map_map measurable_snd (by fun_prop)] at hh
  change Γ.map id = (((stdGaussian F).prod (Γ.map R))).map Y at hh
  rw [Measure.map_id] at hh
  change _ = Γ
  rw [hh]
  have hProd : ((stdGaussian F).prod (Γ.map R)) = ((stdGaussian F).prod Γ).map (Prod.map id R) := by
    simpa only [Measure.map_id] using
      (Measure.map_prod_map (stdGaussian F) Γ measurable_id R.continuous.measurable)
  rw [hProd,Measure.map_map hY (measurable_id.prodMap R.continuous.measurable)]
  congr 1
  exact funext (fun p => replaceProjection_split J p.1 p.2)

set_option maxHeartbeats 1600000 in
theorem actual_array_likelihood (σ : Measure H) [SFinite σ]
    (J : F→L[ℝ]E) (hJ : J.adjoint.comp J = ContinuousLinearMap.id ℝ F)
    {d : H×F→ℝ≥0∞} (hd : Measurable d) :
    ((((σ.prod (stdGaussian F)).withDensity d).prod (stdGaussian E))).map
      (fun u : (H×F)×E => (u.1.1,replaceProjection J u.1.2 u.2)) =
      (σ.prod (stdGaussian E)).withDensity (fun u => d (u.1,J.adjoint u.2)) := by
  let Γ := stdGaussian E
  let γ := stdGaussian F
  let f := fun u : (H×F)×E => (u.1.1,replaceProjection J u.1.2 u.2)
  let g := fun p : F×E => replaceProjection J p.1 p.2
  let d' := fun u : H×E => d (u.1,J.adjoint u.2)
  have hg : Measurable g := by unfold g replaceProjection; fun_prop
  have hf : Measurable f := measurable_fst.fst.prodMk (hg.comp (measurable_fst.snd.prodMk measurable_snd))
  have hd' : Measurable d' := hd.comp (measurable_fst.prodMk (J.adjoint.continuous.measurable.comp measurable_snd))
  have hD : d' ∘ f = d ∘ Prod.fst := by
    funext u
    change d (u.1.1,J.adjoint (replaceProjection J u.1.2 u.2)) = d u.1
    rw [read_replacement J hJ]
  change ((((σ.prod γ).withDensity d).prod Γ).map f) = (σ.prod Γ).withDensity d'
  rw [prod_withDensity_left hd]
  change ((((σ.prod γ).prod Γ).withDensity (d ∘ Prod.fst)).map f) = _
  rw [← hD, map_weighted_pullback _ hf hd']
  congr 1
  have he : f = Prod.map id g ∘ (MeasurableEquiv.prodAssoc : (H×F)×E ≃ᵐ H×(F×E)) := rfl
  rw [he,← Measure.map_map (measurable_id.prodMap hg) MeasurableEquiv.prodAssoc.measurable,
    Measure.prodAssoc_prod,← Measure.map_prod_map σ (γ.prod Γ) measurable_id hg,
    Measure.map_id,replaceProjection_stdLaw J hJ]

end
end ColdStartV13.WarmArrayLikelihood
