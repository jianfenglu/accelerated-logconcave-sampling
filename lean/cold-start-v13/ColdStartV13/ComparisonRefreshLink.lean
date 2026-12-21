import ColdStartV13.ComparisonMomentStep
import ColdStartV13.TwoNoiseDissipation

/-! The independent physical update agrees exactly with the phase-space
law already used in the conditional heat/OU inequality. -/
namespace ColdStartV13.ComparisonRefreshLink

open MeasureTheory ProbabilityTheory
open ColdStartV13.ComparisonMomentStep ColdStartV13.TwoNoiseDissipation
open ColdStartV13.HeatConditionalDissipation

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem noisyPhase_eq_phaseAfter (μ : Measure E) [IsProbabilityMeasure μ] (κ : Kernel E E)
    [IsMarkovKernel κ] {b ξ : ℝ} (hb : 0 ≤ b) (hξ : 0 ≤ ξ) :
    noisyPhase ((μ ⊗ₘ κ).map Prod.swap) b ξ = phaseAfter μ κ (b^2) ξ := by
  let q := μ ⊗ₘ κ
  let g := stdGaussian E
  let A := (MeasurableEquiv.prodAssoc : ((E×E)×E)×E ≃ᵐ (E×E)×(E×E))
  let f := fun z : (E×E)×E => (z.1.2+b • z.2,z.1.1)
  let f₂ := fun z : (E×E)×E =>
    (z.1.1,(Real.sqrt (1+ξ))⁻¹ • (z.1.2+Real.sqrt ξ • z.2))
  have hF : Measurable f := by unfold f; fun_prop
  have hF₂ : Measurable f₂ := by unfold f₂; fun_prop
  have hPos : positionAfter μ κ (b^2) = (q.prod g).map f := by
    unfold positionAfter heatJoint
    rw [Real.sqrt_sq hb,Measure.map_map measurable_swap (by fun_prop)]
    rfl
  obtain ⟨_,hL⟩ := physicalNoises_lipschitz (E:=E) b ξ
  have hA : (((q.prod g).prod g).map A) = q.prod (g.prod g) :=
    Measure.prodAssoc_prod
  rw [phaseAfter_eq_noise μ κ _ _ hξ,hPos]
  change ((((q.map Prod.swap).prod (g.prod g))).map (physicalNoises b ξ)) =
    (((q.prod g).map f).prod g).map f₂
  have hM := Measure.map_prod_map (q.prod g) g hF (measurable_id (α:=E))
  have hS := Measure.map_prod_map q (g.prod g) (measurable_swap (α:=E) (β:=E))
    (measurable_id (α:=E×E))
  rw [Measure.map_id] at hM hS
  rw [hM,hS,← hA,Measure.map_map hL.continuous.measurable (measurable_swap.prodMap measurable_id),
    Measure.map_map (hL.continuous.measurable.comp (measurable_swap.prodMap measurable_id)) A.measurable,
    Measure.map_map hF₂ (hF.prodMap measurable_id)]
  rfl

end
end ColdStartV13.ComparisonRefreshLink
