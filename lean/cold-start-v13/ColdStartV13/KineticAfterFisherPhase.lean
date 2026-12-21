import ColdStartV13.V13HeatRule
import ColdStartV13.ComparisonMomentStep

/-! Render the post-refresh Fisher energy on the source phase, not on a
different auxiliary realization. -/
namespace ColdStartV13.KineticAfterFisherPhase
open MeasureTheory ProbabilityTheory
open ColdStartV13.V13HeatRule ColdStartV13.TwoNoiseScoreProjection ColdStartV13.TwoNoiseScoreLaws
open ColdStartV13.RetainedHeatNoiseScore ColdStartV13.HeatNoiseScore
open ColdStartV13.ComparisonMomentStep
open scoped MeasureTheory ProbabilityTheory
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

local notation "Γ" => stdGaussian E

/-- The conditional density score of the physical output position
given its refreshed momentum, relative to the same heat reference. -/
def actualAfterScore (ρ : Measure (E×E)) [IsProbabilityMeasure ρ]
    (b ξ : ℝ) (q : Measure E) (z : E×E) : E :=
  let p := (ρ.prod Γ).map (preheatLate ξ)
  let : IsFiniteMeasure p := Measure.isFiniteMeasure_map _ _
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  logDensityScore (p.condKernel z.2) (b^2) z.1-logDensityScore q (b^2) z.1

theorem afterPositionEnergy_eq_physical_score_integral (ρ : Measure (E×E)) [IsProbabilityMeasure ρ]
    {b : ℝ} (hb : 0 < b) (ξ : ℝ) (q : Measure E) [IsProbabilityMeasure q] :
    afterPositionEnergy ρ (b^2) ξ q =
      ∫ z : E×E, ‖actualAfterScore ρ b ξ q z‖^2 ∂(noisyPhase ρ b ξ) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let p := (ρ.prod Γ).map (preheatLate ξ)
  let : IsFiniteMeasure p := Measure.isFiniteMeasure_map _ _
  let μ := (ρ.prod Γ).prod Γ
  let Y := fun z : ((E×E)×E)×E => latePhase ξ (earlyPhase (b^2) z.1,z.2)
  have hY : Measurable Y := by unfold Y earlyPhase latePhase; fun_prop
  let A := (MeasurableEquiv.prodAssoc : ((E×E)×E)×E ≃ᵐ (E×E)×(E×E))
  have hA : μ.map A = ρ.prod ((Γ).prod Γ) := Measure.prodAssoc_prod
  obtain ⟨_,hP⟩ := physicalNoises_lipschitz (E:=E) b ξ
  have hYeq : Y = physicalNoises b ξ ∘ A := by
    funext z
    change ((z.1.1.1 + Real.sqrt (b^2) • z.1.2),
      (Real.sqrt (1+ξ))⁻¹ • (z.1.1.2+Real.sqrt ξ • z.2)) =
      (z.1.1.1+b • z.1.2,(Real.sqrt (1+ξ))⁻¹ • (z.1.1.2+Real.sqrt ξ • z.2))
    rw [Real.sqrt_sq hb.le]
  have hLaw : μ.map Y = noisyPhase ρ b ξ := by
    rw [hYeq,← Measure.map_map hP.continuous.measurable A.measurable,hA]
    rfl
  have hv : 0 < b^2 := sq_pos_of_pos hb
  have hS₁ : StronglyMeasurable (fun z : E×E => logDensityScore (p.condKernel z.2) (b^2) z.1) :=
    (measurable_conditional_logScore p.condKernel hv).comp_measurable measurable_swap
  have hS₂ : StronglyMeasurable (fun z : E×E => logDensityScore q (b^2) z.1) :=
    (measurable_conditional_logScore (Kernel.const Unit q) hv).comp_measurable
      (measurable_const.prodMk measurable_fst : Measurable (fun z : E×E => ((),z.1)))
  have hF : StronglyMeasurable (fun z => ‖actualAfterScore ρ b ξ q z‖^2) :=
    (hS₁.sub hS₂).norm.pow 2
  have hm := integral_map (hY.aemeasurable (μ:=μ)) hF.aestronglyMeasurable
  rw [hLaw] at hm
  exact hm.symm

end
end ColdStartV13.KineticAfterFisherPhase

#print axioms ColdStartV13.KineticAfterFisherPhase.afterPositionEnergy_eq_physical_score_integral
