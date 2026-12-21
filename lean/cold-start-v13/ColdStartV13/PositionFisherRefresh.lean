import ColdStartV13.TwoNoiseScoreLaws

/-! Actual phase-space relative position Fisher decreases under momentum refresh. -/
namespace ColdStartV13.PositionFisherRefresh
open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open ColdStartV13.TwoNoiseScoreProjection ColdStartV13.TwoNoiseScoreLaws
open ColdStartV13.HeatNoiseScore
open scoped ENNReal ProbabilityTheory MeasureTheory
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local notation "Γ" => stdGaussian E
local notation "Ω₀" => (E×E)×E
local notation "Ω" => Ω₀×E

def referenceScore (q : Measure E) (v : ℝ) := logDensityScore q v

omit [BorelSpace E] in
/-- An actual relative score is obtained by subtracting the reference score
at the common observed position. The second observation retains that
coordinate, so its conditional expectation is itself. -/
private theorem relative_of_absolute (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Y : Ω→E×E} (hY : Measurable Y) {A R : Ω→E} {s : E→E}
    (hS : StronglyMeasurable s) (hA : Integrable A μ)
    (hR : Integrable (fun z => s (Y z).1) μ)
    (hCe : μ[A | (inferInstance : MeasurableSpace (E×E)).comap Y] =ᵐ[μ] R) :
    μ[fun z => A z-s (Y z).1 | (inferInstance : MeasurableSpace (E×E)).comap Y] =ᵐ[μ]
      fun z => R z-s (Y z).1 := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let r := fun z : Ω => s (Y z).1
  have hr : StronglyMeasurable[(inferInstance : MeasurableSpace (E×E)).comap Y] r :=
    (hS.comp_measurable measurable_fst).comp_measurable
      (measurable_iff_comap_le.mpr le_rfl :
        @Measurable _ _ ((inferInstance : MeasurableSpace (E×E)).comap Y) _ Y)
  have he := condExp_of_stronglyMeasurable hY.comap_le hr hR
  have hh := condExp_sub hA hR ((inferInstance : MeasurableSpace (E×E)).comap Y)
  rw [he] at hh
  exact hh.trans (hCe.sub (ae_eq_refl _))

/-- On the two actual noise realizations, the squared relative position
score after momentum OU is no larger than that before it. The first moment
and actual L² regression mark are the only integrability conditions. The
two scores are genuine spatial derivatives of the smoothed conditional
densities, not chosen representatives satisfying a projected-score axiomatization. -/
theorem position_fisher_refresh_le (ρ : Measure (E×E)) [IsProbabilityMeasure ρ]
    (hX : Integrable (Prod.fst : E×E→E) ρ) (ξ : ℝ) {v : ℝ} (hv : 0 < v)
    {s : E→E} (hS : StronglyMeasurable s)
    (hL : MemLp (rawRelativeScore v s) 2 (ρ.prod Γ)) :
    let u := ρ.map Prod.swap
    let p := (ρ.prod Γ).map (preheatLate ξ)
    let : IsProbabilityMeasure u := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
    let : IsProbabilityMeasure p := (Measure.isProbabilityMeasure_map_iff (by
      have h : Continuous (preheatLate (E:=E) ξ) := by unfold preheatLate latePhase; fun_prop
      exact h.measurable.aemeasurable)).2 inferInstance
    let : CompleteSpace E := FiniteDimensional.complete ℝ E
    let μ := (ρ.prod Γ).prod Γ
    (∫ z : Ω, ‖logDensityScore (p.condKernel ((latePhase ξ (earlyPhase v z.1,z.2)).2)) v
        (earlyPhase v z.1).1-s (earlyPhase v z.1).1‖^2 ∂μ) ≤
      ∫ z : Ω, ‖logDensityScore (u.condKernel z.1.1.2) v
        (earlyPhase v z.1).1-s (earlyPhase v z.1).1‖^2 ∂μ := by
  dsimp only
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let μ := (ρ.prod Γ).prod Γ
  let Y := earlyPhase v ∘ (Prod.fst : Ω→Ω₀)
  let Y' := fun z : Ω => latePhase ξ (earlyPhase v z.1,z.2)
  have hYc : Continuous Y := by unfold Y earlyPhase; fun_prop
  have hYc' : Continuous Y' := by unfold Y' earlyPhase latePhase; fun_prop
  have hY := hYc.measurable
  have hY' := hYc'.measurable
  let u := ρ.map Prod.swap
  let p := (ρ.prod Γ).map (preheatLate ξ)
  let : IsProbabilityMeasure u := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure p := (Measure.isProbabilityMeasure_map_iff (by
    have h : Continuous (preheatLate (E:=E) ξ) := by unfold preheatLate latePhase; fun_prop
    exact h.measurable.aemeasurable)).2 inferInstance
  let A := fun z : Ω => -(Real.sqrt v)⁻¹ • z.1.2
  have hG : Integrable (fun z : E => -(Real.sqrt v)⁻¹ • z) Γ :=
    (show Integrable (id : E→E) Γ from IsGaussian.integrable_id).smul _
  have hA : Integrable A μ := (hG.comp_snd ρ).comp_fst Γ
  have hLμ : MemLp (rawRelativeScore v s ∘ Prod.fst) 2 μ := hL.comp_fst Γ
  have hRs : Integrable (fun z => s (Y z).1) μ := by
    have ht := hA.sub (hLμ.integrable (by norm_num))
    convert ht using 1
    funext z
    change s (Y z).1 = A z - (A z-s (Y z).1)
    abel
  have hRs' : Integrable (fun z => s (Y' z).1) μ := hRs
  have he := relative_of_absolute μ hY hS hA hRs (early_absolute_score ρ hX hv)
  have hl := relative_of_absolute μ hY' hS hA hRs' (late_absolute_score ρ hX ξ hv)
  have hproj := twoNoise_mark_fisher_le ρ v ξ s hL
  have hE : (∫ z, ‖μ[rawRelativeScore v s ∘ Prod.fst |
      (inferInstance : MeasurableSpace (E×E)).comap Y] z‖^2 ∂μ) =
      ∫ z, ‖logDensityScore (u.condKernel z.1.1.2) v (earlyPhase v z.1).1-s (earlyPhase v z.1).1‖^2 ∂μ :=
    integral_congr_ae (he.mono (fun _ h => congrArg (fun x : E => ‖x‖^2) h))
  have hL' : (∫ z, ‖μ[rawRelativeScore v s ∘ Prod.fst |
      (inferInstance : MeasurableSpace (E×E)).comap Y'] z‖^2 ∂μ) =
      ∫ z, ‖logDensityScore (p.condKernel ((Y' z).2)) v (earlyPhase v z.1).1-s (earlyPhase v z.1).1‖^2 ∂μ :=
    integral_congr_ae (hl.mono (fun _ h => congrArg (fun x : E => ‖x‖^2) h))
  rw [← hL',← hE]
  exact hproj

end
end ColdStartV13.PositionFisherRefresh
