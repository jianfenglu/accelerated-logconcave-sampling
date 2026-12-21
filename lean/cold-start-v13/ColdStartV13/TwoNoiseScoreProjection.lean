import ColdStartV13.OUMarkov
import ColdStartV13.OUProjection
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Actual joint projection of the (relative) Gaussian regression score. -/
namespace ColdStartV13.TwoNoiseScoreProjection
open MeasureTheory ProbabilityTheory Filter
open ColdStartV13.OUMarkov ColdStartV13.OUProjection
open scoped ENNReal ProbabilityTheory MeasureTheory
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "Ω₀" => (E×E)×E
local notation "Ω" => Ω₀×E

/-- From unnoised (position,momentum) and a fresh position noise,
form the intermediate true phase-space observation. -/
def earlyPhase (v : ℝ) (z : Ω₀) : E×E :=
  (z.1.1+Real.sqrt v • z.2,z.1.2)

/-- The observable refresh, with independent standard Gaussian noise. -/
def latePhase (ξ : ℝ) (z : (E×E)×E) : E×E :=
  (z.1.1,(Real.sqrt (1+ξ))⁻¹ • (z.1.2+Real.sqrt ξ • z.2))

/-- Conditional-expectation representation of a relative position score
uses minus the true first Gaussian perturbation divided by its scale,
minus the reference score at the intermediate position. -/
def rawRelativeScore (v : ℝ) (refScore : E→E) (z : Ω₀) : E :=
  -(Real.sqrt v)⁻¹ • z.2 - refScore (earlyPhase v z).1

private theorem earlyPhase_measurable (v : ℝ) : Measurable (earlyPhase (E:=E) v) := by
  have hc : Continuous (earlyPhase (E:=E) v) := by unfold earlyPhase; fun_prop
  exact hc.measurable

private theorem latePhase_measurable (ξ : ℝ) : Measurable (latePhase (E:=E) ξ) := by
  have hc : Continuous (latePhase (E:=E) ξ) := by unfold latePhase; fun_prop
  exact hc.measurable

/-- The canonical Gaussian regression score after both actual observations
is the projection of the regression score after the first. The retained
position is literally the first coordinate of both observations. -/
theorem twoNoise_mark_projection (ρ : Measure (E×E)) [IsProbabilityMeasure ρ]
    (v ξ : ℝ) (s : E→E)
    (hS : Integrable (rawRelativeScore v s) (ρ.prod (stdGaussian E))) :
    let μ := (ρ.prod (stdGaussian E)).prod (stdGaussian E)
    let m := (inferInstance : MeasurableSpace (E×E)).comap (earlyPhase v ∘ Prod.fst)
    let m' := (inferInstance : MeasurableSpace (E×E)).comap
      (fun z : Ω => latePhase ξ (earlyPhase v z.1,z.2))
    μ[μ[rawRelativeScore v s ∘ Prod.fst | m] | m'] =ᵐ[μ]
      μ[rawRelativeScore v s ∘ Prod.fst | m'] := by
  dsimp only
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 : Measurable (earlyPhase (E:=E) v ∘ (Prod.fst : Ω → Ω₀)) :=
    (earlyPhase_measurable v).comp measurable_fst
  have h2 : Measurable (fun z : Ω => latePhase ξ (earlyPhase v z.1,z.2)) :=
    (latePhase_measurable ξ).comp (h1.prodMk measurable_snd)
  have hm := markov_sufficiency_prod (μ:=ρ.prod (stdGaussian E)) (ν:=stdGaussian E)
    (earlyPhase_measurable v) (latePhase_measurable ξ) hS
  exact (condExp_congr_ae hm.symm).trans
    (condExp_condExp_of_le le_sup_right (sup_le h1.comap_le h2.comap_le))

/-- The actual two-noise regression scores obey the L² projection bound. -/
theorem twoNoise_mark_fisher_le (ρ : Measure (E×E)) [IsProbabilityMeasure ρ]
    (v ξ : ℝ) (s : E→E)
    (hS : MemLp (rawRelativeScore v s) 2 (ρ.prod (stdGaussian E))) :
    let μ := (ρ.prod (stdGaussian E)).prod (stdGaussian E)
    let m := (inferInstance : MeasurableSpace (E×E)).comap (earlyPhase v ∘ Prod.fst)
    let m' := (inferInstance : MeasurableSpace (E×E)).comap
      (fun z : Ω => latePhase ξ (earlyPhase v z.1,z.2))
    (∫ z, ‖μ[rawRelativeScore v s ∘ Prod.fst | m'] z‖^2 ∂μ) ≤
      ∫ z, ‖μ[rawRelativeScore v s ∘ Prod.fst | m] z‖^2 ∂μ := by
  dsimp only
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let μ := (ρ.prod (stdGaussian E)).prod (stdGaussian E)
  have h1 : Measurable (earlyPhase (E:=E) v ∘ (Prod.fst : Ω → Ω₀)) :=
    (earlyPhase_measurable v).comp measurable_fst
  have h2 : Measurable (fun z : Ω => latePhase ξ (earlyPhase v z.1,z.2)) :=
    (latePhase_measurable ξ).comp (h1.prodMk measurable_snd)
  have hL : MemLp (rawRelativeScore v s ∘ Prod.fst) 2 μ :=
    hS.comp_fst (stdGaussian E)
  have hp := twoNoise_mark_projection ρ v ξ s (hS.integrable (by norm_num))
  have hID := integral_sq_norm_sub_condExp h2.comap_le (memLp_condExp h1.comap_le hL)
  have hN : 0 ≤ ∫ z, ‖μ[rawRelativeScore v s ∘ Prod.fst |
      (inferInstance : MeasurableSpace (E×E)).comap (earlyPhase v ∘ Prod.fst)] z -
    μ[μ[rawRelativeScore v s ∘ Prod.fst |
      (inferInstance : MeasurableSpace (E×E)).comap (earlyPhase v ∘ Prod.fst)] |
      (inferInstance : MeasurableSpace (E×E)).comap (fun z : Ω => latePhase ξ (earlyPhase v z.1,z.2))] z‖^2 ∂μ :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hC := integral_congr_ae (hp.mono (fun _ h => congrArg (fun x : E => ‖x‖^2) h))
  rw [hID,hC] at hN
  exact sub_nonneg.mp hN

end
end ColdStartV13.TwoNoiseScoreProjection
