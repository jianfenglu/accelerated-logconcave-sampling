import ColdStartV13.VisitGainTimeInitialGramDiscrete
import ColdStartV13.VisitGainTimeInitialGramTail
import ColdStartV13.VisitMeanForceSurvivalBudget
import ColdStartV13.VisitImpulseLocalAvTail

/-! Sampled-length initial Gram estimate. The original survival bill
pays the body; the probability tail uses only the genuine coarse
score cap and exact dyadic calibration. The upper envelope is
measurable without postulating a separate optimum or unrelated law. -/
namespace ColdStartV13.VisitGainTimeInitialGramAv
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitLengthDensity (hi law)
open ColdStartV13.VisitLengthEnds (cutoffConstant)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitInitialLengthAvPrimitive (length_support)
open ColdStartV13.VisitMeanForceSurvivalBudget (tableAt phase)
open ColdStartV13.VisitMeanForceCostObservable (clip_eq)
open ColdStartV13.VisitGainTimeInitialGramCoarse (cost)
open ColdStartV13.VisitCoefficientOmegaPrice (bill)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem actual (C : Data d) (step : ℕ) (u : C.ClockChoice) (ζ : Reduction C.p C.H)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞) :
    (∫⁻ s,∫⁻ x,∫⁻ p,cost C ζ (Λ.condKernel x) x s (max 10 p) ∂bracketMeasure C.L
      ∂Λ.fst ∂law d step)≤
      ENNReal.ofReal (cutoffConstant C.L)*bill C step Λ ν Ipos+
      ENNReal.ofReal (hi*5529600*Real.exp 1)*ENNReal.ofReal C.a*
        (ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*Data.excess Λ ν+
          ENNReal.ofReal (Precision.ε₀ C.A C.k)^2) := by
  let : IsProbabilityMeasure (bracketMeasure (C.L:ℝ)) :=
    VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  let : IsProbabilityMeasure (phase C Λ) := by unfold phase; infer_instance
  let K := Data.excess Λ ν
  let D := ENNReal.ofReal (VisitGainTimeInitialGramTail.coefficient C)*K
  let F := fun s=>∫⁻ x,∫⁻ p,cost C ζ (Λ.condKernel x) x s (max 10 p)
    ∂bracketMeasure C.L ∂Λ.fst
  let G := fun s=>∫⁻ q,tableAt C u ζ Λ (s,q) ∂phase C Λ
  let Q := fun s=>min (G s) D
  have h0 : (0:ℝ)∈Icc (0:ℝ) (1/2) := by norm_num
  have hM : Measurable (tableAt C u ζ Λ) := VisitMeanForceCostObservable.table C h0 u ζ Λ
  have hG : Measurable G := hM.lintegral_prod_right'
  have hQ : Measurable Q := hG.min measurable_const
  have hD (s : ℝ) (hs : s∈Icc (0:ℝ) (1/16)) : F s≤D := by
    have hD₀ : 0≤VisitGainTimeInitialGramCoarse.coefficient C := by
      unfold VisitGainTimeInitialGramCoarse.coefficient
      have := C.pars.1.le
      positivity
    have he : D =
        (ENNReal.ofReal (VisitGainTimeInitialGramCoarse.coefficient C)*
          ENNReal.ofReal (3*VisitCoefficientPrecisionCeiling.cap C))*K := by
      unfold D VisitGainTimeInitialGramTail.coefficient VisitGainTimeInitialGramCoarse.coefficient K
      change 0≤21*C.q⁻¹^2*C.a at hD₀
      rw [ENNReal.ofReal_mul hD₀]
    rw [he]
    exact VisitGainTimeInitialGramCoarse.phase C ζ Λ ν hKL hs
  have hFG (s : ℝ) (hs : s∈Icc (0:ℝ) (1/16)) : F s≤G s := by
    have hSlice : Measurable (fun z : X×ℝ=>tableAt C u ζ Λ (s,z)) :=
      hM.comp (measurable_const.prodMk measurable_id)
    unfold G phase
    rw [lintegral_prod _ hSlice.aemeasurable]
    apply lintegral_mono
    intro x
    apply lintegral_mono
    intro p
    change cost C ζ (Λ.condKernel x) x s (max 10 p)≤_
    simpa only [tableAt,clip_eq hs] using VisitGainTimeInitialGramDiscrete.actual C h0 u
      (Λ.condKernel x) x ζ hs (le_max_left 10 p)
  have hFQ : ∀ᵐ s ∂law d step,F s≤Q s := by
    filter_upwards [length_support d step] with s hs
    exact le_min (hFG s hs) (hD s hs)
  have hΩ : (∫⁻ s,Q s ∂survivalMeasure d step)≤bill C step Λ ν Ipos :=
    (lintegral_mono (fun s=>min_le_left (G s) D)).trans
      (VisitMeanForceSurvivalBudget.table C step u ζ Λ ν hKL Ipos)
  have hL : 0≤(C.L:ℝ) := Nat.cast_nonneg _
  have hTail := VisitImpulseLocalAvTail.actual d step hL Q hQ D
    (Filter.Eventually.of_forall (fun s=>min_le_right (G s) D))
  have hAbs := VisitGainTimeInitialGramTail.actual C K (show K≠⊤ from ENNReal.ofReal_ne_top)
  exact (lintegral_mono_ae hFQ).trans (hTail.trans (add_le_add (mul_le_mul' le_rfl hΩ) hAbs))

#print axioms actual
end
end ColdStartV13.VisitGainTimeInitialGramAv

