import ColdStartV13.VisitMeanForceCostObservable
import ColdStartV13.VisitMeanForcePositiveSurvival
import ColdStartV13.VisitImpulseLocalClockOmegaJoint

/-! Average the two explicit gain-action charges over actual
history, bracket precision and the original Ω survival measure. -/
namespace ColdStartV13.VisitMeanForceSurvivalBudget
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitLengthDensity ColdStartV13.ClockSurvivalTablePrice
open ColdStartV13.VisitMeanForceCostObservable
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "A" => ℝ×(X×ℝ)

def pressureT (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) (Ipos : ℝ≥0∞) : ℝ≥0∞ :=
  C.maximum step Λ+Ipos+ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*Data.excess Λ ν+
    ENNReal.ofReal (Precision.ε₀ C.A C.k)^2

theorem score (C : Data d) (step : ℕ) (ζ : Reduction C.p C.H) (Λ : Measure (X×X))
    [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X)) ≠ ⊤) :
    (∫⁻s,∫⁻z,scoreAt C ζ Λ (s,z) ∂phase C Λ ∂survivalMeasure d step) ≤
      ENNReal.ofReal (3*VisitCoefficientPrecisionCeiling.cap C)*Data.excess Λ ν := by
  let : IsProbabilityMeasure (bracketMeasure (C.L:ℝ)) :=
    VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  have hm : Measurable (scoreAt C ζ Λ) := VisitMeanForceCostObservable.score C ζ Λ
  let B := ENNReal.ofReal (3*VisitCoefficientPrecisionCeiling.cap C)*Data.excess Λ ν
  calc
    _ ≤ ∫⁻_ : ℝ,B ∂survivalMeasure d step := by
      apply lintegral_mono_ae
      filter_upwards [VisitImpulseLocalClockOmegaJoint.support_length C step] with s hs
      have hSlice : Measurable (fun z : X×ℝ=>scoreAt C ζ Λ (s,z)) :=
        hm.comp (measurable_const.prodMk measurable_id)
      rw [phase,lintegral_prod _ hSlice.aemeasurable]
      simp only [scoreAt,clip_eq hs]
      exact VisitMeanForceScoreBudget.phase C ζ Λ ν hKL hs
    _ ≤ _ := by
      rw [lintegral_const]
      exact (mul_le_mul' le_rfl (survivalMeasure_mass_le_one d step)).trans_eq (mul_one _)

theorem table (C : Data d) (step : ℕ) (u : C.ClockChoice) (ζ : Reduction C.p C.H)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X)) ≠ ⊤) (Ipos : ℝ≥0∞) :
    (∫⁻s,∫⁻z,tableAt C u ζ Λ (s,z) ∂phase C Λ ∂survivalMeasure d step) ≤
      Data.pricePolynomial C.q⁻¹*pressureT C step Λ ν Ipos := by
  let : IsProbabilityMeasure (bracketMeasure (C.L:ℝ)) :=
    VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  have ht : (0:ℝ) ∈ Icc 0 (1/2) := by norm_num
  have hm : Measurable (tableAt C u ζ Λ) := VisitMeanForceCostObservable.table C ht u ζ Λ
  calc
    _ ≤ ∫⁻s,∑ j : Discrete C.p C.H, C.bank ht u Λ ζ (some j) s ∂survivalMeasure d step := by
      apply lintegral_mono_ae
      filter_upwards [VisitImpulseLocalClockOmegaJoint.support_length C step] with s hs
      have hSlice : Measurable (fun z : X×ℝ=>tableAt C u ζ Λ (s,z)) :=
        hm.comp (measurable_const.prodMk measurable_id)
      rw [phase,lintegral_prod _ hSlice.aemeasurable]
      simp only [tableAt,clip_eq hs]
      exact VisitMeanForceTableSliceBudget.actual C ht u ζ Λ hs
    _ ≤ _ := by
      simpa only [pressureT,zero_pow (by decide : (2:ℕ)≠0),ENNReal.ofReal_zero,mul_zero,zero_mul,add_zero] using
        C.eq_table_price step ht u Λ ν hKL ζ Ipos

end
end ColdStartV13.VisitMeanForceSurvivalBudget
#print axioms ColdStartV13.VisitMeanForceSurvivalBudget.score
#print axioms ColdStartV13.VisitMeanForceSurvivalBudget.table
