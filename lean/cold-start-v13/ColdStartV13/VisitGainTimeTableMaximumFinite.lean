import ColdStartV13.VisitGainTimePathBracketFinite
import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.VisitCoefficientPrecisionCeiling

/-! The true selected table supremum is finite on the finite-KL
original phase, even when t, clock choice, and reductions range over
their full continuous domains. -/
namespace ColdStartV13.VisitGainTimeTableMaximumFinite
open Set Filter Finset MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockSurvivalTablePrice
open ColdStartV13.VisitProjectionWeights ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.VisitPrecisionAverage ColdStartV13.OuterTableColumns
open ColdStartV13.VisitGainTimePathBracketFinite (phase_bracket)
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def timeCap (C : Data d) : ℝ :=
  1+∑ j : Discrete C.p C.H,(ClockScheduledTableAddresses.time C.p C.H j)^2

theorem row (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (ζ : Reduction C.p C.H) (j : C.Idx) (s : ℝ) :
    C.Z ht u Λ ζ j s≤ENNReal.ofReal (5*C.a*VisitCoefficientPrecisionCeiling.cap C)*Data.excess Λ ν := by
  have hB : ∀ᵐ p ∂bracketMeasure C.L,max 10 p≤VisitCoefficientPrecisionCeiling.cap C := by
    filter_upwards [VisitCoefficientPrecisionCeiling.bracket C] with p hp
    linarith
  have hA (x : X) (i : Fin (C.w t u j).size) :
      Measurable (fun y=>C.obs t u j x y i) :=
    (render_continuous C.frame (reads C.p C.H d) C.p1 _).measurable.comp
      (measurable_const.prodMk measurable_id)
  exact phase_bracket Λ ν hKL (embedding C.p C.H ζ) (embedding_unit C.p1 _ ζ)
    (amplitude_bound (norm_sq_bounds C.p1 C.H ζ).2 s) C.hk C.pars.1 C.hU C.hsc C.hlip C.x₀ C.hmode
    (C.w t u j).d (C.gain ht u j) (C.obs t u j) hA C.L C.pars.2.2 _ hB

theorem maximum (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) :
    C.maximum step Λ≤ENNReal.ofReal (timeCap C)*
      (ENNReal.ofReal (5*C.a*VisitCoefficientPrecisionCeiling.cap C)*Data.excess Λ ν) := by
  let P := ENNReal.ofReal (5*C.a*VisitCoefficientPrecisionCeiling.cap C)*Data.excess Λ ν
  unfold Data.maximum Data.localMaximum
  refine iSup_le (fun t=>iSup_le (fun u=>iSup_le (fun ζ=>iSup_le (fun j=>?_))))
  have hC : ((j.elim t.val (ClockScheduledTableAddresses.time C.p C.H))^2)≤timeCap C := by
    have hn : 0≤∑ j : Discrete C.p C.H,(ClockScheduledTableAddresses.time C.p C.H j)^2 :=
      Finset.sum_nonneg (fun _ _=>sq_nonneg _)
    cases j with
    | none =>
      have ht₁ : t.val≤1/2 := t.property.2
      have ht₀ : 0≤t.val := t.property.1
      change t.val^2≤timeCap C
      unfold timeCap
      nlinarith only [hn,ht₀,ht₁,mul_nonneg ht₀ (sub_nonneg.mpr ht₁)]
    | some j =>
      have h := Finset.single_le_sum (s:=univ)
        (f:=fun i : Discrete C.p C.H=>(ClockScheduledTableAddresses.time C.p C.H i)^2)
        (fun _ _=>sq_nonneg _) (mem_univ j)
      change (ClockScheduledTableAddresses.time C.p C.H j)^2≤timeCap C
      exact h.trans (le_add_of_nonneg_left (by norm_num : 0≤(1:ℝ)))
  have hΩ : (∫⁻ s,C.Z t.property u Λ ζ j s ∂ClockSurvivalTablePrice.survivalMeasure d step)≤P := by
    calc
      _ ≤ ∫⁻ _ : ℝ,P ∂ClockSurvivalTablePrice.survivalMeasure d step :=
        lintegral_mono (row C t.property u Λ ν hKL ζ j)
      _ ≤ P := by
        rw [lintegral_const]
        exact (mul_le_mul_right (ClockSurvivalTablePrice.survivalMeasure_mass_le_one d step) P).trans_eq (mul_one _)
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hC) hΩ

theorem fin (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) :
    C.maximum step Λ≠⊤ :=
  ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
    (maximum C step Λ ν hKL)

#print axioms row
#print axioms maximum
#print axioms fin
end
end ColdStartV13.VisitGainTimeTableMaximumFinite
