import ColdStartV13.VisitGainTimeInitialAvEnergy

/-! The true frozen-t sampled-clock lag and velocity squares on
the complete original initial time window. No pointwise finiteness
or measurable optimizer of clock schedules is needed. -/
namespace ColdStartV13.VisitGainTimeInitialAvWindow
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitCoefficientInitialOmega
open ColdStartV13.VisitInitialEntropyActualAverage
open ColdStartV13.VisitGainTimeInitialAvEnergy (polynomial budget)
open scoped ENNReal
noncomputable section
local notation "I" => Icc (0:ℝ) (1/2)

private theorem half_window (F : ℝ→ℝ≥0∞) (B : ℝ≥0∞) (h : ∀t∈I,F t≤B) :
    (∫⁻t in I,F t)≤ENNReal.ofReal (1/2:ℝ)*B := by
  calc
    _ ≤ ∫⁻_ in I,B := by
      apply lintegral_mono_ae
      exact (ae_restrict_mem measurableSet_Icc).mono (fun t ht=>h t ht)
    _ = _ := by
      rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,mul_comm]

theorem actual : ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d), Amin≤C.A →
    ∀ (_i : Root C.p) (_j : Prefix C.p C.H) (step : ℕ)
      (_u : C.ClockChoice) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
      (ν : Measure (Space d)) [IsProbabilityMeasure ν],
      klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
    ∀ (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H),
    let B := ENNReal.ofReal (1/2:ℝ)*ENNReal.ofReal C.a*polynomial C*budget C step Λ ν Ipos
    (∫⁻t in I,actualAvg C step Λ (scoreEnergy C t Λ ζ))≤B ∧
    (∫⁻t in I,actualAvg C step Λ (deltaEnergy C t Λ ζ))≤B := by
  obtain ⟨Amin,hA⟩ := VisitGainTimeInitialAvEnergy.actual
  refine ⟨Amin,?_⟩
  intro d C hC i j step u Λ hΛ ν hν hKL Ipos ζ B
  let D := ENNReal.ofReal C.a*polynomial C*budget C step Λ ν Ipos
  have hb : (ENNReal.ofReal (1/2:ℝ))*D=B := by unfold B D; ac_rfl
  have hh (t : ℝ) (ht : t∈I) :=
    hA C hC i j step ht u Λ ν hKL Ipos ζ
  exact ⟨(half_window _ D (fun t ht=>(hh t ht).1)).trans_eq hb,
    (half_window _ D (fun t ht=>(hh t ht).2)).trans_eq hb⟩

#print axioms actual
end
end ColdStartV13.VisitGainTimeInitialAvWindow
