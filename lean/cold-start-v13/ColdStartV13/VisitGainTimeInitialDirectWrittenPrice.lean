import ColdStartV13.VisitGainTimeInitialDirectBochner
import ColdStartV13.VisitGainTimeInitialTableScoreFinal

/-! The original direct half-clock derivative price, expressed in the
manuscript's written B_* rather than a native-tape abbreviation. The
mixed term is not part of this theorem. -/
namespace ColdStartV13.VisitGainTimeInitialDirectWrittenPrice
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitGainTimeInitialDirectAverage (read)
open ColdStartV13.VisitGainTimeInitialAvEnergy (polynomial budget)
open ColdStartV13.VisitGainTimeInitialTableScoreFinal (written)
open ColdStartV13.VisitLengthDensity (law)
open scoped ENNReal
noncomputable section

theorem actual : ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d), Amin≤C.A →
    ∀ (_i : Root C.p) (_j : Prefix C.p C.H) (step : ℕ)
    (u : C.ClockChoice) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
    (ν : Measure (Space d)) [IsProbabilityMeasure ν],
    klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
    ∀ (Ipos : ℝ≥0∞),Ipos≠⊤→∀ (ζ : Reduction C.p C.H),
    let T := (budget C step Λ ν Ipos).toReal
    let K := written C step u Λ ζ
    K≠⊤ ∧
      Integrable (Function.uncurry (read C Λ ζ)) (VisitGainTimeInitialDirectBochner.window d step) ∧
      (∫ t in Icc (0:ℝ) (1/2),∫ r,|read C Λ ζ t r| ∂law d step)≤
        max (2*(polynomial C).toReal) 32*Real.sqrt C.a*(T+K.toReal) := by
  obtain ⟨Amin,hA⟩ := VisitGainTimeInitialDirectBochner.actual
  refine ⟨Amin,?_⟩
  intro d C hC i j step u Λ hΛ ν hν hKL Ipos hIpos ζ T K
  obtain ⟨M,hM,hB,hI,hPrice⟩ := hA C hC i j step u Λ ν hKL Ipos hIpos ζ
  have he := VisitGainTimeInitialTableScoreFinal.window C step u Λ ζ M hM
  have hKF : K≠⊤ := by
    change written C step u Λ ζ≠⊤
    rw [←he]
    exact hB
  refine ⟨hKF,hI,?_⟩
  have hF : Integrable (fun q : ℝ×ℝ=>|read C Λ ζ q.1 q.2|)
      ((volume.restrict (Icc (0:ℝ) (1/2))).prod (law d step)) := hI.abs
  change (∫ t in Icc (0:ℝ) (1/2),∫ r,|read C Λ ζ t r| ∂law d step)≤
    max (2*(polynomial C).toReal) 32*Real.sqrt C.a*(T+(written C step u Λ ζ).toReal)
  rw [←integral_prod _ hF,←he]
  exact hPrice

#print axioms actual
end
end ColdStartV13.VisitGainTimeInitialDirectWrittenPrice
