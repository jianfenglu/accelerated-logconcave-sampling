import ColdStartV13.VisitImpulseNativeHhatManuscriptPrice
import ColdStartV13.VisitImpulseLocalClockEntropyAddresses

namespace ColdStartV13.VisitImpulseNativeHhatAllClocks
open Set Finset MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitTerminalCharts ColdStartV13.VisitImpulseLocalClockSelectedSum
open ColdStartV13.VisitImpulseLocalClockActualSelected ColdStartV13.VisitImpulseNativeMixedBill
open ColdStartV13.VisitImpulseNativeHhatManuscriptPrice
open ColdStartV13.OuterTableColumns ColdStartV13.VisitLengthDensity
open scoped ENNReal
noncomputable section

def choice {d : ℕ} (C : Data d) (t : ℝ) : C.ClockChoice :=
  fun _ _=>⟨clip 1 t,clip_mem (by norm_num) t⟩

/-- All actual local clock hhat·Δ magnitudes on the original sampled
length/physical tape, then the unit clock. Exactly the chosen native
addresses are charged once, with the proven polynomial cardinal. -/
theorem actual : ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d) (_hA : Amin ≤ C.A)
    (step : ℕ) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
    (ν : Measure (Space d)) [IsProbabilityMeasure ν]
    (_hKL : klDiv Λ (ν.prod (stdGaussian (Space d))) ≠ ⊤) (Ipos : ℝ≥0∞)
    {t₀ : ℝ} (_ht₀ : t₀∈Icc (0:ℝ) (1/2)) (ζ : Reduction C.p C.H),
    (∫⁻ t in Ioc (0:ℝ) 1,∑ v : Selected C,
      ∫⁻ s,∫⁻ x,∫⁻ p,cross C (choice C t) Λ x v.1 v.2 ζ s (max 10 p) ∂bracketMeasure C.L ∂Λ.fst
        ∂law d step) ≤ (ENNReal.ofReal C.q⁻¹*price C)*ENNReal.ofReal C.a*manuscriptT C step Λ ν Ipos := by
  obtain ⟨Amin,HA⟩ := VisitImpulseNativeHhatManuscriptPrice.actual
  refine ⟨Amin,?_⟩
  intro d C hA step Λ _ ν _ hKL Ipos t₀ ht₀ ζ
  let K := price C*ENNReal.ofReal C.a*manuscriptT C step Λ ν Ipos
  let B := ENNReal.ofReal C.q⁻¹*K
  calc
    _ ≤ ∫⁻ _ in Ioc (0:ℝ) 1,B := by
      apply lintegral_mono
      intro t
      calc
        _≤∑ _ : Selected C,K := Finset.sum_le_sum (fun v _=>
          HA C hA step Λ ν hKL Ipos ht₀ (choice C t) v.1 v.2 ζ)
        _=(Fintype.card (Selected C):ℝ≥0∞)*K := by
          simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        _≤B := mul_le_mul' (VisitImpulseLocalClockEntropyAddresses.card_price C) le_rfl
    _=B := by simp [Real.volume_Ioc]
    _=_ := by unfold B K; ring

end
end ColdStartV13.VisitImpulseNativeHhatAllClocks
#print axioms ColdStartV13.VisitImpulseNativeHhatAllClocks.actual
