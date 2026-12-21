import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808DirectPhysicalSquarePrice

/-! The positive-length remainder spends the original clock only once.
Both full-window square estimates here are unconditional, relative to
the corresponding true zero-length energies (the separate native anchor). -/
namespace ColdStartV13.V0808DirectSquareHalfClock
open Set MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitCoefficientOmegaPrice (bill)
open ColdStartV13.V0808DirectPhysicalSquarePrice (deltaEnergy scoreEnergy poly)
open ColdStartV13.V0808DirectLeafAverage (actualAvg)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "I" => Icc (0:ℝ) (1/2)

private theorem half (F Z : ℝ→ℝ≥0∞) (K : ℝ≥0∞) (h : ∀t∈I,F t≤2*Z t+K) :
    (∫⁻ t in I,F t)≤2*(∫⁻ t in I,Z t)+ENNReal.ofReal (1/2:ℝ)*K := by
  calc
    _ ≤ ∫⁻ t in I,2*Z t+K := by
      apply lintegral_mono_ae
      exact (ae_restrict_mem measurableSet_Icc).mono (fun t ht=>h t ht)
    _ = _ := by
      rw [lintegral_add_right _ (measurable_const (a:=K)),lintegral_const_mul' 2 Z (by norm_num),
        lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,mul_comm K]

theorem actual (C : Data d) (step : ℕ) (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H) :
    let D := ENNReal.ofReal (1/2:ℝ)*(ENNReal.ofReal (poly C*C.a)*bill C step Λ ν Ipos)
    (∫⁻ t in I,actualAvg C step Λ (scoreEnergy C t Λ ζ))≤
      2*(∫⁻ t in I,actualAvg C step Λ (fun _=>scoreEnergy C t Λ ζ 0))+D ∧
    (∫⁻ t in I,actualAvg C step Λ (deltaEnergy C t Λ ζ))≤
      2*(∫⁻ t in I,actualAvg C step Λ (fun _=>deltaEnergy C t Λ ζ 0))+D := by
  intro D
  exact ⟨half _ _ _ (fun _ ht=>V0808DirectPhysicalSquarePrice.score C step ht u Λ ν hKL Ipos ζ),
    half _ _ _ (fun _ ht=>V0808DirectPhysicalSquarePrice.delta C step ht u Λ ν hKL Ipos ζ)⟩

end
end ColdStartV13.V0808DirectSquareHalfClock

#assert_standard_axioms ColdStartV13.V0808DirectSquareHalfClock.actual
#print axioms ColdStartV13.V0808DirectSquareHalfClock.actual
