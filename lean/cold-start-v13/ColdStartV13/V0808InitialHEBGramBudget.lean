import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialHEBGramIntegral
import ColdStartV13.V0808InitialHEBLengthTail
import ColdStartV13.V0808GainTableRough

/-! Integrate the same initial Gram root bill against the literal survival
and sampled length measures. The coarse estimate is used only in the
separate sampled-length density tail. -/
namespace ColdStartV13.V0808InitialHEBGramBudget
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure)
open ColdStartV13.VisitLengthDensity (law hi)
open ColdStartV13.VisitLengthEnds (cutoffConstant tailConstant)
open ColdStartV13.VisitCoefficientOmegaPrice (table bill)
open ColdStartV13.V0808InitialHEBGramFixed (rootBill)
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem actual (C : Data d) (step : ℕ) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X)) ≠ ⊤)
    (ζ : Reduction C.p C.H) (Ipos : ℝ≥0∞) :
    let T := bill C step Λ ν Ipos
    let B := ENNReal.ofReal (C.q⁻¹^60)*Data.excess Λ ν
    (∫⁻ s, rootBill C u ζ Λ s ∂survivalMeasure d step) ≤ T ∧
    (∫⁻ s, rootBill C u ζ Λ s ∂law d step) ≤
      ENNReal.ofReal (cutoffConstant C.L)*T+
        ENNReal.ofReal hi*(ENNReal.ofReal (tailConstant C.L)*B) := by
  intro T B
  let ht : (0:ℝ)∈Icc 0 (1/2) := by norm_num
  have hpoint (s : ℝ) (hs : s ∈ Icc (0:ℝ) (1/16)) :
      rootBill C u ζ Λ s ≤ table C ht u Λ ζ s := by
    simpa only [table,zero_pow (by decide : 2 ≠ 0),ENNReal.ofReal_zero,zero_mul,add_zero]
      using V0808InitialHEBGramFixed.table C u ζ Λ hs
  have hOpen : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) hi), s∈Icc (0:ℝ) (1/16) :=
    (ae_restrict_mem measurableSet_Ioo).mono (fun _ hs => ⟨hs.1.le, hs.2.le⟩)
  have hSupp : ∀ᵐ s ∂survivalMeasure d step, s∈Icc (0:ℝ) (1/16) :=
    (withDensity_absolutelyContinuous _ _).ae_le hOpen
  have hΩ : (∫⁻ s, rootBill C u ζ Λ s ∂survivalMeasure d step) ≤ T := by
    calc
      _ ≤ ∫⁻ s, table C ht u Λ ζ s ∂survivalMeasure d step :=
        lintegral_mono_ae (hSupp.mono hpoint)
      _ ≤ T := C.eq_table_price step ht u Λ ν hKL ζ Ipos
  have hB : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) hi), rootBill C u ζ Λ s ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (hpoint s ⟨hs.1.le,hs.2.le⟩).trans (V0808GainTableRough.actual C ht u Λ ν hKL ζ s)
  have hs := V0808InitialHEBLengthTail.actual d step (Nat.cast_nonneg C.L)
    (rootBill C u ζ Λ) (V0808InitialHEBGramIntegral.bill_meas C u ζ Λ) B hB
  exact ⟨hΩ,hs.trans (add_le_add (mul_le_mul' le_rfl hΩ) le_rfl)⟩

end
end ColdStartV13.V0808InitialHEBGramBudget
#assert_standard_axioms ColdStartV13.V0808InitialHEBGramBudget.actual
#print axioms ColdStartV13.V0808InitialHEBGramBudget.actual
