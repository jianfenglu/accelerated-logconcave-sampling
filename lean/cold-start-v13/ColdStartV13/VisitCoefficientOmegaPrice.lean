import ColdStartV13.VisitCoefficientPhysicalPath
import ColdStartV13.VisitCoefficientSurvival
/-! Integrating the actual selected price row, including the interpolated
one-label reduction and the continuous initial clock. The test majorized
by the row must be jointly measurable, not the auxiliary conditional bank. -/
namespace ColdStartV13.VisitCoefficientOmegaPrice
open MeasureTheory ProbabilityTheory Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledHstarPrice.Data
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientSurvival
open ColdStartV13.ClockSurvivalTablePrice ColdStartV13.VisitLengthDensity
open InformationTheory
open scoped ENNReal NNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def table (C : Data d) {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) (s : ℝ) :=
  (∑ j : Discrete C.p C.H,C.bank ht u Λ ζ (some j) s)+ENNReal.ofReal (t^2)*C.bank ht u Λ ζ none s

def bill (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) (Ipos : ℝ≥0∞) :=
  pricePolynomial C.q⁻¹*(C.maximum step Λ+Ipos+
    ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*excess Λ ν+ENNReal.ofReal (Precision.ε₀ C.A C.k)^2)

theorem local_interpolation (C : Data d) (step : ℕ) {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞)
    (ζ : Reduction C.p C.H) (j : Fin (size C.p C.H)) (G : ℝ→ℝ→ℝ≥0∞)
    (hm : Measurable (Function.uncurry G)) (L : ℝ≥0)
    (hG : ∀ θ : Ioo (0:ℝ) 1,∀ᵐ s ∂survivalMeasure d step,G s θ ≤
      L * table C ht u Λ (atReduction ζ j ⟨θ,θ.2.1.le,θ.2.2.le⟩) s) :
    (∫⁻ s,(∫⁻ θ in Ioo (0:ℝ) 1,G s θ) ∂survivalMeasure d step) ≤ L*bill C step Λ ν Ipos := by
  apply omega_local_Fubini _ _ _ hm
  intro θ hθ
  let ζ' := atReduction ζ j ⟨θ,hθ.1.le,hθ.2.le⟩
  have hh := lintegral_mono_ae (hG ⟨θ,hθ⟩)
  change (∫⁻ s,G s θ ∂survivalMeasure d step) ≤ ∫⁻ s,(L:ℝ≥0∞)*table C ht u Λ ζ' s ∂survivalMeasure d step at hh
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top] at hh
  exact hh.trans (mul_le_mul_right (C.eq_table_price step ht u Λ ν hKL ζ' Ipos) _)

theorem initial_length (C : Data d) (step : ℕ) {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞)
    (ζ : Reduction C.p C.H) (G : ℝ→ℝ≥0∞) (L : ℝ≥0)
    (hG : ∀ᵐ s ∂survivalMeasure d step,G s ≤ L*table C ht u Λ ζ s) :
    (∫⁻ s,(∫⁻ r in Ioo (0:ℝ) s,G r) ∂survivalMeasure d step) ≤
      ENNReal.ofReal hi*(L*bill C step Λ ν Ipos) := by
  apply (omega_primitive d step G).trans
  apply mul_le_mul_right
  have hh := lintegral_mono_ae hG
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top] at hh
  exact hh.trans (mul_le_mul_right (C.eq_table_price step ht u Λ ν hKL ζ Ipos) _)

end
end ColdStartV13.VisitCoefficientOmegaPrice
#print axioms ColdStartV13.VisitCoefficientOmegaPrice.local_interpolation
#print axioms ColdStartV13.VisitCoefficientOmegaPrice.initial_length
