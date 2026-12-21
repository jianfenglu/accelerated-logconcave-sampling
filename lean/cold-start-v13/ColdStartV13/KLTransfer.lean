import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! The comparison-first KL increment in v13 §5 and the noisy-gradient
fallback: mathlib's chain rule is used with its joint-measure conditional
divergence (no assumption about pointwise KL measurability). Bounding this
conditional divergence for the concrete Gaussian update is separate. -/

namespace ColdStartV13.KLTransfer
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal BigOperators

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem klStep (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η] :
    klDiv (κ ∘ₘ μ) (η ∘ₘ ν) ≤
      klDiv μ ν + klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) := by
  calc
    klDiv (κ ∘ₘ μ) (η ∘ₘ ν) ≤ klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) := by
      rw [← Measure.snd_compProd, ← Measure.snd_compProd]
      exact klDiv_map_le _ _ measurable_snd
    _ = klDiv μ ν + klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) := klDiv_compProd_eq_add μ ν κ η

theorem klTerminal (μ ν : ℕ → Measure X) [∀ n, IsFiniteMeasure (μ n)]
    [∀ n, IsFiniteMeasure (ν n)] (κ η : ℕ → Kernel X X)
    [∀ n, IsMarkovKernel (κ n)] [∀ n, IsMarkovKernel (η n)]
    (err : ℕ → ℝ≥0∞)
    (hμ : ∀ n, μ (n+1) = κ n ∘ₘ μ n)
    (hν : ∀ n, ν (n+1) = η n ∘ₘ ν n)
    (h : ∀ n, klDiv (μ n ⊗ₘ κ n) (μ n ⊗ₘ η n) ≤ err n) (N : ℕ) :
    klDiv (μ N) (ν N) ≤ klDiv (μ 0) (ν 0) + ∑ i ∈ Finset.range N, err i := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [hμ n, hν n, Finset.sum_range_succ, ← add_assoc]
    exact (klStep (μ n) (ν n) (κ n) (η n)).trans (add_le_add ih (h n))

end ColdStartV13.KLTransfer
