import ColdStartV13.Reuse.TauCeti.ConditionalKL
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! The excess phase entropy in the normalized current and the momentum
KL in the heat budget are the same literal nonnegative real number. -/
namespace ColdStartV13.KineticPhaseEntropyBudget
open MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.TauCetiPort
open scoped ENNReal ProbabilityTheory
noncomputable section

variable {E A : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E]

theorem phase_conditional_entropy_eq (μ : Measure (A×E)) [IsProbabilityMeasure μ]
    (p : Measure A) (q : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hFin : klDiv μ (p.prod q) ≠ ⊤) :
    klDiv μ.fst p ≠ ⊤ ∧ klDiv μ (μ.fst.prod q) ≠ ⊤ ∧
      (klDiv μ (μ.fst.prod q)).toReal = (klDiv μ (p.prod q)).toReal-(klDiv μ.fst p).toReal := by
  let κ := μ.condKernel
  have hD : μ.fst ⊗ₘ κ = μ := μ.disintegrate κ
  have hEq := klDiv_compProd_eq_add μ.fst p κ (Kernel.const A q)
  rw [Measure.compProd_const,Measure.compProd_const,hD] at hEq
  obtain ⟨hX,hK⟩ := ENNReal.add_ne_top.mp (hEq ▸ hFin)
  refine ⟨hX,hK,?_⟩
  have h := congrArg ENNReal.toReal hEq
  rw [ENNReal.toReal_add hX hK] at h
  linarith only [h]

/-- First entropy difference used in the Lyapunov average. The only
functional comparison is the required manuscript lower bound H♯≥H_X. -/
theorem phase_current_first_entropy_gap (μ : Measure (A×E)) [IsProbabilityMeasure μ]
    (p : Measure A) (q : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hFin : klDiv μ (p.prod q) ≠ ⊤) (A_s hx hSharp : ℝ)
    (hSharpX : (klDiv μ.fst p).toReal ≤ hSharp) :
    A_s-hx ≤ (A_s-(klDiv μ (p.prod q)).toReal)+(klDiv μ (μ.fst.prod q)).toReal+hSharp-hx := by
  rw [(phase_conditional_entropy_eq μ p q hFin).2.2]
  linarith only [hSharpX]

end
end ColdStartV13.KineticPhaseEntropyBudget

#print axioms ColdStartV13.KineticPhaseEntropyBudget.phase_conditional_entropy_eq
#print axioms ColdStartV13.KineticPhaseEntropyBudget.phase_current_first_entropy_gap
