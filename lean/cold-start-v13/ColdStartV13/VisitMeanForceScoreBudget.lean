import ColdStartV13.VisitCoefficientPrecisionCeiling
import ColdStartV13.VisitMeanForcePhysicalWeak
import ColdStartV13.VisitTerminalPointMark
import ColdStartV13.VisitMixedBracketTail

/-! The visible ξ² part of the original mean-force action is
paid by the actual bracket average and conditional phase entropy
on the same moving full raw law. -/
namespace ColdStartV13.VisitMeanForceScoreBudget
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.VisitMeanForcePhysicalWeak (actual_gain_bounds)
open ColdStartV13.VisitMeanForceSourceWeak (rawLaw)
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.OuterTableColumns
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def cost (C : Data d) (ζ : Reduction C.p C.H) (μ : Measure X) (s p : ℝ) : ℝ≥0∞ :=
  let β := gain p
  let e := full β (retained C.p C.H ζ s)
  ∫⁻ y, ENNReal.ofReal (‖z μ β (normalizedRead β e y)‖^2) ∂rawLaw μ β e

theorem pointwise (C : Data d) (ζ : Reduction C.p C.H) (μ : Measure X) [IsProbabilityMeasure μ]
    (hKL : klDiv μ (stdGaussian X) ≠ ⊤) {s p : ℝ} (hs : s ∈ Icc (0:ℝ) (1/16))
    (hp : 10 ≤ p) :
    cost C ζ μ s p ≤ ENNReal.ofReal (3*p)*klDiv μ (stdGaussian X) := by
  obtain ⟨_,_,hβ⟩ := actual_gain_bounds hp
  let e := full (gain p) (retained C.p C.H ζ s)
  have he : mass e = (gain p)^2 := (initial_path C.p1 ζ hs hβ).1
  exact VisitTerminalPointMark.score_source μ hKL hp e he

theorem bracket (C : Data d) (ζ : Reduction C.p C.H) (μ : Measure X) [IsProbabilityMeasure μ]
    (hKL : klDiv μ (stdGaussian X) ≠ ⊤) {s : ℝ} (hs : s ∈ Icc (0:ℝ) (1/16)) :
    (∫⁻p, cost C ζ μ s (max 10 p) ∂bracketMeasure C.L) ≤
      ENNReal.ofReal (3*VisitCoefficientPrecisionCeiling.cap C)*klDiv μ (stdGaussian X) := by
  let : IsProbabilityMeasure (bracketMeasure (C.L:ℝ)) :=
    VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  calc
    _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (3*VisitCoefficientPrecisionCeiling.cap C)*
          klDiv μ (stdGaussian X) ∂bracketMeasure C.L := by
      apply lintegral_mono_ae
      filter_upwards [VisitCoefficientPrecisionCeiling.bracket C] with p hp
      have hP : max 10 p ≤ VisitCoefficientPrecisionCeiling.cap C := by linarith
      exact (pointwise C ζ μ hKL hs (le_max_left 10 p)).trans
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl)
    _ = _ := by simp only [lintegral_const,measure_univ,mul_one]

theorem phase (C : Data d) (ζ : Reduction C.p C.H) (Λ : Measure (X×X))
    [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X)) ≠ ⊤) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) (1/16)) :
    (∫⁻ x, ∫⁻ p, cost C ζ (Λ.condKernel x) s (max 10 p) ∂bracketMeasure C.L ∂Λ.fst) ≤
      ENNReal.ofReal (3*VisitCoefficientPrecisionCeiling.cap C)*Data.excess Λ ν := by
  have h := VisitTerminalPhaseBudget.phase Λ ν hKL
    (fun x => ∫⁻ p, cost C ζ (Λ.condKernel x) s (max 10 p) ∂bracketMeasure C.L)
    (fun _ => 0) (ENNReal.ofReal (3*VisitCoefficientPrecisionCeiling.cap C))
    (ae_of_all _ (fun x h => by simpa only [mul_zero,zero_add] using bracket C ζ (Λ.condKernel x) h hs))
  simpa only [Data.excess,lintegral_zero,mul_zero,zero_add] using h

end
end ColdStartV13.VisitMeanForceScoreBudget
#print axioms ColdStartV13.VisitMeanForceScoreBudget.phase
