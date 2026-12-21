import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialHeldWeightedAv
import ColdStartV13.V0808InitialHeldGramTail

/-! Close the sampled-length Gram tail on the exact original
x / precision / compact-tape order and preserve the written sharp term. -/
namespace ColdStartV13.V0808InitialHeldWeightedAvAbsorbed
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.V0808InitialHeldWeightedAv (bracketRead)
open ColdStartV13.V0808InitialHEBRootProduct (zeroLocal)
open ColdStartV13.V0808InitialHEBRootStarTable (star)
open ColdStartV13.V0808InitialHEBWeightedRay (gram)
open ColdStartV13.VisitScheduledInverseScore (priceC)
open ColdStartV13.VisitLengthDensity (law hi)
open ColdStartV13.VisitLengthEnds (cutoffConstant)
open ColdStartV13.VisitCoefficientOmegaPrice (bill)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "I" => Icc (0:ℝ) (1/2)

theorem actual (C : Data d) (step : ℕ) {t : ℝ} (ht : t∈I)
    (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞) :
    let ζ := zeroLocal C.p C.H
    let c := ENNReal.ofReal ((12*priceC C.q)^2*C.a)
    let K := Data.excess Λ ν
    (∫⁻ s,ENNReal.ofReal s*(bracketRead C Λ ζ s (star C t)+
      c*bracketRead C Λ ζ s (gram C)) ∂law d step) ≤
      (∫⁻ s,ENNReal.ofReal s*C.Z ht u Λ ζ none s ∂law d step)+
      (ENNReal.ofReal (1/16:ℝ)*c)*
        (ENNReal.ofReal (cutoffConstant C.L)*bill C step Λ ν Ipos+
          ENNReal.ofReal (hi*5529600*Real.exp 1)*
            (ENNReal.ofReal C.a*
              (ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*K+
                ENNReal.ofReal (Precision.ε₀ C.A C.k)^2))) := by
  intro ζ c K
  exact (V0808InitialHeldWeightedAv.actual C step ht u Λ ν hKL Ipos).trans
    (add_le_add le_rfl (mul_le_mul' le_rfl
      (add_le_add le_rfl (V0808InitialHeldGramTail.actual C Λ ν))))

end
end ColdStartV13.V0808InitialHeldWeightedAvAbsorbed
#assert_standard_axioms ColdStartV13.V0808InitialHeldWeightedAvAbsorbed.actual
#print axioms ColdStartV13.V0808InitialHeldWeightedAvAbsorbed.actual
