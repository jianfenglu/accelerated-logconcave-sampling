import ColdStartV13.VisitImpulseNativeTrueAvSource
import ColdStartV13.VisitImpulseFixedMeanProductJoin

namespace ColdStartV13.VisitImpulseNativeParamKernelMean
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitImpulseNativeTrueAvSource ColdStartV13.VisitImpulseNativeTypedCovector
open ColdStartV13.OuterTableColumns ColdStartV13.ExponentialSquareMoment
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- Preserve exactly the native sampled parameter/tape law in
the signed Fubini identity, abstracting only the measured payoff. -/
theorem actual (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (step : ℕ) (ζ : Reduction C.p C.H) (f : Param d×Raw C→ℝ)
    (hf : Measurable f) (hI : Integrable f (joint C step Λ ζ)) :
    let K := tape C Λ ζ
    (∫ z,f z ∂joint C step Λ ζ) =
      ∫ s,∫ p,∫ x,∫ y,f (((s,x),p),y) ∂K ((s,x),p)
        ∂Λ.fst ∂bracketMeasure (C.L:ℝ) ∂VisitLengthDensity.law d step := by
  intro K
  let ρ := VisitLengthDensity.law d step
  let π := bracketMeasure (C.L:ℝ)
  let : IsProbabilityMeasure π := VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  let G : Param d→ℝ := fun h=>∫ y,f (h,y) ∂K h
  have hG : ∀ᵐ s ∂ρ,∀ᵐ p ∂π,∀ᵐ x ∂Λ.fst,
      (∫ y,f (((s,x),p),y) ∂K ((s,x),p))=G ((s,x),p) :=
    ae_of_all _ (fun _=>ae_of_all _ (fun _=>ae_of_all _ (fun _=>rfl)))
  change (∫ z,f z ∂((ρ.prod Λ.fst).prod π) ⊗ₘ K)=
    ∫ s,∫ p,∫ x,G ((s,x),p) ∂Λ.fst ∂π ∂ρ
  exact VisitImpulseFixedMeanProductJoin.actual ρ Λ.fst π K f hf hI G hG

end
end ColdStartV13.VisitImpulseNativeParamKernelMean
#print axioms ColdStartV13.VisitImpulseNativeParamKernelMean.actual
