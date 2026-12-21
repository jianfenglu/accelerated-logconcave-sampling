import ColdStartV13.V0808MixedT4RawScalarActual
import ColdStartV13.V0808MixedT4RawRetainedDelta
import ColdStartV13.V0808MixedT4RawNativeMultiplier

/-! Both literal raw signed tests needed by the native correction:
the unweighted per-precision conditional-expectation test and the
same test with the exact manuscript chi/spare-variance bump. No moment
hypothesis or substitute law is inserted. -/
namespace ColdStartV13.V0808MixedT4RawScalarTape
open Set Filter MeasureTheory ProbabilityTheory
open scoped MeasureTheory
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitTerminalAllLabels (paths_inj)
open ColdStartV13.V0808MixedT4WeightedQ (canonical)
open ColdStartV13.V0808MixedT4RawRetainedDelta (coeff coefficient_sq)
open ColdStartV13.V0808MixedT4RawNativeMultiplier (chosen native_contract)
noncomputable section
variable {d : ℕ}

theorem original (C : Data d) (depth : ℕ) (hist : ℕ→ℝ×ℝ)
    (step time : ℕ) (g₁ g₂ : ℝ) :
    let D := canonical C depth hist step time g₁ g₂
    ∀ {t a v : ℝ}, t∈Icc (0:ℝ) (1/2) → 10≤a → v∈Icc (a+2) (a+3) →
      ∀ (E : D.Ambient≃D.Ambient), D.Chart t E → ∀ rv : D.Factor E v,
      let A := coeff D E t (chosen D E)
      Integrable (nativePayoff D E t rv A (fun _=>1)) (originalTape D a rv) ∧
        ∀ (χ : ℝ→ℝ),Measurable χ → (∀ p,0≤χ p ∧ χ p≤1) →
          Integrable (nativePayoff D E t rv A (scaled D.retainedMass a χ)) (originalTape D a rv) := by
  intro D t a v ht ha hv E he rv A
  have hξ : 0<D.ξ := (V0808DirectFourthWidth.actual_inputs C).2.1
  have hPaths : Function.Injective D.paths := paths_inj C.p (C.H-1)
  have h10 : 10≤v := by linarith [hv.1]
  obtain ⟨hNc,hN⟩ := native_contract D ht E he
  obtain ⟨hAc,hA⟩ := coefficient_sq D hξ hPaths ht h10 E he rv (chosen D E) hNc hN
  refine ⟨from_coefficient C depth hist step time g₁ g₂ ht ha hv E he rv A hAc.measurable hA
    (fun _=>1) measurable_const (fun _=>by norm_num),?_⟩
  intro χ hχ hRange
  exact weighted_native C depth hist step time g₁ g₂ ht ha hv E he rv A hAc.measurable hA χ hχ hRange

end
end ColdStartV13.V0808MixedT4RawScalarTape
#assert_standard_axioms ColdStartV13.V0808MixedT4RawScalarTape.original
