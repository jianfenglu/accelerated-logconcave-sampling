import ColdStartV13.V0808MixedT4SignedNativeCorrection
import ColdStartV13.V0808MixedT4RawOriginalPair

/-! The appendix correction with the actual initial-path inverse multiplier
and literal retained Delta. No analytic assumptions or replacement law. -/
namespace ColdStartV13.V0808MixedT4SignedOriginal
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped MeasureTheory RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitTerminalAllLabels (paths_inj)
open ColdStartV13.V0808InitialHeldSideAE (split)
open ColdStartV13.V0808MixedT4WeightedQ (canonical)
open ColdStartV13.V0808MixedT4NativeQ (selected)
open ColdStartV13.V0808MixedT4RawRetainedDelta (coeff coefficient_sq)
open ColdStartV13.V0808MixedT4RawNativeMultiplier (chosen native_contract)
open ColdStartV13.V0808MixedT4RawNativeAE (on_original_tape)
open ColdStartV13.V0808MixedT4RawScalarTape
  (High originalHigh originalTape lowerWindow nativePayoff payoff highU original)
open ColdStartV13.V0808MixedT4FixedNativeCE (lowerPayoff)
noncomputable section
variable {d : ℕ}

theorem actual (C : Data d) (depth : ℕ) (hist : ℕ→ℝ×ℝ)
    (step time : ℕ) (g₁ g₂ : ℝ) :
    let D := canonical C depth hist step time g₁ g₂
    ∀ {t a v : ℝ}, t∈Icc (0:ℝ) (1/2) → 10≤a → v∈Icc (a+2) (a+3) →
      ∀ (E : D.Ambient≃D.Ambient), D.Chart t E → ∀ rv : D.Factor E v,
        ∀ χ : ℝ→ℝ, Measurable χ → (∀ p,0≤χ p ∧ χ p≤1) →
          let A := coeff D E t (chosen D E)
          let L := fun p=>χ p*(∫ z,lowerPayoff D E t p A z ∂(D.fullLaw E p).map (split D.spare))
          Integrable L (lowerWindow a) ∧
            -(∫ p,L p ∂lowerWindow a) =
              -(∫ z : High D,inner ℝ (A z.1) (selected D E t a v χ z (highU D t rv z))
                ∂originalHigh D rv) := by
  intro D t a v ht ha hv E he rv χ hχ hχB A L
  have hξ : 0<D.ξ := (V0808DirectFourthWidth.actual_inputs C).2.1
  have hPaths : Function.Injective D.paths := paths_inj C.p (C.H-1)
  have h10 : 10≤v := by linarith [hv.1]
  obtain ⟨hNc,hN⟩ := native_contract D ht E he
  have hA : Continuous A := (coefficient_sq D hξ hPaths ht h10 E he rv (chosen D E) hNc hN).1
  have hNative : Integrable (nativePayoff D E t rv A (fun _=>1)) (originalTape D a rv) :=
    (original C depth hist step time g₁ g₂ ht ha hv E he rv).1
  have hAE : nativePayoff D E t rv A (fun _=>1) =ᵐ[originalTape D a rv]
      payoff D t rv A (fun _=>1) := by
    filter_upwards [on_original_tape D hξ hPaths ht ha E he rv] with q hq
    unfold nativePayoff payoff
    rw [hq]
  exact V0808MixedT4SignedNativeCorrection.actual D hξ hPaths ht ha hv E he rv χ hχ hχB A
    hA.measurable (hNative.congr hAE)

end
end ColdStartV13.V0808MixedT4SignedOriginal
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedOriginal.actual
