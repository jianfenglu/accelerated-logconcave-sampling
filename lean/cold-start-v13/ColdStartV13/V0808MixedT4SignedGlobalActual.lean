import ColdStartV13.V0808MixedT4SignedTapeL1

/-! Original global signed T4 identity on the exact native lower/upper
law, with the signed correction intact; both measure exchanges have
actual joint L¹ receipts on the original tape. -/
namespace ColdStartV13.V0808MixedT4SignedGlobalActual
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped MeasureTheory ProbabilityTheory RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldSideAE (split)
open ColdStartV13.V0808MixedT4WeightedQ (canonical)
open ColdStartV13.V0808MixedT4RawScalarTape (High lowerWindow originalHigh originalTape scaled highU payoff nativePayoff)
open ColdStartV13.V0808MixedT4RawRetainedDelta (coeff coefficient_sq)
open ColdStartV13.V0808MixedT4RawNativeMultiplier (chosen native_contract)
open ColdStartV13.V0808MixedT4FixedNativeCE (lowerPayoff)
open ColdStartV13.V0808MixedT4NativeQ (selected)
open ColdStartV13.V0808MixedT4SignedGlobalFubini (lowerDerivative lowerReference referenceTape)
open ColdStartV13.V0808MixedT4SignedReferenceCommute (upperReference)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem actual (C : Data d) (depth : ℕ) (hist : ℕ→ℝ×ℝ)
    (step time : ℕ) (g₁ g₂ : ℝ) :
    let D := canonical C depth hist step time g₁ g₂
    ∀ {t a v : ℝ},t∈Icc (0:ℝ) (1/2) → 10≤a → v∈Icc (a+2) (a+3) →
      ∀ (E : D.Ambient≃D.Ambient), D.Chart t E → ∀ rv : D.Factor E v,
        ∀ χ : ℝ→ℝ,Measurable χ → (∀ p,0≤χ p ∧ χ p≤1) →
        let ψ := scaled D.retainedMass a χ
        let μ := originalHigh D rv
        let ρ := lowerWindow a
        let μp := fun p=>(D.fullLaw E p).map (split D.spare)
        let A := coeff D E t (chosen D E)
        (∫ p,(χ p/VisitSparePrecisionSpeed.spareVariance D.retainedMass p)*
          (∫ z,lowerDerivative D E t p z ∂μp p) ∂ρ)=
          (10/9:ℝ)*((∫ z : High D,upperReference D E t a v ψ z ∂μ)-
            ∫ z : High D,inner ℝ (A z.1) (selected D E t a v ψ z (highU D t rv z)) ∂μ) := by
  intro D t a v ht ha hv E he rv χ hχ hn ψ μ ρ μp A
  have hξ : 0<D.ξ := (V0808DirectFourthWidth.actual_inputs C).2.1
  have hpaths : Function.Injective D.paths := VisitTerminalAllLabels.paths_inj C.p (C.H-1)
  obtain ⟨hE,hEi,_⟩ := V0808DirectT4ClockLowerRead.chart D.C ht D.root E he
  obtain ⟨hc,hc'⟩ := V0808MixedT4NativeQ.retained_mass_bounds D
  have hψ : ∀ p,0≤ψ p ∧ ψ p≤1 := V0808MixedT4RawScalarTape.scaled_range hc hc' ha χ hn
  have hψm : Measurable ψ := V0808MixedT4RawScalarTape.scaled_meas D.retainedMass a χ hχ
  obtain ⟨hLo,hJ⟩ := V0808MixedT4SignedTapeL1.actual D hξ hpaths ht ha hv he hE hEi rv ψ hψm hψ
  exact V0808MixedT4SignedWindowGlue.assemble C depth hist step time g₁ g₂ ht ha hv E he rv χ hχ hn hLo hJ

end
end ColdStartV13.V0808MixedT4SignedGlobalActual
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedGlobalActual.actual
