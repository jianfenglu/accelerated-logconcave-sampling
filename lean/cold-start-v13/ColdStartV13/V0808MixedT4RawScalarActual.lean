import ColdStartV13.V0808MixedT4RawNativeAE
import ColdStartV13.V0808MixedT4RawUpperActual

/-! Finite raw signed correction on the original lower precision,
upper chart and fresh OU tape. The only remaining coefficient input
is the square of the actual retained NΔ, bound separately. -/
namespace ColdStartV13.V0808MixedT4RawScalarTape
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped MeasureTheory RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitTerminalAllLabels (paths_inj)
open ColdStartV13.V0808InitialHeldSideHaar (face)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808MixedT4WeightedQ (canonical)
open ColdStartV13.V0808MixedT4NativeQ (retained_mass_bounds)
open ColdStartV13.V0808MixedT4RawNativeAE (nativeBlock on_original_tape)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def nativePayoff (D : Inputs d) (E : D.Ambient≃D.Ambient) {v : ℝ}
    (t : ℝ) (rv : D.Factor E v) (A : Ret D→X) (b : ℝ→ℝ) (q : Arg D) : ℝ :=
  b q.1*inner ℝ (A q.2.1.1) (nativeBlock D E t v q (highU D t rv q.2.1))

theorem from_coefficient (C : Data d) (depth : ℕ) (hist : ℕ→ℝ×ℝ)
    (step time : ℕ) (g₁ g₂ : ℝ) :
    let D := canonical C depth hist step time g₁ g₂
    ∀ {t a v : ℝ}, t∈Icc (0:ℝ) (1/2) → 10≤a → v∈Icc (a+2) (a+3) →
      ∀ (E : D.Ambient≃D.Ambient), D.Chart t E → ∀ rv : D.Factor E v,
      ∀ (A : Ret D→X), Measurable A →
      Integrable (fun z : High D=>‖A z.1‖^2) (originalHigh D rv) →
      ∀ (b : ℝ→ℝ), Measurable b → (∀ p,|b p|≤1) →
      Integrable (nativePayoff D E t rv A b) (originalTape D a rv) := by
  intro D t a v ht ha hv E he rv A mA hA b mb hb
  obtain ⟨hc,hc'⟩ := retained_mass_bounds D
  have h10 : 10≤v := by linarith [hv.1]
  have hξ : 0<D.ξ := (V0808DirectFourthWidth.actual_inputs C).2.1
  have hPaths : Function.Injective D.paths := paths_inj C.p (C.H-1)
  let U := D.highFaceMark t rv.fullDensity
  have hC : Continuous U := (V0808MixedT4UpperL2.actual D hξ hPaths ht h10 E he rv).1
  have hMeas : Measurable (highU D t rv) := hC.measurable.comp (reassoc_measurable D)
  have hi : Integrable (fun y=>‖U (face D.spare y)‖^4) (D.fullLaw E v) :=
    V0808MixedT4RawUpperFourth.actual C depth hist step time g₁ g₂ ht h10 E he rv
  have hU : Integrable (fun z=>‖highU D t rv z‖^4) (originalHigh D rv) :=
    transfer_face D rv (fun z=>‖U z‖^4) (hC.measurable.norm.pow_const 4) hi
  have hiRaw := on_split D ha hv rv hc hc' A mA hMeas hA hU b mb hb
  have hB := on_original_tape D hξ hPaths ht ha E he rv
  have hEq : payoff D t rv A b =ᵐ[originalTape D a rv] nativePayoff D E t rv A b := by
    filter_upwards [hB] with q hq
    unfold payoff nativePayoff
    rw [hq]
  exact hiRaw.congr hEq

theorem weighted_native (C : Data d) (depth : ℕ) (hist : ℕ→ℝ×ℝ)
    (step time : ℕ) (g₁ g₂ : ℝ) :
    let D := canonical C depth hist step time g₁ g₂
    ∀ {t a v : ℝ}, t∈Icc (0:ℝ) (1/2) → 10≤a → v∈Icc (a+2) (a+3) →
      ∀ (E : D.Ambient≃D.Ambient), D.Chart t E → ∀ rv : D.Factor E v,
      ∀ (A : Ret D→X), Measurable A →
      Integrable (fun z : High D=>‖A z.1‖^2) (originalHigh D rv) →
      ∀ (χ : ℝ→ℝ), Measurable χ → (∀ p,0≤χ p ∧ χ p≤1) →
      Integrable (nativePayoff D E t rv A (scaled D.retainedMass a χ)) (originalTape D a rv) := by
  intro D t a v ht ha hv E he rv A mA hA χ hχ hRange
  obtain ⟨hc,hc'⟩ := retained_mass_bounds D
  let ψ := scaled D.retainedMass a χ
  have hm : Measurable ψ := scaled_meas _ _ _ hχ
  have hψ (p : ℝ) : |ψ p|≤1 := by
    obtain ⟨h0,h1⟩ := scaled_range hc hc' ha χ hRange p
    rwa [abs_of_nonneg h0]
  exact from_coefficient C depth hist step time g₁ g₂ ht ha hv E he rv A mA hA ψ hm hψ

end
end ColdStartV13.V0808MixedT4RawScalarTape
#assert_standard_axioms ColdStartV13.V0808MixedT4RawScalarTape.from_coefficient
#assert_standard_axioms ColdStartV13.V0808MixedT4RawScalarTape.weighted_native
