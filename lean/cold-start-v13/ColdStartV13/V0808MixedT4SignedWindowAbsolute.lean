import ColdStartV13.V0808MixedT4SignedGlobalActual
import ColdStartV13.VisitPrecisionSignSelection

/-! True sign selection on the exact original precision slice. This
internal seam receives the two measured upper pair prices; it does not
assume the absolute bound or weaken the signed field. -/
namespace ColdStartV13.V0808MixedT4SignedWindowAbsolute
open Set Filter MeasureTheory InnerProductSpace
open scoped MeasureTheory RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.V0808MixedT4WeightedQ (canonical)
open ColdStartV13.V0808InitialHeldSideAE (split)
open ColdStartV13.V0808MixedT4RawScalarTape (High lowerWindow originalHigh scaled highU)
open ColdStartV13.V0808MixedT4RawRetainedDelta (coeff)
open ColdStartV13.V0808MixedT4RawNativeMultiplier (chosen)
open ColdStartV13.V0808MixedT4NativeQ (selected)
open ColdStartV13.V0808MixedT4SignedGlobalFubini (lowerDerivative)
open ColdStartV13.V0808MixedT4SignedReferenceCommute (upperReference)
open ColdStartV13.VisitSparePrecisionSpeed (spareVariance)
open ColdStartV13.VisitPrecisionSignSelection (signPick signPick_measurable signPick_nonnegative signed_window_bounds_abs)
noncomputable section
variable {d : ℕ}

/-- The exact native scalar, with the original physical precision factor. -/
def rate (D : V0808InitialHeldScheduledCEFace.Inputs d) (E : D.Ambient≃D.Ambient)
    (t p : ℝ) : ℝ :=
  (∫ z,lowerDerivative D E t p z ∂(D.fullLaw E p).map (split D.spare))/spareVariance D.retainedMass p

set_option maxHeartbeats 1200000 in
theorem from_upper_pairs (C : Data d) (depth : ℕ) (hist : ℕ→ℝ×ℝ)
    (step time : ℕ) (g₁ g₂ : ℝ) :
    let D := canonical C depth hist step time g₁ g₂
    ∀ {t a v : ℝ}, t∈Icc (0:ℝ) (1/2) → 10≤a → v∈Icc (a+2) (a+3) →
      ∀ (E : D.Ambient≃D.Ambient),D.Chart t E → ∀ rv : D.Factor E v,
      ∀ (F H Q : ℝ) (s : ℝ→ℝ),
      Measurable s → Integrable s (lowerWindow a) → s =ᵐ[lowerWindow a] rate D E t →
      let μ := originalHigh D rv
      let A := coeff D E t (chosen D E)
      (∀ χ : ℝ→ℝ,Measurable χ → (∀ p,0≤χ p ∧ χ p≤1) →
        let ψ := scaled D.retainedMass a χ
        |∫ z : High D,upperReference D E t a v ψ z ∂μ| ≤ Real.sqrt F*Real.sqrt (100*(H+Q)) ∧
        |∫ z : High D,inner ℝ (A z.1) (selected D E t a v ψ z (highU D t rv z)) ∂μ|≤
          Real.sqrt F*Real.sqrt Q) →
      Integrable (rate D E t) (lowerWindow a) ∧
        (∫ p,|rate D E t p| ∂lowerWindow a) ≤
          (20/9:ℝ)*Real.sqrt F*(Real.sqrt (100*(H+Q))+Real.sqrt Q) := by
  intro D t a v ht ha hv E he rv F H Q s hm hi hEq μ A hUp
  let ρ := lowerWindow a
  let B := (10/9:ℝ)*Real.sqrt F*(Real.sqrt (100*(H+Q))+Real.sqrt Q)
  have hCut (χ : ℝ→ℝ) (hc : Measurable χ) (hn : ∀ p,0≤χ p ∧ χ p≤1) :
      |∫ p,χ p*s p ∂ρ|≤B := by
    let ψ := scaled D.retainedMass a χ
    have h := V0808MixedT4SignedGlobalActual.actual C depth hist step time g₁ g₂ ht ha hv E he rv χ hc hn
    have hx : (fun p=>χ p*s p)=ᵐ[ρ] fun p=>(χ p/spareVariance D.retainedMass p)*
        (∫ z,lowerDerivative D E t p z ∂(D.fullLaw E p).map (split D.spare)) := by
      filter_upwards [hEq] with p hP
      rw [hP,rate]; ring
    rw [integral_congr_ae hx,h,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤10/9)]
    obtain ⟨hr,hq⟩ := hUp χ hc hn
    exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hr hq))
      (by norm_num : (0:ℝ)≤10/9)).trans_eq (by dsimp only [B]; ring)
  have hP := hCut (signPick true s) (signPick_measurable hm true) (signPick_nonnegative true s)
  have hN := hCut (signPick false s) (signPick_measurable hm false) (signPick_nonnegative false s)
  refine ⟨hi.congr hEq,?_⟩
  rw [←integral_congr_ae (hEq.mono (fun _ h=>congrArg abs h))]
  exact (signed_window_bounds_abs ρ s hm hi ((le_abs_self _).trans hP) ((neg_le_abs _).trans hN)).trans_eq
    (by dsimp only [B]; ring)

end
end ColdStartV13.V0808MixedT4SignedWindowAbsolute
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedWindowAbsolute.from_upper_pairs
