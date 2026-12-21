import ColdStartV13.V0808MixedT4SignedOriginal

/-! Exact bounded precision factor in the manuscript's original time
correction. The same bounded bump appears in the high selected operator.
The explicit 10/9 change is an equality, not an error allowance. -/
namespace ColdStartV13.V0808MixedT4SignedPrecision
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped MeasureTheory RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitSparePrecisionSpeed (spareVariance)
open ColdStartV13.V0808InitialHeldSideAE (split)
open ColdStartV13.V0808MixedT4WeightedQ (canonical)
open ColdStartV13.V0808MixedT4NativeQ (selected retained_mass_bounds)
open ColdStartV13.V0808MixedT4RawRetainedDelta (coeff)
open ColdStartV13.V0808MixedT4RawNativeMultiplier (chosen)
open ColdStartV13.V0808MixedT4RawScalarTape
  (High originalHigh lowerWindow highU scaled scaled_meas scaled_range)
open ColdStartV13.V0808MixedT4FixedNativeCE (lowerPayoff)
noncomputable section
variable {d : ℕ}

theorem weight_eq {c a p : ℝ} (χ : ℝ→ℝ) (hp : p∈Icc a (a+1)) :
    (10/9:ℝ)*scaled c a χ p=χ p/spareVariance c p := by
  unfold scaled
  rw [ite_eq_left hp]
  ring

theorem actual (C : Data d) (depth : ℕ) (hist : ℕ→ℝ×ℝ)
    (step time : ℕ) (g₁ g₂ : ℝ) :
    let D := canonical C depth hist step time g₁ g₂
    ∀ {t a v : ℝ}, t∈Icc (0:ℝ) (1/2) → 10≤a → v∈Icc (a+2) (a+3) →
      ∀ (E : D.Ambient≃D.Ambient), D.Chart t E → ∀ rv : D.Factor E v,
        ∀ χ : ℝ→ℝ, Measurable χ → (∀ p,0≤χ p ∧ χ p≤1) →
          let A := coeff D E t (chosen D E)
          let ψ := scaled D.retainedMass a χ
          let L := fun p=>(χ p/spareVariance D.retainedMass p)*
            (∫ z,lowerPayoff D E t p A z ∂(D.fullLaw E p).map (split D.spare))
          Integrable L (lowerWindow a) ∧
            -(∫ p,L p ∂lowerWindow a) =
              -((10/9:ℝ)*(∫ z : High D,
                inner ℝ (A z.1) (selected D E t a v ψ z (highU D t rv z))
                  ∂originalHigh D rv)) := by
  intro D t a v ht ha hv E he rv χ hχ hχB A ψ L
  let I := fun p=>∫ z,lowerPayoff D E t p A z ∂(D.fullLaw E p).map (split D.spare)
  let J := fun p=>ψ p*I p
  let P := ∫ z : High D,inner ℝ (A z.1) (selected D E t a v ψ z (highU D t rv z))
      ∂originalHigh D rv
  obtain ⟨hc,hc'⟩ := retained_mass_bounds D
  have hm : Measurable ψ := scaled_meas D.retainedMass a χ hχ
  have hψ : ∀ p,0≤ψ p ∧ ψ p≤1 := scaled_range hc hc' ha χ hχB
  have hJ : Integrable J (lowerWindow a) ∧ -(∫ p,J p ∂lowerWindow a)=-P :=
    V0808MixedT4SignedOriginal.actual C depth hist step time g₁ g₂ ht ha hv E he rv ψ hm hψ
  have hWin : ∀ᵐ p ∂lowerWindow a,p∈Icc a (a+1) :=
    ae_restrict_mem measurableSet_Icc
  have hEq : (fun p=>(10/9:ℝ)*J p) =ᵐ[lowerWindow a] L := by
    filter_upwards [hWin] with p hp
    change (10/9:ℝ)*(ψ p*I p)=(χ p/spareVariance D.retainedMass p)*I p
    rw [←mul_assoc,weight_eq χ hp]
  refine ⟨(hJ.1.const_mul (10/9:ℝ)).congr hEq,?_⟩
  change -(∫ p,L p ∂lowerWindow a)= -((10/9:ℝ)*P)
  calc
    _ = -(∫ p,(10/9:ℝ)*J p ∂lowerWindow a) :=
      congrArg Neg.neg (integral_congr_ae hEq.symm)
    _ = (10/9:ℝ)*(-(∫ p,J p ∂lowerWindow a)) := by
      rw [integral_const_mul]
      ring
    _ = _ := by rw [hJ.2]; ring

end
end ColdStartV13.V0808MixedT4SignedPrecision
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedPrecision.weight_eq
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedPrecision.actual
