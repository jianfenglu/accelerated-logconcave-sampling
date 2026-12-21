import ColdStartV13.V0808MixedT4SignedReferenceCommute

/-! The exact signed P4 window before applying the original H/spectral
price. This internal glue consumes named raw joint L¹ receipts only.
It neither assumes the signed equality nor computes a different bound. -/
namespace ColdStartV13.V0808MixedT4SignedWindowGlue
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped MeasureTheory ProbabilityTheory RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldSideAE (split)
open ColdStartV13.V0808MixedT4WeightedQ (canonical)
open ColdStartV13.V0808MixedT4RawScalarTape (High lowerWindow originalHigh originalTape scaled highU payoff nativePayoff)
open ColdStartV13.V0808MixedT4PhysicalLower (K retained)
open ColdStartV13.V0808MixedT4RawRetainedDelta (coeff coefficient_sq)
open ColdStartV13.V0808MixedT4RawNativeMultiplier (chosen native_contract)
open ColdStartV13.V0808MixedT4FixedNativeCE (lowerPayoff)
open ColdStartV13.V0808MixedT4NativeQ (selected)
open ColdStartV13.V0808MixedT4SignedGlobalFubini (lowerDerivative lowerReference referenceTape)
open ColdStartV13.V0808MixedT4SignedReferenceCommute (upperReference)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem assemble (C : Data d) (depth : ℕ) (hist : ℕ→ℝ×ℝ)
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
        (∀ᵐ p ∂ρ,Integrable (lowerDerivative D E t p) (μp p) ∧
          Integrable (lowerReference D E t p) (μp p)) →
        Integrable (referenceTape D E t v ψ) (originalTape D a rv) →
        (∫ p,(χ p/VisitSparePrecisionSpeed.spareVariance D.retainedMass p)*
          (∫ z,lowerDerivative D E t p z ∂μp p) ∂ρ)=
          (10/9:ℝ)*((∫ z : High D,upperReference D E t a v ψ z ∂μ)-
            ∫ z : High D,inner ℝ (A z.1) (selected D E t a v ψ z (highU D t rv z)) ∂μ) := by
  intro D t a v ht ha hv E he rv χ hχ hn ψ μ ρ μp A hLow hRaw
  let : IsProbabilityMeasure (retained D E) := rv.retainedProb
  let : IsMarkovKernel (K D rv) := rv.unitSpareMarkov
  let : IsProbabilityMeasure (originalHigh D rv) := by unfold originalHigh; infer_instance
  let : IsFiniteMeasure (lowerWindow a) := by unfold lowerWindow; infer_instance
  have hξ : 0<D.ξ := (V0808DirectFourthWidth.actual_inputs C).2.1
  have hpaths : Function.Injective D.paths := VisitTerminalAllLabels.paths_inj C.p (C.H-1)
  have h10 : 10≤v := by linarith only [ha,hv.1]
  obtain ⟨hNc,hN⟩ := native_contract D ht E he
  obtain ⟨hE,hEi,_⟩ := V0808DirectT4ClockLowerRead.chart D.C ht D.root E he
  have hA := (coefficient_sq D hξ hpaths ht h10 E he rv (chosen D E) hNc hN).1.measurable
  obtain ⟨hc,hc'⟩ := V0808MixedT4NativeQ.retained_mass_bounds D
  have hψ : ∀ p,0≤ψ p ∧ ψ p≤1 := V0808MixedT4RawScalarTape.scaled_range hc hc' ha χ hn
  have hψm : Measurable ψ := V0808MixedT4RawScalarTape.scaled_meas D.retainedMass a χ hχ
  have hO := (V0808MixedT4RawScalarTape.original C depth hist step time g₁ g₂ ht ha hv E he rv).1
  have hPay : Integrable (payoff D t rv A (fun _=>1)) (originalTape D a rv) := by
    refine hO.congr ?_
    filter_upwards [V0808MixedT4RawNativeAE.on_original_tape D hξ hpaths ht ha E he rv] with q hq
    unfold nativePayoff payoff
    rw [hq]
  let B := fun p=>ψ p*(∫ z,lowerReference D E t p z ∂μp p)
  let Z := fun p=>ψ p*(∫ z,lowerPayoff D E t p A z ∂μp p)
  let K := fun p=>ψ p*(∫ z,lowerDerivative D E t p z ∂μp p)
  have hWin : ∀ᵐ p ∂ρ,p∈Icc a (a+1) := ae_restrict_mem measurableSet_Icc
  have hAE : K =ᵐ[ρ] fun p=>B p-Z p := by
    filter_upwards [hWin,hLow,hPay.prod_right_ae] with p hp hi hP
    have h₀ : 10≤p := ha.trans hp.1
    have hpv : p<v := by linarith only [hp.2,hv.1]
    obtain ⟨rp,hf⟩ := V0808MixedT4NativeLowerSections.pinned_factor D hξ hpaths ht h₀ E he hE hEi
    have hCorr := (V0808MixedT4FixedNativeCE.fixed D hξ hpaths ht h₀ hpv E he rp rv hf A hA hP).1
    have heq := V0808MixedT4SignedGlobalFubini.precision D hξ hpaths ht h₀ he rp rv hf hi.1 hi.2 hCorr
    change ψ p*(∫ z,lowerDerivative D E t p z ∂μp p)=
      ψ p*(∫ z,lowerReference D E t p z ∂μp p)-ψ p*(∫ z,lowerPayoff D E t p A z ∂μp p)
    rw [heq,mul_sub]
  have hB : Integrable B ρ := by
    apply hRaw.integral_prod_left.congr
    filter_upwards [hWin,hLow] with p hp hP
    have h₀ : 10≤p := ha.trans hp.1
    have hpv : p<v := by linarith only [hp.2,hv.1]
    obtain ⟨rp,_⟩ := V0808MixedT4NativeLowerSections.pinned_factor D hξ hpaths ht h₀ E he hE hEi
    have hPush := V0808MixedT4SignedActualRead.preservation D hξ hpaths ht h₀ hpv he rp rv
    change (∫ z,ψ p*lowerReference D E t p (V0808MixedT4SignedActualRead.tapeRead D p v z)
      ∂(originalHigh D rv).prod (stdGaussian X)) = ψ p*(∫ z,lowerReference D E t p z ∂μp p)
    let U : High D→ℝ := fun z=>ψ p*lowerReference D E t p z
    let ν := (originalHigh D rv).prod (stdGaussian X)
    let F := V0808MixedT4SignedActualRead.tapeRead D p v
    have hM : ν.map F=μp p := hPush.map_eq
    have hPC : AEStronglyMeasurable U (ν.map F) := by
      rw [hM]
      exact (hP.2.const_mul (ψ p)).aestronglyMeasurable
    have hEq : (∫ z,U z ∂ν.map F)=∫ z,U (F z) ∂ν :=
      integral_map hPush.measurable.aemeasurable hPC
    rw [hM] at hEq
    exact hEq.symm.trans (integral_const_mul _ _)
  obtain ⟨hZ,hZeq⟩ := V0808MixedT4SignedOriginal.actual C depth hist step time g₁ g₂ ht ha hv E he rv ψ hψm hψ
  have hBij := V0808MixedT4SignedReferenceCommute.integral_reference D hξ hpaths ht ha hv he hE hEi rv ψ hψm hψ (hLow.mono (fun _ h=>h.2)) hRaw
  have hScale : (fun p=>(χ p/VisitSparePrecisionSpeed.spareVariance D.retainedMass p)*
      (∫ z,lowerDerivative D E t p z ∂μp p)) =ᵐ[ρ] fun p=>(10/9:ℝ)*K p := by
    filter_upwards [hWin] with p hp
    change _=(10/9:ℝ)*(ψ p*(∫ z,lowerDerivative D E t p z ∂μp p))
    rw [←mul_assoc,V0808MixedT4SignedPrecision.weight_eq χ hp]
  rw [integral_congr_ae hScale,integral_const_mul,integral_congr_ae hAE,integral_sub hB hZ,hBij]
  exact congrArg (fun w : ℝ=>(10/9:ℝ)*((∫ z : High D,upperReference D E t a v ψ z ∂μ)-w))
    (neg_injective hZeq)

end
end ColdStartV13.V0808MixedT4SignedWindowGlue
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedWindowGlue.assemble
