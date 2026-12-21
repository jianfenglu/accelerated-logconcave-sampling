import ColdStartV13.V0808MixedT4FixedNativeCE
import ColdStartV13.V0808MixedT4SignedUpper

/-! Literal negative score correction in the one-observation proof.
No derivative term, time outer integration, or numerical bill is asserted. -/
namespace ColdStartV13.V0808MixedT4SignedNativeCorrection
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped MeasureTheory RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldSideAE (split)
open ColdStartV13.V0808MixedT4NativeLowerSections (pinned_factor)
open ColdStartV13.V0808MixedT4NativeQ (selected)
open ColdStartV13.V0808MixedT4RawScalarTape (Ret High Arg originalHigh originalTape lowerWindow highU payoff)
open ColdStartV13.V0808MixedT4FixedNativeCE (lowerPayoff)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem actual (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t a v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (ha : 10≤a)
    (hv : v∈Icc (a+2) (a+3)) (E : D.Ambient≃D.Ambient)
    (he : D.Chart t E) (rv : D.Factor E v) (χ : ℝ→ℝ)
    (hχ : Measurable χ) (hχB : ∀ p,0≤χ p ∧ χ p≤1)
    (A : Ret D→X) (mA : Measurable A)
    (hRaw : Integrable (payoff D t rv A (fun _=>1)) (originalTape D a rv)) :
    let L := fun p=>χ p*(∫ z,lowerPayoff D E t p A z ∂(D.fullLaw E p).map (split D.spare))
    Integrable L (lowerWindow a) ∧
      -(∫ p,L p ∂lowerWindow a) =
        -(∫ z : High D,inner ℝ (A z.1) (selected D E t a v χ z (highU D t rv z))
          ∂originalHigh D rv) := by
  intro L
  let ρ := lowerWindow a
  let μ := originalHigh D rv
  let γ := stdGaussian X
  let : IsFiniteMeasure ρ := by unfold ρ lowerWindow; infer_instance
  let : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (V0808MixedT4PhysicalLower.retained D E ⊗ₘ
      V0808InitialHeldFromUnitAndHigh.observe (V0808MixedT4PhysicalLower.K D rv)
        (VisitMomentumRegression.absoluteGain D.retainedMass v))
    let : IsProbabilityMeasure (V0808MixedT4PhysicalLower.retained D E) := rv.retainedProb
    let : IsMarkovKernel (V0808MixedT4PhysicalLower.K D rv) := rv.unitSpareMarkov
    infer_instance
  have hSame (q : Arg D) : payoff D t rv A χ q=χ q.1*payoff D t rv A (fun _=>1) q := by
    simp only [payoff,one_mul]
  have hχRaw : Integrable (payoff D t rv A χ) (originalTape D a rv) := by
    have hEq : (fun q : Arg D=>χ q.1*payoff D t rv A (fun _=>1) q)
        =ᵐ[originalTape D a rv] payoff D t rv A χ :=
      ae_of_all _ fun q=>(hSame q).symm
    refine hRaw.mono (((hχ.comp measurable_fst).aestronglyMeasurable.mul hRaw.aestronglyMeasurable).congr
      hEq) (ae_of_all _ ?_)
    intro q
    rw [hSame,norm_mul,Real.norm_eq_abs,abs_of_nonneg (hχB q.1).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχB q.1).2
  have hSlices : ∀ᵐ p ∂ρ,Integrable
      (fun z : High D×X=>payoff D t rv A (fun _=>1) (p,z)) (μ.prod γ) :=
    hRaw.prod_right_ae
  obtain ⟨_,_,_,_,_,_,_,_,_,hE,hEi⟩ := V0808InitialPositionSelectedChart.actual D.C ht D.root E he
  have hSliceEq : L =ᵐ[ρ] fun p=>∫ z : High D×X,payoff D t rv A χ (p,z) ∂μ.prod γ := by
    filter_upwards [hSlices,ae_restrict_mem measurableSet_Icc] with p hIp hP
    have hp := ha.trans hP.1
    have hpv : p<v := by linarith only [hP.2,hv.1]
    obtain ⟨rp,hf⟩ := pinned_factor D hξ hpaths ht hp E he hE hEi
    have hFix := V0808MixedT4FixedNativeCE.fixed D hξ hpaths ht hp hpv E he rp rv hf A mA hIp
    unfold L
    rw [hFix.2,←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun z=>(hSame (p,z)).symm
  have hInner : Integrable (fun p=>∫ z : High D×X,payoff D t rv A χ (p,z) ∂μ.prod γ) ρ :=
    hχRaw.integral_prod_left
  refine ⟨hInner.congr hSliceEq.symm,?_⟩
  calc
    _ = -(∫ p,∫ z : High D×X,payoff D t rv A χ (p,z) ∂μ.prod γ ∂ρ) :=
      congrArg Neg.neg (integral_congr_ae hSliceEq)
    _ = _ := V0808MixedT4SignedUpper.actual D hξ hpaths ht ha hv E he rv χ hχ hχB A hχRaw

end
end ColdStartV13.V0808MixedT4SignedNativeCorrection
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedNativeCorrection.actual
