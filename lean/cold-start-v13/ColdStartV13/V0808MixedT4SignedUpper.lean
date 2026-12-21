import ColdStartV13.V0808MixedT4RawScalarTape
import ColdStartV13.V0808MixedT4RawFubini
import ColdStartV13.V0808MixedT4NativeQ

/-! The high side of the original signed spectral correction.
The source is the actual retained/high/fresh tape, the multiplier is the exact
selected block from the lower relative momentum score, and the sign is retained. -/
namespace ColdStartV13.V0808MixedT4SignedUpper
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open scoped MeasureTheory RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitMomentumRegression (absoluteGain)
open ColdStartV13.VisitPhysicalMomentumLower (physicalClockOperator)
open ColdStartV13.VisitPhysicalMomentumMatrix (physicalClockT physicalClockMatrixKernel)
open ColdStartV13.VisitMatrixCoordinates (toOperator toCoordinates toCoordinates_toOperator)
open ColdStartV13.VisitClockPayoffFubini (exchange exchange_preserving upperAverage)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldFromUnitAndHigh (observe)
open ColdStartV13.V0808MixedT4PhysicalLower (K retained)
open ColdStartV13.V0808MixedT4NativeQ (selected selected_eq retained_mass_bounds)
open ColdStartV13.V0808MixedT4RawScalarTape (Ret High Arg lowerWindow originalHigh originalTape highU payoff)
open ColdStartV13.V0808MixedT4RawMatrixFourth (rawBlock)
open ColdStartV13.V0808MixedT4RawMatrixTape (tapeBlock tapeBlock_stronglyMeasurable)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Op" => X→L[ℝ]X
local notation "Mat" => EuclideanSpace ℝ (Fin d×Fin d)

theorem actual (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t a v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (ha : 10≤a)
    (hv : v∈Icc (a+2) (a+3)) (E : D.Ambient≃D.Ambient)
    (he : D.Chart t E) (rv : D.Factor E v) (χ : ℝ→ℝ)
    (hχ : Measurable χ) (hχB : ∀ p,0≤χ p ∧ χ p≤1)
    (A : Ret D→X) (hRaw : Integrable (payoff D t rv A χ) (originalTape D a rv)) :
    -(∫ p,∫ z : High D×X,payoff D t rv A χ (p,z)
        ∂(originalHigh D rv).prod (stdGaussian X) ∂lowerWindow a) =
      -(∫ z : High D,inner ℝ (A z.1) (selected D E t a v χ z (highU D t rv z))
        ∂originalHigh D rv) := by
  let ρ := lowerWindow a
  let μ := originalHigh D rv
  let γ := stdGaussian X
  let ν := retained D E
  let κ := K D rv
  let c := D.retainedMass
  let : IsFiniteMeasure ρ := by unfold ρ lowerWindow; infer_instance
  let : IsProbabilityMeasure ν := rv.retainedProb
  let : IsMarkovKernel κ := rv.unitSpareMarkov
  let : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (ν ⊗ₘ observe κ (absoluteGain c v))
    infer_instance
  let S : Arg D→Op := tapeBlock κ c v
  let L : Arg D→Op := fun q=>χ q.1 • S q
  let B : High D→Op→L[ℝ]ℝ := fun z=>
    (innerSL ℝ (A z.1)).comp (ContinuousLinearMap.apply ℝ X (highU D t rv z))
  obtain ⟨hc,hc'⟩ := retained_mass_bounds D
  have hFour : Integrable (fun q : Arg D=>‖S q‖^4) (ρ.prod (μ.prod γ)) :=
    V0808MixedT4RawMatrixTape.joint ν κ hc hc' ha hv
  have hLm : StronglyMeasurable L :=
    (hχ.comp measurable_fst).stronglyMeasurable.smul (tapeBlock_stronglyMeasurable κ c v)
  have hL : Integrable L (ρ.prod (μ.prod γ)) := by
    refine ((integrable_const (1:ℝ)).add hFour).mono' hLm.aestronglyMeasurable (ae_of_all _ ?_)
    intro q
    change ‖χ q.1 • S q‖≤1+‖S q‖^4
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hχB q.1).1]
    calc
      _ ≤ ‖S q‖ := mul_le_of_le_one_left (norm_nonneg _) (hχB q.1).2
      _ ≤ _ := by
        rcases le_total ‖S q‖ 1 with h|h
        · exact h.trans (le_add_of_nonneg_right (by positivity))
        · have h4 : ‖S q‖≤‖S q‖^4 := by
            calc
              ‖S q‖ = ‖S q‖*1 := (mul_one _).symm
              _ ≤ ‖S q‖*‖S q‖^3 :=
                mul_le_mul_of_nonneg_left (one_le_pow₀ h) (norm_nonneg _)
              _ = ‖S q‖^4 := by ring
          exact h4.trans (le_add_of_nonneg_left zero_le_one)
  have hPair (q : Arg D) : B q.2.1 (L q)=payoff D t rv A χ q := by
    unfold B L S payoff
    change inner ℝ (A q.2.1.1) (χ q.1 • (tapeBlock κ c v q (highU D t rv q.2.1)))=_
    rw [real_inner_smul_right]
  have hTest : Integrable (fun q : Arg D=>B q.2.1 (L q)) (ρ.prod (μ.prod γ)) :=
    hRaw.congr (ae_of_all _ fun q=>(hPair q).symm)
  have hF := (V0808MixedT4RawFubini.unbounded_payoff ρ μ γ L B hL hTest).2
  have hLift : Integrable (L ∘ exchange) (μ.prod (ρ.prod γ)) :=
    ((exchange_preserving ρ μ γ).integrable_comp_emb exchange.measurableEmbedding).2 hL
  have hSection := hLift.prod_right_ae
  have hAverage : upperAverage ρ γ L =ᵐ[μ]
      fun z=>physicalClockOperator (κ z.1) χ c a (a+1) v z.2 := by
    filter_upwards [hSection] with z hz
    let J : ℝ×X→Op := fun q=>L (q.1,(z,q.2))
    let M : ℝ×X→Mat := fun q=>physicalClockMatrixKernel (κ z.1) χ c v (q.1,(z.2,q.2))
    have hJ : Integrable J (ρ.prod γ) := hz
    have hM : toCoordinates (I:=Fin d) ∘ J=M := by
      funext q
      change toCoordinates (χ q.1 • tapeBlock κ c v (q.1,(z,q.2)))=M q
      unfold tapeBlock rawBlock M physicalClockMatrixKernel
      rw [map_smul,toCoordinates_toOperator]
    have hI : Integrable M (ρ.prod γ) := hM ▸ (toCoordinates (I:=Fin d)).integrable_comp hJ
    change (∫ q,J q ∂ρ.prod γ)=toOperator (∫ q,M q ∂ρ.prod γ)
    rw [←(toOperator (I:=Fin d)).integral_comp_comm hI]
    apply integral_congr_ae
    exact ae_of_all _ fun q=>by
      have hq := congrFun hM q
      change toCoordinates (J q)=M q at hq
      change J q=toOperator (M q)
      exact (VisitMatrixCoordinates.toOperator_toCoordinates (J q)).symm.trans
        (congrArg (toOperator (I:=Fin d)) hq)
  have hSel : selected D E t a v χ =ᵐ[μ]
      fun z=>physicalClockOperator (κ z.1) χ c a (a+1) v z.2 := by
    let P := fun r : Ret D=>∀ o,
      selected D E t a v χ (r,o)=physicalClockOperator (κ r) χ c a (a+1) v o
    have hNative : ∀ᵐ r ∂ν,P r :=
      selected_eq D hξ hpaths ht ha E he rv χ hχ (fun p=>(hχB p).1)
    have hFst : μ.map Prod.fst=ν := by
      change (ν ⊗ₘ observe κ (absoluteGain c v)).map Prod.fst=ν
      exact Measure.fst_compProd _ _
    have hMapped : ∀ᵐ r ∂μ.map Prod.fst,P r := by rw [hFst]; exact hNative
    have hLiftSel := ae_of_ae_map (μ:=μ) measurable_fst.aemeasurable hMapped
    exact hLiftSel.mono fun z hz=>hz z.2
  apply congrArg Neg.neg
  calc
    _ = ∫ p,∫ z : High D×X,B z.1 (L (p,z)) ∂μ.prod γ ∂ρ := by
      apply integral_congr_ae
      exact ae_of_all _ fun p=>integral_congr_ae (ae_of_all _ fun z=>(hPair (p,z)).symm)
    _ = ∫ z,B z (upperAverage ρ γ L z) ∂μ := hF.symm
    _ = _ := integral_congr_ae
      ((hAverage.trans hSel.symm).mono fun z hz=>by
        change B z (upperAverage ρ γ L z)=B z (selected D E t a v χ z)
        rw [hz])

end
end ColdStartV13.V0808MixedT4SignedUpper
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedUpper.actual
