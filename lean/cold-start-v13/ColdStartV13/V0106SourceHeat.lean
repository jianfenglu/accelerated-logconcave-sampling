import ColdStartV13.V0106SeedPrior
import ColdStartV13.KineticPreNoiseGibbsRef
import ColdStartV13.KineticUnitReference
import ColdStartV13.KineticSourceHeatRule
import ColdStartV13.KineticRetainedFisherMatch
import ColdStartV13.ComparisonEntropySchedule
import ColdStartV13.KineticActualHistoryAveragingCore
import ColdStartV13.V0903QuantitativeRefreshLengths
import ColdStartV13.V13PosteriorForce
import ColdStartV13.StandardAxiomAudit

/-! The original retained-scalar heat charge and its average on the genuine
history. This narrow dependency list does not import the positive-history
native signed comparison, which is not a premise of the conditional heat rule. -/
namespace ColdStartV13.V0106SourceHeat
open Set Filter MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open VisitArrayConditioning ComparisonTableTree ScheduledComparisonLaw RandomLengthDisintegration PhysicalLengthReplay KineticLengthHistoryLaw
open V0903QuantitativeRefreshLengths KineticCanonicalFisherHistory KineticSourceHeatRule KineticRetainedFisherMatch SourcePhaseFisher
open KineticSourcePhaseClock KineticPhaseEntropyBudget ComparisonEndpointKernels ComparisonPhaseMeasurable ComparisonEntropySchedule KernelEntropyMeasurable
open HeatTail HeatEndpoint HeatLawSemigroup GibbsCurvature ScoreAlgebra ClockScheduledHstarPrice KineticUnitReference ModerateInitializationEntropy
open VisitImpulseNativeRootAvLog V0106NativeSourceEntropy KineticActualHistoryAveraging
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory RealInnerProductSpace
open private ColdStartV13.V13PosteriorForce.scaled_strongConvexOn from ColdStartV13.V13PosteriorForce
open SourceScheduledFisher
noncomputable section
-- The next two private proofs are the exact realized-Fisher witnesses from
-- KineticCanonicalFisherHistory. Keeping just this input local avoids loading
-- that module's unrelated later marginal-domination and full-history proofs.
section
variable {p d : ℕ} {q L : ℝ}

private theorem retainedPositionScore_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure (E×E)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : μ = ν) (b ξ : ℝ) (V : E→ℝ) :
    retainedPositionScore μ b ξ V = retainedPositionScore ν b ξ V := by
  subst ν
  rfl

private theorem canonicalFisher_succ_realized (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (V : Space d→ℝ) (j : ℕ) (h : ℕ→ℝ×ℝ) :
    canonicalFisher F n ξ V (j+1) (pastLengths (j+1) h) =
      ∫ z : Space d×Space d, ‖retainedPositionScore (scheduledPreNoise F n ξ h j)
        (length (h j).1 (h j).2) ξ V z‖^2 ∂(phaseLaw F n ξ h (j+1)) := by
  let a := (pastLengths j h,PhysicalLengthReplay.observedLengths h j)
  have ha : a.2/2 = length (h j).1 (h j).2 := historyLength_half_eq j h
  have hb : 0 < a.2/2 := by rw [ha]; exact length_pos _ _
  have hAg := parameterScore_agrees F n ξ j V a hb
  have hP : parameterPhase F n ξ j a = phaseLaw F n ξ h (j+1) :=
    parameterPhase_apply_realized F n ξ j h
  have hN : preNoiseKernel F n ξ j a = scheduledPreNoise F n ξ h j := preNoiseKernel_apply_realized F n ξ j h
  have hInt := integral_congr_ae (hAg.mono fun _ e => congrArg (fun x : Space d => ‖x‖^2) e)
  change parameterFisher F n ξ j V a = _
  unfold parameterFisher
  rw [hInt]
  rw [retainedPositionScore_congr _ _ hN,ha,hP]

end

variable {d : ℕ} [Nontrivial (Space d)]
/-- Exact conditional heat law at every supported scalar and every actual
realized prefix, including the initial one. -/
theorem retained (C : Data d) (n : ℕ) {ξ : ℝ} (hξ : 0≤ξ)
    (h : ℕ→ℝ×ℝ) (j : ℕ) {s : ℝ} (hs : s∈Ico (1/32:ℝ) (1/16)) :
    letI : IsProbabilityMeasure (ref C) := prior_probability C
    let V := J (scaledPotential C.U C.a)
    let a := (pastLengths j h,s)
    let H := sourcePhaseEntropy C.frame n ξ (j+1) (gibbs V) (appendScalar j a)
    let A := preNoiseEntropy C.frame n ξ (ref C) j a
    let R := sourceRegularizer C.frame n ξ V (1/32) (j+1) (appendScalar j a)
    A<⊤ → H<⊤ ∧ 0≤R ∧ R≤A.toReal-H.toReal := by
  intro V a₀ H A R ha
  let : IsProbabilityMeasure (ref C) := prior_probability C
  let F := C.frame
  let W := scaledPotential C.U C.a
  let π := ref C
  let ρ := gibbs V
  let ell : ℝ := 1/32
  let b := fun s : ℝ=>s/2
  let k := pastLengths j h
  let a := fun t : ℝ=>(k,t)
  let k' := fun t : ℝ=>appendScalar j (a t)
  let As := fun t=>(preNoiseEntropy F n ξ π j (a t)).toReal
  let Hxout := fun t=>sourcePositionEntropy F n ξ (j+1) ρ (k' t)
  let Kout := fun t=>sourceMomentumEntropy F n ξ (j+1) ρ (k' t)
  let Rout := fun t=>sourceRegularizer F n ξ V ell (j+1) (k' t)
  have hell : 0<ell := by norm_num [ell]
  have hW : Continuous W := C.hU.continuous.comp (continuous_id.const_smul (Real.sqrt C.a))
  have hi : Integrable (fun x => Real.exp (-W x)) volume :=
    scaled_integrable C.pars.1 (gibbs_integrable_of_mode
      (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode)
  have hsc : StrongConvexOn univ (C.a*C.κ⁻¹) W :=
    ColdStartV13.V13PosteriorForce.scaled_strongConvexOn C.pars.1.le C.hsc
  have hα := mul_pos C.pars.1 (inv_pos.mpr (zero_lt_one.trans_le C.hk))
  obtain ⟨hV,hIV,_,_,_,hTarget⟩ := actual_unit_reference hW hi hα hsc
  let : IsProbabilityMeasure ρ := gibbs_probability hIV
  obtain ⟨h',hh',hs'⟩ := exists_realized_fresh_scalar j h hs
  have hk' : pastLengths j h' = k := hh'
  have ha' : (pastLengths j h',observedLengths h' j) = a s := Prod.ext hk' hs'
  have haNext : pastLengths (j+1) h' = k' s := by
    rw [← next_prefix,ha']
  have hb' : length (h' j).1 (h' j).2 = b s := by
    have hh := historyLength_half_eq j h'
    change observedLengths h' j/2 = _ at hh
    rw [hs'] at hh
    exact hh.symm
  have hbB : ell/2 ≤ b s ∧ b s ≤ ell :=
    ⟨by dsimp [ell,b]; linarith [hs.1],by dsimp [ell,b]; linarith [hs.2]⟩
  have hbP : 0 < b s := (div_pos hell (by norm_num : (0:ℝ)<2)).trans_le hbB.1
  have hb_le : b s ≤ (1:ℝ) := hbB.2.trans (by norm_num [ell])
  have hb1 : (b s)^2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ hbP.le (by norm_num : (0:ℝ) ≤ 1)).2 hb_le
  have hbRef : b s ∈ Icc (1/64:ℝ) (1/32) := by
    constructor
    · have hb := hbB.1; norm_num [ell] at hb ⊢; exact hb
    · simpa only [ell] using hbB.2
  obtain ⟨U,m₁,L₁,hm₁,hmL₁,hU,hSC₁,hIU,hLip₁,hP₁,hLaw⟩ := KineticPreNoiseGibbsRef.preshifted_source_reference hW hi hα hsc hbRef
  let ρ₀ := heatLaw π (1-(b s)^2)
  let : IsProbabilityMeasure ρ₀ := isProbabilityMeasure_heatLaw π _
  let Δ := phaseLaw F n ξ h' (j+1)
  let Λ := actualShiftedPhase F n ξ h' j
  let : IsProbabilityMeasure Δ := (phaseLaw_hasMoment F n ξ h' (j+1)).1
  have hρ : heatLaw ρ₀ ((b s)^2) = ρ := by
    unfold ρ₀
    rw [heatLaw_add π (sub_nonneg.mpr hb1) (sq_nonneg _)]
    rw [sub_add_cancel]
    exact hTarget
  have hAs : preNoiseEntropy F n ξ π j (a s) = klDiv Λ (ρ₀.prod (stdGaussian (Space d))) := by
    have htime : (observedLengths h' j)/2=b s := (historyLength_half_eq j h').trans hb'
    rw [← ha']
    unfold preNoiseEntropy
    rw [preNoiseReference_apply,htime]
    exact congrArg (fun β=>klDiv β (ρ₀.prod (stdGaussian (Space d)))) (preNoiseKernel_apply_realized F n ξ j h')
  have hAf : klDiv Λ (((gibbs U)).prod (stdGaussian (Space d))) ≠ ⊤ := by
    change ρ₀ = gibbs U at hLaw
    rw [← hLaw,← hAs]
    exact ne_of_lt ha
  have hQeq : heatLaw (gibbs U) ((b s)^2) = ρ := by rw [← hLaw]; exact hρ
  have hRphys := actual_phase_heat_rule F n hξ h' j hell.le hU.continuous hIU
    hm₁.le hSC₁ (hb'.symm ▸ hbB.1) hAf
  have hDpi : klDiv Δ ((heatLaw (gibbs U) ((length (h' j).1 (h' j).2)^2)).prod (stdGaussian (Space d))) ≤
      klDiv Λ ((gibbs U).prod (stdGaussian (Space d))) := (le_add_right (le_refl _)).trans hRphys.2
  rw [hb',hQeq] at hDpi
  have hΔFin : klDiv Δ (ρ.prod (stdGaussian (Space d))) ≠ ⊤ := ne_top_of_le_ne_top hAf hDpi
  have hHmatch : sourcePhaseEntropy F n ξ (j+1) ρ (k' s) = klDiv Δ (ρ.prod (stdGaussian (Space d))) := by
    rw [← haNext,sourcePhaseEntropy,pastKernel_eq_frozenPhase]
  have hXmatch : Hxout s = (klDiv Δ.fst ρ).toReal := by
    change sourcePositionEntropy F n ξ (j+1) ρ (k' s) = _
    rw [← haNext,sourcePositionEntropy,pastKernel_eq_frozenPhase]
  have hKmatch : Kout s = (klDiv Δ (Δ.fst.prod (stdGaussian (Space d)))).toReal := by
    rw [(phase_conditional_entropy_eq Δ ρ (stdGaussian (Space d)) hΔFin).2.2]
    change (sourcePhaseEntropy F n ξ (j+1) ρ (k' s)).toReal-Hxout s = _
    rw [hHmatch,hXmatch]
  have hHsum : (klDiv Δ (ρ.prod (stdGaussian (Space d)))).toReal = Hxout s+Kout s := by
    change (klDiv Δ (ρ.prod (stdGaussian (Space d)))).toReal = Hxout s+
      ((sourcePhaseEntropy F n ξ (j+1) ρ (k' s)).toReal-Hxout s)
    rw [hHmatch]; ring
  have hRt : Rout s ≤ As s-(Hxout s+Kout s) := by
    have hh := source_retained_regularizer_le_gap F n hξ h' j hell.le hU.continuous hIU
      hV.continuous hIV hm₁.le hSC₁ (hb'.symm ▸ hbB.1) (hb'.symm ▸ hQeq) hAf
    have hGibbs : ρ₀ = gibbs U := hLaw
    have hAsSch : preNoiseEntropy F n ξ π j (a s) =
      klDiv (SourceScheduledFisher.scheduledPreNoise F n ξ h' j)
        (ρ₀.prod (stdGaussian (Space d))) := hAs
    rw [hb'] at hh
    change ell^2/128*(∫ z : Space d×Space d,
      ‖retainedPositionScore (SourceScheduledFisher.scheduledPreNoise F n ξ h' j)
        (b s) ξ V z‖^2 ∂Δ)+ξ*(klDiv Δ (Δ.fst.prod (stdGaussian (Space d)))).toReal ≤
      (klDiv (SourceScheduledFisher.scheduledPreNoise F n ξ h' j)
        ((gibbs U).prod (stdGaussian (Space d)))).toReal-
        (klDiv Δ (ρ.prod (stdGaussian (Space d)))).toReal at hh
    rw [← hGibbs,← hAsSch,hHsum] at hh
    unfold Rout sourceRegularizer
    rw [← haNext,canonicalFisher_succ_realized F n ξ V j h',haNext]
    change ell^2/128*(∫ z : Space d×Space d,
      ‖retainedPositionScore (SourceScheduledFisher.scheduledPreNoise F n ξ h' j)
        (length (h' j).1 (h' j).2) ξ V z‖^2 ∂Δ)+ξ*Kout s ≤ _
    rw [hKmatch] at hh
    rw [hKmatch,hb']
    exact hh
  have h₀K : 0 ≤ Kout s := hKmatch.symm ▸ ENNReal.toReal_nonneg
  have h₀I : 0 ≤ canonicalFisher F n ξ V (j+1) (k' s) := canonicalFisher_nonneg _ _ _ _ _ _
  refine ⟨lt_top_iff_ne_top.mpr (hHmatch.trans_ne hΔFin),?_,?_⟩
  · change 0≤Rout s
    unfold Rout sourceRegularizer
    positivity
  · change Rout s ≤ As s-(sourcePhaseEntropy F n ξ (j+1) ρ (k' s)).toReal
    rw [hHmatch,hHsum]
    exact hRt

/-- The pointwise heat bound supplies the required integrability of the
outgoing phase and regularizer; it is not assumed when integrating the loss. -/
theorem averaged (C : Data d) (n : ℕ) {ξ : ℝ} (hξ : 0≤ξ)
    (h : ℕ→ℝ×ℝ) (j : ℕ) :
    letI : IsProbabilityMeasure (ref C) := prior_probability C
    let V := J (scaledPotential C.U C.a)
    let a := fun s : ℝ=>(pastLengths j h,s)
    let H := fun s=>sourcePhaseEntropy C.frame n ξ (j+1) (gibbs V) (appendScalar j (a s))
    let A := fun s=>preNoiseEntropy C.frame n ξ (ref C) j (a s)
    let R := fun s=>sourceRegularizer C.frame n ξ V (1/32) (j+1) (appendScalar j (a s))
    (∫⁻ s,A s ∂lengthScalarLaw)≠⊤ →
    Integrable R lengthScalarLaw ∧ Integrable (fun s=>(H s).toReal) lengthScalarLaw ∧
    (∫ s,R s ∂lengthScalarLaw) ≤
      (∫ s,(A s).toReal ∂lengthScalarLaw)-(∫ s,(H s).toReal ∂lengthScalarLaw) := by
  intro V a H A R hA
  let : IsProbabilityMeasure (ref C) := prior_probability C
  let F := C.frame
  let k' := fun s=>appendScalar j (a s)
  have hmK : Measurable k' := (appendScalar_measurePreserving j).measurable.comp
    (measurable_const.prodMk measurable_id)
  have hAM : Measurable A := (preNoiseEntropy_measurable F n ξ (ref C) j).comp
    (measurable_const.prodMk measurable_id)
  let W := scaledPotential C.U C.a
  have hW : Continuous W := C.hU.continuous.comp (continuous_id.const_smul (Real.sqrt C.a))
  have hi : Integrable (fun x => Real.exp (-W x)) volume :=
    scaled_integrable C.pars.1 (gibbs_integrable_of_mode
      (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode)
  have hsc : StrongConvexOn univ (C.a*C.κ⁻¹) W :=
    ColdStartV13.V13PosteriorForce.scaled_strongConvexOn C.pars.1.le C.hsc
  obtain ⟨hV,hIV,_,_,_,_⟩ := actual_unit_reference hW hi
    (mul_pos C.pars.1 (inv_pos.mpr (zero_lt_one.trans_le C.hk))) hsc
  let : IsProbabilityMeasure (gibbs V) := gibbs_probability hIV
  have hHM : Measurable H := (sourcePhaseEntropy_measurable F n ξ (j+1) (gibbs V)).comp hmK
  have coreRM : Measurable (sourceRegularizer F n ξ V (1/32) (j+1)) := by
    unfold sourceRegularizer
    exact (measurable_const.mul (canonicalFisher_measurable F n ξ hV (j+1))).add
      (measurable_const.mul (sourceMomentumEntropy_measurable F n ξ (j+1) (gibbs V)))
  have hRM : Measurable R := coreRM.comp hmK
  have hiA := integrable_toReal_of_lintegral_ne_top hAM.aemeasurable hA
  have hgood : ∀ᵐ s ∂lengthScalarLaw, 0≤R s ∧ R s≤(A s).toReal-(H s).toReal := by
    filter_upwards [fresh_scalar_supported,ae_lt_top hAM hA] with s hs ha
    exact (retained C n hξ h j hs ha).2
  have hiR : Integrable R lengthScalarLaw := hiA.mono' hRM.aestronglyMeasurable (by
    filter_upwards [hgood] with s hs
    rw [Real.norm_of_nonneg hs.1]
    exact hs.2.trans (sub_le_self _ ENNReal.toReal_nonneg))
  have hiH : Integrable (fun s=>(H s).toReal) lengthScalarLaw := hiA.mono'
    hHM.ennreal_toReal.aestronglyMeasurable (by
      filter_upwards [hgood] with s hs
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      linarith only [hs.1,hs.2])
  refine ⟨hiR,hiH,?_⟩
  rw [← integral_sub hiA hiH]
  exact integral_mono_ae hiR (hiA.sub hiH) (hgood.mono fun _ hs=>hs.2)


end
end ColdStartV13.V0106SourceHeat

#assert_standard_axioms ColdStartV13.V0106SourceHeat.averaged
#print axioms ColdStartV13.V0106SourceHeat.averaged
