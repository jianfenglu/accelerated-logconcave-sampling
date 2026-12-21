import ColdStartV13.VisitRefreshedJointScore
import ColdStartV13.VisitTerminalScheduledSourceEntropy
import ColdStartV13.KineticActualHistoryAveragingCore
import ColdStartV13.SourceScheduledFisher
import ColdStartV13.ModerateInitializationEntropy

/-! Identification of the spatial Fisher read from the original joint Haar
density with the executable's predictable, unsmoothed-momentum source Fisher.
The integral form below is definitionally the terminal squared rms of its
intrinsic position score. No finite precision limit is involved. -/
namespace ColdStartV13.V0903OriginalFisherMatch
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitTerminalSourceRelativeDensity (dens unpack original)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.ComparisonTableTree (Frame)
open ColdStartV13.RandomLengthDisintegration (pastLengths)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw length length_pos)
open ColdStartV13.SourceScheduledFisher (scheduledPreNoise)
open ColdStartV13.ComparisonMomentStep (noisyPhase)
open ColdStartV13.SourcePhaseFisher (retainedPositionScore)
open ColdStartV13.KineticCanonicalFisherHistory (canonicalFisher)
open ColdStartV13.KineticActualHistoryAveraging (sourceRegularizer sourceMomentumEntropy)
open ColdStartV13.ComparisonPhaseMeasurable
open ColdStartV13.ComparisonEndpointKernels (preNoiseKernel preNoiseKernel_apply_realized)
open scoped ENNReal Gradient RealInnerProductSpace
noncomputable section

variable {d rows : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "S" => X × X

/-- The exact formula of VisitTerminalSourcePositionFisher.intrinsic, expanded
to keep its elementary definition independent of the terminal price estimates. -/
abbrev spatial (P : Joint X → ℝ) (V : X → ℝ) (z : S) : X :=
  (toDual ℝ X).symm ((fderiv ℝ (Real.log ∘ dens P) z).comp (ContinuousLinearMap.inl ℝ _ _))+
    gradient V z.1

theorem pointwise (F : Frame rows q L X) (n : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (hist : ℕ → ℝ×ℝ) (j : ℕ) (P : Joint X → ℝ)
    (hP : ContDiff ℝ 2 P) (pP : ∀x,0<P x) (V : X → ℝ)
    (hD : (phaseLaw F n ξ hist (j+1)).map (WithLp.toLp 2)=densityLaw volume P) :
    spatial P V =ᵐ[phaseLaw F n ξ hist (j+1)]
      retainedPositionScore (scheduledPreNoise F n ξ hist j) (length (hist j).1 (hist j).2) ξ V := by
  let Q := scheduledPreNoise F n ξ hist j
  have hd := original _ P hP.continuous hD
  rw [VisitTerminalSourceEntropyFinite.haar_product] at hd
  have pd : Differentiable ℝ (dens P) :=
    (hP.differentiable (by norm_num)).comp (unpack d).symm.differentiable
  have tested := VisitRefreshedJointScore.physical_joint_tested_score Q (length_pos _ _) hξ pd
    (fun x=>pP ((unpack d).symm x)) hd
  filter_upwards [tested] with z hz
  apply ext_inner_right ℝ
  intro w
  rw [spatial,inner_add_left,toDual_symm_apply]
  change fderiv ℝ (fun y=>Real.log (dens P y)) z (w,0)+_ = _
  rw [hz w 0,inner_zero_right,add_zero]
  exact (inner_add_left _ _ _).symm

private theorem retained_congr (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (e : μ=ν) (b ξ : ℝ) (V : X→ℝ) :
    retainedPositionScore μ b ξ V=retainedPositionScore ν b ξ V := by subst ν; rfl

/-- Exact old Fisher, on the same history and at momentum gain one. -/
theorem actual (F : Frame rows q L X) (n : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (hist : ℕ → ℝ×ℝ) (j : ℕ) (P : Joint X → ℝ)
    (hP : ContDiff ℝ 2 P) (pP : ∀x,0<P x) (V : X → ℝ)
    (hD : (phaseLaw F n ξ hist (j+1)).map (WithLp.toLp 2)=densityLaw volume P) :
    (∫ z,‖spatial P V z‖^2 ∂phaseLaw F n ξ hist (j+1))=
      canonicalFisher F n ξ V (j+1) (pastLengths (j+1) hist) := by
  let a := (pastLengths j hist,PhysicalLengthReplay.observedLengths hist j)
  have ha := historyLength_half_eq j hist
  have hb : 0<a.2/2 := by rw [show a.2/2=_ from ha]; exact length_pos _ _
  have hAg := parameterScore_agrees F n ξ j V a hb
  have he := integral_congr_ae (hAg.mono fun _ e=>congrArg (fun x:X=>‖x‖^2) e)
  have hf := pointwise F n hξ hist j P hP pP V hD
  have hN : preNoiseKernel F n ξ j a = scheduledPreNoise F n ξ hist j := preNoiseKernel_apply_realized F n ξ j hist
  change _=parameterFisher F n ξ j V a
  unfold parameterFisher
  rw [he,retained_congr _ _ hN,
    parameterPhase_apply_realized F n ξ j hist,show a.2/2=_ from ha]
  exact integral_congr_ae (hf.mono fun _ e=>congrArg (fun x:X=>‖x‖^2) e)

/-- Same reference potential, not a separate heat smoothing for the source. -/
theorem reference (W : X → ℝ) :
    GaussianConvolution.smoothedPotential (GibbsCurvature.gibbs W) 1 = ModerateInitializationEntropy.J W := by
  symm
  funext x
  unfold ModerateInitializationEntropy.J GaussianConvolution.smoothedPotential HeatEquation.density
    HeatEquation.prefactor HeatEquation.normalizer HeatEquation.weight
  simp only [one_pow,norm_sub_rev]

/-- With the paper's length constant, the coefficient of the actual Fisher
inside R is exactly 1/131072. -/
theorem regularizer (F : Frame rows q L X) (n : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (hist : ℕ → ℝ×ℝ) (j : ℕ) (P : Joint X → ℝ)
    (hP : ContDiff ℝ 2 P) (pP : ∀x,0<P x) (W : X → ℝ)
    (hD : (phaseLaw F n ξ hist (j+1)).map (WithLp.toLp 2)=densityLaw volume P) :
    let V := ModerateInitializationEntropy.J W
    let J₀ := GaussianConvolution.smoothedPotential (GibbsCurvature.gibbs W) 1
    let hist' := pastLengths (j+1) hist
    sourceRegularizer F n ξ V (1/32) (j+1) hist' =
      (∫ z,‖spatial P J₀ z‖^2 ∂phaseLaw F n ξ hist (j+1))/131072+
        ξ*sourceMomentumEntropy F n ξ (j+1) (GibbsCurvature.gibbs V) hist' := by
  dsimp only
  rw [reference W,actual F n hξ hist j P hP pP _ hD]
  unfold sourceRegularizer
  ring


/-- The ENNReal price used by the terminal production rows is bounded by
exactly the scheduled R, with no entropy-positivity premise. -/
theorem price (F : Frame rows q L X) (n : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (hist : ℕ → ℝ×ℝ) (j : ℕ) (P : Joint X → ℝ)
    (hP : ContDiff ℝ 2 P) (pP : ∀x,0<P x) (W : X → ℝ)
    (hW : Integrable (fun x=>Real.exp (-W x)) volume)
    (hD : (phaseLaw F n ξ hist (j+1)).map (WithLp.toLp 2)=densityLaw volume P) :
    let V := ModerateInitializationEntropy.J W
    let J₀ := GaussianConvolution.smoothedPotential (GibbsCurvature.gibbs W) 1
    let hist' := pastLengths (j+1) hist
    let I := ENNReal.ofReal (∫ z,‖spatial P J₀ z‖^2 ∂phaseLaw F n ξ hist (j+1))
    I.toReal=canonicalFisher F n ξ V (j+1) hist' ∧
      I.toReal≤131072*sourceRegularizer F n ξ V (1/32) (j+1) hist' := by
  intro V J₀ hist' I
  let μ := GibbsCurvature.gibbs W
  let : IsProbabilityMeasure μ := GibbsCurvature.gibbs_probability hW
  have htarget : HeatTail.heatLaw μ 1 = GibbsCurvature.gibbs V :=
    (ModerateInitializationEntropy.heat_potential_density hW).2.2
  have bound := (VisitTerminalScheduledSourceEntropy.actual F n hξ hist j μ).2
  rw [htarget] at bound
  have k : 0≤sourceMomentumEntropy F n ξ (j+1) (GibbsCurvature.gibbs V) hist' := by
    unfold sourceMomentumEntropy KineticActualHistoryAveraging.sourcePhaseEntropy
      KineticActualHistoryAveraging.sourcePositionEntropy
    rw [show hist'=pastLengths (j+1) hist from rfl,RandomLengthDisintegration.pastKernel_eq_frozenPhase]
    exact bound
  have idI : I.toReal=canonicalFisher F n ξ V (j+1) hist' := by
    change (ENNReal.ofReal _).toReal=_
    rw [ENNReal.toReal_ofReal (integral_nonneg (fun z=>sq_nonneg _))]
    rw [show J₀=V from reference W]
    exact actual F n hξ hist j P hP pP V hD
  refine ⟨idI,?_⟩
  rw [idI]
  unfold sourceRegularizer
  linarith only [mul_nonneg hξ.le k]

end
end ColdStartV13.V0903OriginalFisherMatch

#assert_standard_axioms ColdStartV13.V0903OriginalFisherMatch.pointwise
#assert_standard_axioms ColdStartV13.V0903OriginalFisherMatch.actual
#assert_standard_axioms ColdStartV13.V0903OriginalFisherMatch.reference
#assert_standard_axioms ColdStartV13.V0903OriginalFisherMatch.regularizer

#assert_standard_axioms ColdStartV13.V0903OriginalFisherMatch.price
#print axioms ColdStartV13.V0903OriginalFisherMatch.pointwise
#print axioms ColdStartV13.V0903OriginalFisherMatch.price
