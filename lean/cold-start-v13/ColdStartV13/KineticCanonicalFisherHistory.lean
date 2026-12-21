import ColdStartV13.StandardAxiomAudit
import ColdStartV13.KineticCanonicalFisherHistoryCore
import ColdStartV13.ComparisonPhaseMeasurable
import ColdStartV13.SourceScheduledFisher
import ColdStartV13.SourceSeedFisher
import ColdStartV13.ExactLMCMixing
import ColdStartV13.KineticSourceHistoryParam

/-! A measurable canonical source Fisher functional at every phase: at the
seed the actual Gaussian position score; at later stages the actual post-OU
conditional score used by both heat and shift estimates. -/
namespace ColdStartV13.KineticCanonicalFisherHistory
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.RandomLengthDisintegration
open ColdStartV13.ComparisonPhaseMeasurable ColdStartV13.ComparisonEndpointKernels
open ColdStartV13.SourceGibbsInvariant ColdStartV13.SourceScheduledFisher
open ColdStartV13.SourcePlaneMomentUse ColdStartV13.SourcePhaseFisher ColdStartV13.SourceShiftedPlane
open ColdStartV13.KineticSourceHistoryParam ColdStartV13.ExactLMCMixing
open ColdStartV13.HeatPosteriorUpper ColdStartV13.GibbsCurvature ColdStartV13.EntropyJacobian
open scoped ENNReal ProbabilityTheory MeasureTheory NNReal
noncomputable section

variable {p d : ℕ} {q L : ℝ}

private theorem retainedPositionScore_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure (E×E)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : μ = ν) (b ξ : ℝ) (V : E→ℝ) :
    retainedPositionScore μ b ξ V = retainedPositionScore ν b ξ V := by
  subst ν
  rfl

theorem canonicalFisher_succ_realized (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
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

/-- Explicit source inequality replacing the marginal score term of the
crossed plane by the predictable canonical input phase Fisher. -/
theorem canonicalFisher_dominates_marginal (F : Frame p q L (Space d)) (n : ℕ)
    {ξ : ℝ} (hξ : 0 < ξ) (j : ℕ) (h : ℕ→ℝ×ℝ)
    {U V : Space d→ℝ} (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V)
    (hIU : Integrable (fun x => Real.exp (-U x)) volume)
    (hIV : Integrable (fun x => Real.exp (-V x)) volume)
    (hTail : DensityTail (normalizedDensity U))
    (hUeq : gibbs U = (phaseLaw F n ξ h j).fst)
    {C : NNReal} (hLip : LipschitzWith C (fderiv ℝ V)) :
    (∫ x, ‖gradient V x-gradient U x‖^2 ∂(gibbs U)) ≤
      canonicalFisher F n ξ V j (pastLengths j h) := by
  have hF := (actual_fisher_finite hU hV hIU hTail hLip).2.2
  rw [← hF]
  cases j with
  | zero =>
    let γ := stdGaussian (Space d)
    have hphase : phaseLaw F n ξ h 0 = γ.prod γ := rfl
    have hUγ : gibbs U = γ := by rw [hUeq,hphase,Measure.fst_prod]
    have hUeq' : gibbs U = gibbs (quadratic 1) := hUγ.trans gaussian_eq_gibbs_quadratic
    have hqCont : Continuous (quadratic (E:=Space d) 1) := by unfold quadratic; fun_prop
    have he := source_gibbsFisher_invariant hU.continuous hqCont hIU
      (quadratic_integrable (E:=Space d) one_pos) hUeq' V (gibbs U)
    rw [he,hUγ]
    exact le_rfl
  | succ j =>
    rw [canonicalFisher_succ_realized F n ξ V j h]
    have hh := (scheduled_source_positionFisher F n hξ h j hU.continuous hV hIU hIV hUeq hLip).2.1
    rwa [← hUeq] at hh

end
end ColdStartV13.KineticCanonicalFisherHistory

#print axioms ColdStartV13.KineticCanonicalFisherHistory.canonicalFisher_dominates_marginal

#assert_standard_axioms ColdStartV13.KineticCanonicalFisherHistory.canonicalFisher_succ_realized
#assert_standard_axioms ColdStartV13.KineticCanonicalFisherHistory.canonicalFisher_dominates_marginal
