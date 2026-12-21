import ColdStartV13.V0903OriginalFisherMatch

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


/-- The native ENNReal tail debit's TWO components give precisely the
same current scheduled regularizer, including the exact old momentum KL. -/
theorem two (F : Frame rows q L X) (n : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (hist : ℕ → ℝ×ℝ) (j : ℕ) (P : Joint X → ℝ)
    (hP : ContDiff ℝ 2 P) (pP : ∀x,0<P x) (W : X → ℝ)
    (hW : Integrable (fun x=>Real.exp (-W x)) volume)
    (hD : (phaseLaw F n ξ hist (j+1)).map (WithLp.toLp 2)=densityLaw volume P) :
    let Λ := phaseLaw F n ξ hist (j+1)
    let ν := HeatTail.heatLaw (GibbsCurvature.gibbs W) 1
    let V := ModerateInitializationEntropy.J W
    let J₀ := GaussianConvolution.smoothedPotential (GibbsCurvature.gibbs W) 1
    let hist' := pastLengths (j+1) hist
    let I := ENNReal.ofReal (∫ z,‖spatial P J₀ z‖^2 ∂Λ)
    let K := ENNReal.ofReal ((InformationTheory.klDiv Λ (ν.prod (stdGaussian X))).toReal-
      (InformationTheory.klDiv Λ.fst ν).toReal)
    (1/32:ℝ)^2/128*I.toReal+ξ*K.toReal=sourceRegularizer F n ξ V (1/32) (j+1) hist' := by
  intro Λ ν V J₀ hist' I K
  let : IsProbabilityMeasure (GibbsCurvature.gibbs W) := GibbsCurvature.gibbs_probability hW
  have hf := (price F n hξ hist j P hP pP W hW hD).1
  have hk := (VisitTerminalScheduledSourceEntropy.actual F n hξ hist j (GibbsCurvature.gibbs W)).2
  have he : ν=GibbsCurvature.gibbs V := (ModerateInitializationEntropy.heat_potential_density hW).2.2
  have eq : K.toReal=sourceMomentumEntropy F n ξ (j+1) (GibbsCurvature.gibbs V) hist' := by
    unfold K
    rw [ENNReal.toReal_ofReal hk]
    unfold sourceMomentumEntropy KineticActualHistoryAveraging.sourcePhaseEntropy
      KineticActualHistoryAveraging.sourcePositionEntropy
    rw [show hist'=pastLengths (j+1) hist from rfl,RandomLengthDisintegration.pastKernel_eq_frozenPhase,←he]
  change (1/32:ℝ)^2/128*I.toReal+ξ*K.toReal=_
  unfold sourceRegularizer
  rw [show I.toReal=canonicalFisher F n ξ V (j+1) hist' from hf,eq]

end
end ColdStartV13.V0903OriginalFisherMatch

#assert_standard_axioms ColdStartV13.V0903OriginalFisherMatch.two
#print axioms ColdStartV13.V0903OriginalFisherMatch.two
