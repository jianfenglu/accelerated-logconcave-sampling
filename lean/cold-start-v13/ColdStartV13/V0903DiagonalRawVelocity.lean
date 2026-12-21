import ColdStartV13.VisitTerminalBetaActualPackedScore
import ColdStartV13.VisitTerminalBetaFreshOldMomentum
import ColdStartV13.VisitTerminalBetaFreshRecoverOld

namespace ColdStartV13.V0903DiagonalRawVelocity
open Real MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitNativeAncestralDensity (State vol)
open ColdStartV13.VisitTerminalPaddedFrame (C)
open ColdStartV13.VisitTerminalBPPaddedMomentum (New)
open ColdStartV13.VisitTerminalBetaFlatWeakVectorField (field)
open ColdStartV13.VisitTerminalOriginalPhaseVectors (momentum)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitTerminalBetaFreshRecoverOld (old)
noncomputable section

/-- Original physical signed old rows used by the flat compact tangent,
pointwise (also off the support of the actual tape). Both Gaussian factors
are eliminated only from the old mark, not from the retained observation. -/
theorem actual {m d : ℕ} (μ : Measure (State d (m+1))) (f : State d (m+1)→ℝ)
    (hμ : μ=densityLaw (vol d (m+1)) f) (hf : ContDiff ℝ 2 f)
    (hf₀ : ∀x,0<f x) (ht : TameRatio f 1)
    (g : Space d×New m d→ℝ) (hg : Continuous g) (hg₀ : ∀x,0<g x)
    (hOld : (μ.prod (stdGaussian (Space d))).map (VisitTerminalBetaFullNativeB0Law.pack m d)=
      densityLaw ((volume : Measure (Space d)).prod volume) g)
    (x : (Space d×New m d)×Space d) (r : C m) :
    field g x r=momentum f r (old m d x.1) := by
  let P := VisitTerminalBetaFullNativeB0Law.pack m d
  let : (vol d (m+1)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have h := VisitTerminalBetaActualPackedScore.actual (vol d (m+1)) μ f hμ hf hf₀ ht
    g hg hg₀ hOld (P.symm x.1) x.2 r
  change field g (P (P.symm x.1),x.2) r = _ at h
  rw [P.apply_symm_apply] at h
  rw [h]
  apply ext_inner_left ℝ
  intro v
  rw [VisitTerminalBetaFlatWeakVectorField.inner_eq,real_inner_comm (momentum _ _ _) v,
      VisitTerminalBetaFreshOldMomentum.actual]
  rfl

end
end ColdStartV13.V0903DiagonalRawVelocity
#print axioms ColdStartV13.V0903DiagonalRawVelocity.actual
