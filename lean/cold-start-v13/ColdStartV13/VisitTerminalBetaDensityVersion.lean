import ColdStartV13.RelativeDeBruijn
import Mathlib.MeasureTheory.Measure.OpenPos

namespace ColdStartV13.VisitTerminalBetaDensityVersion
open MeasureTheory
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ENNReal
noncomputable section

/-- The explicit beta-moving marginal is the very same pointwise
density used for the native position and momentum log scores. A
checked equality of their physical measures suffices; no arbitrary
almost-everywhere differentiable density version is substituted. -/
theorem same {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    (m : Measure A) [SigmaFinite m] [m.IsOpenPosMeasure]
    (f g : A→ℝ) (hf : Continuous f) (hg : Continuous g)
    (hf₀ : ∀x,0≤f x) (hg₀ : ∀x,0≤g x) (hLaw : densityLaw m f=densityLaw m g) : f=g := by
  have hAe := (withDensity_eq_iff_of_sigmaFinite (μ:=m)
    hf.measurable.ennreal_ofReal.aemeasurable hg.measurable.ennreal_ofReal.aemeasurable).1 hLaw
  apply Measure.eq_of_ae_eq (μ:=m) _ hf hg
  filter_upwards [hAe] with x h
  simpa only [Function.comp_apply,ENNReal.toReal_ofReal (hf₀ x),ENNReal.toReal_ofReal (hg₀ x)]
    using congrArg ENNReal.toReal h

end
end ColdStartV13.VisitTerminalBetaDensityVersion
#print axioms ColdStartV13.VisitTerminalBetaDensityVersion.same
