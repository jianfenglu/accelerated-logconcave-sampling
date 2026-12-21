import ColdStartV13.VisitNativeAncestralDensity
import ColdStartV13.VisitJointPhaseWhite
import ColdStartV13.VisitComplementDensity

namespace ColdStartV13.VisitInitialEntropyRawLikelihood
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitComplementDensity ColdStartV13.RelativeDeBruijn
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- Positive continuous native retained likelihoods agree pointwise when
they represent the same actual L² Gaussian-white law. -/
theorem phase_unique (k₁ k₂ : Joint X→ℝ) (h₁ : Continuous k₁) (h₂ : Continuous k₂)
    (hp₁ : ∀z,0≤k₁ z) (hp₂ : ∀z,0≤k₂ z)
    (h : densityLaw (stdGaussian (Joint X)) k₁=densityLaw (stdGaussian (Joint X)) k₂) :
    k₁=k₂ := by
  let γ := stdGaussian (Joint X)
  have hOpen : γ.IsOpenPosMeasure := by
    unfold γ
    rw [stdGaussian_eq_densityLaw]
    unfold densityLaw
    have hM : Measurable (fun x : Joint X=>ENNReal.ofReal (stdDensity x)) :=
      (stdDensity_contDiff (E:=Joint X)).continuous.measurable.ennreal_ofReal
    have hP : ∀ᵐ x : Joint X ∂(volume : Measure (Joint X)),ENNReal.ofReal (stdDensity x)≠0 :=
      ae_of_all _ (fun x=>(ENNReal.ofReal_pos.mpr (stdDensity_pos x)).ne')
    exact (withDensity_absolutelyContinuous' hM.aemeasurable hP).isOpenPosMeasure
  let : γ.IsOpenPosMeasure := hOpen
  have hEq := (withDensity_eq_iff_of_sigmaFinite (μ:=γ)
    h₁.measurable.ennreal_ofReal.aemeasurable h₂.measurable.ennreal_ofReal.aemeasurable).mp h
  apply Measure.eq_of_ae_eq (μ:=γ) _ h₁ h₂
  filter_upwards [hEq] with x hx
  have he := congrArg ENNReal.toReal hx
  simpa only [ENNReal.toReal_ofReal (hp₁ x),ENNReal.toReal_ofReal (hp₂ x)] using he

#print axioms phase_unique
end
end ColdStartV13.VisitInitialEntropyRawLikelihood
