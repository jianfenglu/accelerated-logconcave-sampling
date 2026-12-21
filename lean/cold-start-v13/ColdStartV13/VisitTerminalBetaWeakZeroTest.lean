import ColdStartV13.VisitTerminalBoundedIBP

namespace ColdStartV13.VisitTerminalBetaWeakZeroTest
open MeasureTheory
open ColdStartV13.RelativeDeBruijn
noncomputable section

variable {A S : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup S] [NormedSpace ℝ S]
  [MeasurableSpace S] [BorelSpace S]

/-- Exact zero transported direction case of the already checked
bounded-testing IBP. Used to separate measure/CE elaboration from the
physical flattened array renderer without a stronger analytic input. -/
theorem actual (m : Measure A) [m.IsAddHaarMeasure]
    (p : A→ℝ) (hpos : ∀x,0<p x) (hp : Differentiable ℝ p)
    [IsFiniteMeasure (densityLaw m p)]
    (T : A→L[ℝ]S) (u : A) (hT : T u=0)
    (φ : S→ℝ) (hφ : ContDiff ℝ 1 φ) (K : ℝ)
    (hK : ∀x,‖φ x‖≤K ∧ ‖fderiv ℝ φ x‖≤K)
    (base Z : A→ℝ) (hZ : Integrable Z (densityLaw m p)) (hB : Integrable base (densityLaw m p))
    (hz : ∀x,Z x=fderiv ℝ (Real.log ∘ p) x u+base x) :
    let μ := densityLaw m p
    (∫x,φ (T x)*base x ∂μ)=(∫x,φ (T x)*μ[Z|(inferInstance : MeasurableSpace S).comap T] x ∂μ) := by
  intro μ
  have h := VisitTerminalBoundedIBP.tested m p hpos hp T u φ hφ K hK base Z hZ hB hz
  rw [hT] at h
  simp only [map_zero,integral_zero] at h
  exact sub_eq_zero.mp h.symm

end
end ColdStartV13.VisitTerminalBetaWeakZeroTest
#print axioms ColdStartV13.VisitTerminalBetaWeakZeroTest.actual
