import ColdStartV13.ExactLMCMixing
import Mathlib.MeasureTheory.Measure.OpenPos

namespace ColdStartV13.VisitTerminalBetaMarginalGaussianEnvelope
open Real MeasureTheory
noncomputable section
variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]

theorem gaussian_integrable {a : ℝ} (ha : 0<a) :
    Integrable (fun x:A=>exp (-a*‖x‖^2)) volume := by
  convert ColdStartV13.ExactLMCMixing.quadratic_integrable (E:=A)
    (m:=2*a) (by positivity) using 1
  funext x
  unfold ColdStartV13.ExactLMCMixing.quadratic
  congr 1
  ring

theorem gaussian_positive {a : ℝ} (ha : 0<a) :
    0<∫ x:A,exp (-a*‖x‖^2) ∂volume :=
  integral_pos_of_integrable_nonneg_nonzero (x:=(0:A)) (by fun_prop)
    (gaussian_integrable ha) (fun _=>(exp_pos _).le) (exp_pos _).ne'

/-- The two-sided exact old×fresh density envelope survives integration
of all old momentum coordinates, on the original Haar fibres. Both
Gaussian mass constants are strictly positive, including the
zero-dimensional old complement. -/
theorem actual (f : A→ℝ) (hf : Measurable f) (hf₀ : ∀x,0≤f x)
    {U L a b : ℝ} (ha : 0<a) (hb : 0<b)
    (hUp : ∀x,f x≤U*exp (-a*‖x‖^2))
    (hLo : ∀x,L*exp (-b*‖x‖^2)≤f x) :
    Integrable f volume ∧
      L*(∫x:A,exp (-b*‖x‖^2) ∂volume)≤∫x,f x ∂volume ∧
      (∫x,f x ∂volume)≤U*(∫x:A,exp (-a*‖x‖^2) ∂volume) := by
  have hIa : Integrable (fun x:A=>U*exp (-a*‖x‖^2)) volume :=
    (gaussian_integrable ha).const_mul _
  have hIb : Integrable (fun x:A=>L*exp (-b*‖x‖^2)) volume :=
    (gaussian_integrable hb).const_mul _
  have hI := hIa.mono' hf.aestronglyMeasurable
    (ae_of_all _ (fun x=>by simpa only [norm_of_nonneg (hf₀ x)] using hUp x))
  refine ⟨hI,?_,?_⟩
  · rw [←integral_const_mul]
    exact integral_mono hIb hI hLo
  · rw [←integral_const_mul]
    exact integral_mono hI hIa hUp

end
end ColdStartV13.VisitTerminalBetaMarginalGaussianEnvelope
#print axioms ColdStartV13.VisitTerminalBetaMarginalGaussianEnvelope.actual
