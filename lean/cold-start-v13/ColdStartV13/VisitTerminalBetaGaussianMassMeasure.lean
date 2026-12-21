import ColdStartV13.VisitTerminalBetaMarginalGaussianEnvelope
import Mathlib.MeasureTheory.Integral.Prod

namespace ColdStartV13.VisitTerminalBetaGaussianMassMeasure
open MeasureTheory Real
open ColdStartV13.VisitTerminalBetaMarginalGaussianEnvelope (gaussian_integrable)
noncomputable section

/-- Absolute Gaussian mass is on the actual Haar measure and the
ambient norm used in the β proof. In particular product spaces keep
their native max norm rather than introducing a second probability. -/
def HasGaussianMass {A : Type*} [Norm A] [MeasurableSpace A] (μ : Measure A) : Prop :=
  ∀ c : ℝ,0<c → Integrable (fun x : A=>exp (-c*‖x‖^2)) μ

theorem haar {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A] :
    HasGaussianMass (volume : Measure A) := fun _=>gaussian_integrable

theorem prod {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    [MeasurableSpace A] [OpensMeasurableSpace A] [MeasurableSpace B] [OpensMeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SFinite ν]
    (hμ : HasGaussianMass μ) (hν : HasGaussianMass ν) :
    HasGaussianMass (μ.prod ν) := by
  intro c hc
  have hC : 0<c/2 := by positivity
  have hI := (hμ (c/2) hC).mul_prod (hν (c/2) hC)
  have hm : Measurable (fun z : A×B=>exp (-c*‖z‖^2)) := by
    simp only [Prod.norm_def]
    fun_prop
  refine hI.mono' hm.aestronglyMeasurable (ae_of_all _ (fun z=>?_))
  have h1 : ‖z.1‖≤‖z‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have h2 : ‖z.2‖≤‖z‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  have h3 : ‖z.1‖^2+‖z.2‖^2≤2*‖z‖^2 := by
    linarith only [pow_le_pow_left₀ (norm_nonneg z.1) h1 2,pow_le_pow_left₀ (norm_nonneg z.2) h2 2]
  rw [norm_of_nonneg (exp_pos _).le,←exp_add]
  exact exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left h3 hc.le])

end
end ColdStartV13.VisitTerminalBetaGaussianMassMeasure
#print axioms ColdStartV13.VisitTerminalBetaGaussianMassMeasure.prod
