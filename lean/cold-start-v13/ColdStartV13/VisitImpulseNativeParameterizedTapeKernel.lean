import ColdStartV13.VisitTerminalBorelSource
import ColdStartV13.VisitImpulseLocalRawMoments
import Mathlib.Probability.Kernel.WithDensity

namespace ColdStartV13.VisitImpulseNativeParameterizedTapeKernel
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.ParametricRetainedLikelihood ColdStartV13.RetainedWarmLikelihood
open ColdStartV13.VisitTerminalBorelSource
open scoped ENNReal ProbabilityTheory
noncomputable section
variable {T : Type*} [MeasurableSpace T] {d m : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d

def weight (K : Kernel T X) (β : T → ℝ) (e : T → Fin m → ℝ) (t : T) (y : A) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (ell (K t) (β t) (normalizedRead (β t) (e t) y)))

theorem weight_meas (K : Kernel T X) [IsMarkovKernel K] (β : T → ℝ)
    (hβ : Measurable β) (e : T → Fin m → ℝ) (he : ∀ j, Measurable (fun t => e t j)) :
    Measurable (Function.uncurry (weight K β e)) :=
  (((parametric_ell_measurable K hβ).comp
    (measurable_fst.prodMk (read_joint β hβ e he))).exp).ennreal_ofReal

/-- The normalized finite-p raw tape as a kernel over all the original
varying parameters. Its only changes are literal native gain and
retained coefficients; no new independent tape or score is used. -/
def kernel (K : Kernel T X) (β : T → ℝ) (e : T → Fin m → ℝ) : Kernel T A :=
  (Kernel.const T (stdGaussian A)).withDensity (weight K β e)

theorem kernel_apply (K : Kernel T X) [IsMarkovKernel K] (β : T → ℝ)
    (hβ : Measurable β) (hb₀ : ∀ t, 0 < β t) (hb₁ : ∀ t, (β t)^2 < 1)
    (e : T → Fin m → ℝ) (he : ∀ j, Measurable (fun t => e t j))
    (hNorm : ∀ t, (∑ j, e t j^2) = (β t)^2) (t : T) :
    kernel K β e t = (sourceRetainedJoint (K t) (axis (β t) (e t)) (β t)).fst := by
  rw [kernel, Kernel.withDensity_apply _ (weight_meas K β hβ e he), Kernel.const_apply]
  exact (law_density (K t) (hb₀ t) (hb₁ t) (e t) (hNorm t)).symm

theorem markov (K : Kernel T X) [IsMarkovKernel K] (β : T → ℝ)
    (hβ : Measurable β) (hb₀ : ∀ t, 0 < β t) (hb₁ : ∀ t, (β t)^2 < 1)
    (e : T → Fin m → ℝ) (he : ∀ j, Measurable (fun t => e t j))
    (hNorm : ∀ t, (∑ j, e t j^2) = (β t)^2) :
    IsMarkovKernel (kernel K β e) := by
  constructor
  intro t
  rw [kernel_apply K β hβ hb₀ hb₁ e he hNorm]
  exact VisitImpulseLocalRawMoments.probability (K t) (β t) (e t)

end
end ColdStartV13.VisitImpulseNativeParameterizedTapeKernel
#print axioms ColdStartV13.VisitImpulseNativeParameterizedTapeKernel.weight_meas
#print axioms ColdStartV13.VisitImpulseNativeParameterizedTapeKernel.kernel_apply
#print axioms ColdStartV13.VisitImpulseNativeParameterizedTapeKernel.markov
