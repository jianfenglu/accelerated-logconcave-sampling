import ColdStartV13.VisitImpulseLocalRawMoments
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

namespace ColdStartV13.VisitImpulseNativePhaseSource
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.RetainedWarmLikelihood
open scoped ProbabilityTheory ENNReal
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d

def observe (β : ℝ) (z : X × X) : X := β • z.1 + Real.sqrt (1-β^2) • z.2

def install (β : ℝ) (e : Fin m → ℝ) (z : X × A) : A :=
  replaceProjection (axis β e) z.1 z.2

theorem observe_meas (β : ℝ) : Measurable (observe (d:=d) β) := by
  unfold observe
  fun_prop

theorem install_meas (β : ℝ) (e : Fin m → ℝ) : Measurable (install (d:=d) β e) := by
  unfold install replaceProjection
  fun_prop

def momentumKernel (K : Kernel X X) (β : ℝ) : Kernel X X :=
  (K ×ₖ Kernel.const X (stdGaussian X)).map (observe β)

instance momentumMarkov (K : Kernel X X) [IsMarkovKernel K] (β : ℝ) :
    IsMarkovKernel (momentumKernel K β) :=
  Kernel.IsMarkovKernel.map _ (observe_meas β)

def kernel (K : Kernel X X) (β : ℝ) (e : Fin m → ℝ) : Kernel X A :=
  ((momentumKernel K β) ×ₖ Kernel.const X (stdGaussian A)).map (install β e)

instance tapeMarkov (K : Kernel X X) [IsMarkovKernel K] (β : ℝ) (e : Fin m → ℝ) :
    IsMarkovKernel (kernel K β e) :=
  Kernel.IsMarkovKernel.map _ (install_meas β e)

/-- At each retained position, this is the exact original finite-p raw
law used by the impulse clock, not a new Gaussian law or an independent
read of the active pair. -/
theorem kernel_apply (K : Kernel X X) [IsMarkovKernel K] (β : ℝ) (e : Fin m → ℝ) (x : X) :
    kernel K β e x = (sourceRetainedJoint (K x) (axis β e) β).fst := by
  rw [kernel, Kernel.map_apply _ (install_meas β e), Kernel.prod_apply,
    Kernel.const_apply, momentumKernel, Kernel.map_apply _ (observe_meas β),
    Kernel.prod_apply, Kernel.const_apply]
  exact (VisitImpulseLocalRawMoments.source_map (K x) β e).symm

def phase (Λ : Measure (X × X)) [IsProbabilityMeasure Λ] (β : ℝ) (e : Fin m → ℝ) :
    Measure (X × A) := Λ.fst ⊗ₘ kernel Λ.condKernel β e

/-- The joint phase integral and the manuscript's iterated conditional
expectation have precisely the same kernel and the same retained x. -/
theorem phase_integral (Λ : Measure (X × X)) [IsProbabilityMeasure Λ] (β : ℝ)
    (e : Fin m → ℝ) (f : X × A → ℝ) (hI : Integrable f (phase Λ β e)) :
    (∫ z, f z ∂phase Λ β e) =
      ∫ x, ∫ a, f (x,a) ∂(sourceRetainedJoint (Λ.condKernel x) (axis β e) β).fst ∂Λ.fst := by
  rw [phase, Measure.integral_compProd hI]
  simp only [kernel_apply]

theorem phase_lintegral (Λ : Measure (X × X)) [IsProbabilityMeasure Λ] (β : ℝ)
    (e : Fin m → ℝ) (f : X × A → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z ∂phase Λ β e) =
      ∫⁻ x, ∫⁻ a, f (x,a) ∂(sourceRetainedJoint (Λ.condKernel x) (axis β e) β).fst ∂Λ.fst := by
  rw [phase, Measure.lintegral_compProd hf]
  simp only [kernel_apply]

end
end ColdStartV13.VisitImpulseNativePhaseSource
#print axioms ColdStartV13.VisitImpulseNativePhaseSource.kernel_apply
#print axioms ColdStartV13.VisitImpulseNativePhaseSource.phase_integral
#print axioms ColdStartV13.VisitImpulseNativePhaseSource.phase_lintegral
