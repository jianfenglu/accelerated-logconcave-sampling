import ColdStartV13.VisitArrayConditioning
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Markov-kernel disintegration for the executed projection

The kernel is the actual Gaussian replacement, not an abstract
regular-conditional selection. It is defined at every momentum,
has mass one on the specified fiber, and disintegrates the joint
law of a standard array and its projected momentum.
-/ 

namespace ColdStartV13.VisitProjectionKernel

open MeasureTheory ProbabilityTheory
open VisitRankOneGaussian VisitArrayConditioning VisitGaussianSupply VisitProjectionCache
open VisitProjectionWeights VisitOuterArithmetic VisitController WithLp
open scoped ProbabilityTheory

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]

def conditionedKernel (J : F →L[ℝ] E) : Kernel F E :=
  (Kernel.id ×ₖ Kernel.const F (stdGaussian E)).map (fun (w : F × E) => replaceProjection J w.1 w.2)

theorem conditionedKernel_apply (J : F →L[ℝ] E) (p : F) :
    conditionedKernel J p = (stdGaussian E).map (replaceProjection J p) := by
  have hf : Measurable (fun (w : F × E) => replaceProjection J w.1 w.2) := by
    unfold replaceProjection
    fun_prop
  rw [conditionedKernel, Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map hf (by fun_prop)]
  rfl

instance conditionedKernel_markov (J : F →L[ℝ] E) : IsMarkovKernel (conditionedKernel J) := by
  refine ⟨fun x => ?_⟩
  rw [conditionedKernel_apply]
  exact (Measure.isProbabilityMeasure_map_iff (by unfold replaceProjection; fun_prop)).mpr inferInstance

theorem conditionedKernel_fiber (J : F →L[ℝ] E)
    (hJ : J.adjoint.comp J = ContinuousLinearMap.id ℝ F) (p : F) :
    conditionedKernel J p (J.adjoint ⁻¹' {p}) = 1 := by
  rw [conditionedKernel_apply,Measure.map_apply (by unfold replaceProjection; fun_prop)
    (MeasurableSet.preimage (measurableSet_singleton p) J.adjoint.continuous.measurable)]
  have he : replaceProjection J p ⁻¹' (J.adjoint ⁻¹' {p}) = Set.univ := by
    ext z
    simp [read_replacement J hJ]
  rw [he]
  exact measure_univ

theorem projection_disintegrated (J : F →L[ℝ] E)
    (hJ : J.adjoint.comp J = ContinuousLinearMap.id ℝ F) :
    (stdGaussian E).map (fun z => (J.adjoint z,z)) = stdGaussian F ⊗ₘ conditionedKernel J := by
  rw [projection_joint_splits J hJ]
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (by fun_prop), lintegral_prod _ (by fun_prop),
    Measure.lintegral_compProd hf]
  apply lintegral_congr
  intro p
  rw [conditionedKernel_apply, replacement_law]
  have hf' : Measurable (fun y : E => f (p,y)) := hf.comp (measurable_const.prodMk measurable_id)
  exact (lintegral_map hf' (by fun_prop : Measurable (fun r : E => r+J p))).symm

theorem actualConditioning_disintegrated {p d : ℕ} (hp : 1 ≤ p) (H : ℕ) (g₁ g₂ : ℝ) :
    let J := lift (d:=d) (actualDirection p H g₁ g₂)
    (stdGaussian (ArraySpace (actualCount p H) d)).map (fun z => (J.adjoint z,z)) =
      stdGaussian (Space d) ⊗ₘ conditionedKernel J :=
  projection_disintegrated _ (lift_isometry _ (actualDirection_unit_sum hp H g₁ g₂))

theorem actualConditionedArray_kernel {p d : ℕ} (H t : ℕ) (g₁ g₂ : ℝ) (P : Vec d) :
    let J := lift (d:=d) (actualDirection p H g₁ g₂)
    HasLaw (conditionedPhysicalArray p H t g₁ g₂ P) (conditionedKernel J (toLp 2 P)) (baseMeasure d) := by
  dsimp only
  rw [conditionedKernel_apply, replacement_law]
  exact conditionedPhysicalArray_law H t g₁ g₂ P

end
end ColdStartV13.VisitProjectionKernel
