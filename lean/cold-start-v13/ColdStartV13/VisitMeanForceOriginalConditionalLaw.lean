import ColdStartV13.ScheduledComparisonLaw
import Mathlib.Probability.Kernel.Disintegration.Unique

namespace ColdStartV13.VisitMeanForceOriginalConditionalLaw
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ScheduledComparisonLaw
open scoped ProbabilityTheory
noncomputable section
variable {p H d : ℕ}
local notation "X" => Space d
local notation "A" => NoiseBlock p H d

/-- The original phase and both independent physical Gaussian arrays,
regrouped solely to disintegrate over the original observed X. -/
def joint (Λ : Measure (X×X)) : Measure (X×(X×A)) :=
  (Λ.prod (baseLaw p H d)).map MeasurableEquiv.prodAssoc

instance joint_finite (Λ : Measure (X×X)) [IsFiniteMeasure Λ] :
    IsFiniteMeasure (joint (p:=p) (H:=H) Λ) := by
  unfold joint
  infer_instance

def physicalKernel (Λ : Measure (X×X)) [IsFiniteMeasure Λ] : Kernel X (X×A) :=
  Λ.condKernel ⊗ₖ Kernel.const (X×X) (baseLaw p H d)

instance kernel_probability (Λ : Measure (X×X)) [IsFiniteMeasure Λ] :
    IsMarkovKernel (physicalKernel (p:=p) (H:=H) Λ) := by
  unfold physicalKernel
  infer_instance

theorem kernel_apply (Λ : Measure (X×X)) [IsFiniteMeasure Λ] (x : X) :
    physicalKernel (p:=p) (H:=H) Λ x=(Λ.condKernel x).prod (baseLaw p H d) := by
  ext s hs
  rw [physicalKernel,Kernel.compProd_apply hs,Measure.prod_apply hs]
  simp only [Kernel.const_apply]

theorem disintegrates (Λ : Measure (X×X)) [IsFiniteMeasure Λ] :
    Λ.fst ⊗ₘ physicalKernel (p:=p) (H:=H) Λ=joint (p:=p) (H:=H) Λ := by
  unfold physicalKernel joint
  rw [← Measure.compProd_assoc',Λ.disintegrate Λ.condKernel,Measure.compProd_const]

/-- This is the actual regular conditional law at X of the momentum
and both original arrays, not a new choice of their conditional law. -/
theorem actual (Λ : Measure (X×X)) [IsFiniteMeasure Λ] :
    ∀ᵐ x ∂Λ.fst,(joint (p:=p) (H:=H) Λ).condKernel x=
      (Λ.condKernel x).prod (baseLaw p H d) := by
  let κ := physicalKernel (p:=p) (H:=H) Λ
  have hj : Λ.fst ⊗ₘ κ=joint (p:=p) (H:=H) Λ := disintegrates Λ
  have hF : (joint (p:=p) (H:=H) Λ).fst=Λ.fst := by
    rw [←hj,Measure.fst_compProd]
  have he : joint (p:=p) (H:=H) Λ=(joint (p:=p) (H:=H) Λ).fst ⊗ₘ κ := by
    rw [hF]
    exact hj.symm
  have h := eq_condKernel_of_measure_eq_compProd κ he
  rw [hF] at h
  filter_upwards [h] with x hx
  exact hx.symm.trans (kernel_apply Λ x)

end
end ColdStartV13.VisitMeanForceOriginalConditionalLaw
#print axioms ColdStartV13.VisitMeanForceOriginalConditionalLaw.actual
