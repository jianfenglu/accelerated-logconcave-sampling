import ColdStartV13.FullTreeEntropyProjection
import ColdStartV13.StandardAxiomAudit

/-! Restore the root coordinate from the exact independent Gaussian
residual and the observed coordinate. Only their fixed scalar Gram entry
appears in the resulting two-read law. -/
namespace ColdStartV13.V0808SignedQGaussianRead
open MeasureTheory ProbabilityTheory ContinuousLinearMap FullTreeEntropyProjection
noncomputable section
variable {A X : Type*}
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

def restore (c : ℝ) (z : X × X) : X × X := (c • z.2 - z.1, z.2)

theorem actual (J K : X →L[ℝ] A) {c : ℝ}
    (hJ : J.adjoint.comp J = ContinuousLinearMap.id ℝ X)
    (hK : K.adjoint.comp K = ContinuousLinearMap.id ℝ X)
    (hCross : K.adjoint.comp J = c • ContinuousLinearMap.id ℝ X)
    (hc : c^2 ≤ 1) :
    (stdGaussian A).map (fun y => (K.adjoint y, J.adjoint y)) =
      (((stdGaussian X).map (fun y : X => Real.sqrt (1 - c^2) • y)).prod
        (stdGaussian X)).map (restore c) := by
  let f : A → X × X := fun y => (residualRead J K c y, J.adjoint y)
  have hf : Measurable f := (residualRead J K c).continuous.measurable.prodMk J.adjoint.continuous.measurable
  have hr : Measurable (restore (X:=X) c) := by unfold restore; fun_prop
  have hcomp : restore (X:=X) c ∘ f = fun y => (K.adjoint y, J.adjoint y) := by
    funext y
    change (c • J.adjoint y - (c • J.adjoint y - K.adjoint y), J.adjoint y) =
      (K.adjoint y, J.adjoint y)
    rw [sub_sub_cancel]
  rw [← gaussian_projection_pair J K hJ hK hCross hc, Measure.map_map hr hf, hcomp]

end
end ColdStartV13.V0808SignedQGaussianRead
#assert_standard_axioms ColdStartV13.V0808SignedQGaussianRead.actual
#print axioms ColdStartV13.V0808SignedQGaussianRead.actual
