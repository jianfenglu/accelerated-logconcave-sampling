import ColdStartV13.VisitImpulseLocalInstantaneous

namespace ColdStartV13.VisitImpulseNativeFibreTrace
open MeasureTheory ContinuousLinearMap
open ColdStartV13.ClockWeightedDivergence
noncomputable section

variable {Y B F : Type*}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Derivative of the *literal* affine reread at its own slot. No
change of complement, auxiliary Gaussian law or choice of inverse. -/
theorem affine_read (Q : B→L[ℝ]Y) (f : Y→F) (y : Y) (w : B)
    (hf : DifferentiableAt ℝ f y) :
    HasFDerivAt (fun b : B=>f (y+Q (b-w))) ((fderiv ℝ f y).comp Q) w := by
  let A := fun b : B=>y+Q (b-w)
  have hA : HasFDerivAt A Q w := by
    change HasFDerivAt (fun b : B=>y+(⇑Q ∘ fun x=>id x-w) b) Q w
    simpa only [ContinuousLinearMap.comp_id] using
      ((Q.hasFDerivAt.comp w ((hasFDerivAt_id w).sub_const w)).const_add y)
  have hy : A w=y := by simp [A]
  have hF : HasFDerivAt f (fderiv ℝ f y) (A w) := by
    rw [hy]
    exact hf.hasFDerivAt
  exact hF.comp w hA

variable [FiniteDimensional ℝ Y] [FiniteDimensional ℝ B]

/-- A velocity supported on the physical W/G slots has full raw
divergence equal to the corresponding varying-centre-frozen pair
divergence. This transports the Jacobian/IBP correction to the
genuine whole-array Haar Gibbs measure. -/
theorem flow (Q : B→L[ℝ]Y) (V : Y→B) (y : Y) (w : B)
    (hV : DifferentiableAt ℝ V y) :
    divergence (fun y=>Q (V y)) y =
      divergence (fun b : B=>V (y+Q (b-w))) w := by
  have h1 : fderiv ℝ (fun z=>Q (V z)) y=Q.comp (fderiv ℝ V y) :=
    (Q.hasFDerivAt.comp y hV.hasFDerivAt).fderiv
  have h2 := (affine_read Q V y w hV).fderiv
  rw [divergence,divergence,h1,h2]
  exact LinearMap.trace_comp_comm' _ _

end
end ColdStartV13.VisitImpulseNativeFibreTrace
#print axioms ColdStartV13.VisitImpulseNativeFibreTrace.affine_read
#print axioms ColdStartV13.VisitImpulseNativeFibreTrace.flow
