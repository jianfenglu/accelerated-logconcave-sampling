import ColdStartV13.VisitStackInitialOnlyAdjoint
import ColdStartV13.VisitStackInitialInverseWeighted

namespace ColdStartV13.VisitStackInitialFibreInverse
open ContinuousLinearMap
open ColdStartV13.VisitGramGeometry ColdStartV13.VisitStackInitialOnlyAdjoint
noncomputable section
variable {X Y Z W : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- For a position-preserving Gaussian chart, the true momentum
fibre embeds into the joint position/momentum Jacobian. Its inverse
transpose is the corresponding compression of the joint inverse
transpose; the possibly nonzero position shear is not discarded. -/
theorem inverse_compress (I : Y→L[ℝ]W) (hI : ∀ z,I.adjoint (I z)=z)
    (J : W≃L[ℝ]W) (J₀ : Y≃L[ℝ]Y) (h : ∀ y,J (I y)=I (J₀ y)) (z : Y) :
    I.adjoint (J.symm.toContinuousLinearMap.adjoint (I z)-I z) =
      J₀.symm.toContinuousLinearMap.adjoint z-z := by
  have he : J.symm.toContinuousLinearMap.comp I=I.comp J₀.symm.toContinuousLinearMap := by
    ext y
    change J.symm (I y)=I (J₀.symm y)
    apply J.injective
    rw [J.apply_symm_apply,h,J₀.apply_symm_apply]
  have he' := congrArg (fun K : Y→L[ℝ]W=>K.adjoint) he
  rw [adjoint_comp,adjoint_comp] at he'
  rw [map_sub,hI]
  have hh := DFunLike.congr_fun he' (I z)
  simpa only [comp_apply,hI] using congrArg (fun x=>x-z) hh

/-- Exact reduction of the original full-stack N3 multiplier and
its derivative to the weighted joint initial score. Both sides use
the same test vector and the same fixed observed path. -/
theorem weighted_initial_only {F : Type} [Fintype F]
    (e : OrthonormalBasis F ℝ X) (P : Z→L[ℝ]Y) (I : Y→L[ℝ]W) (hI : ∀ z,I.adjoint (I z)=z)
    (J : X→Z≃L[ℝ]Z) (J₀ : X→Y≃L[ℝ]Y) (K : X→W≃L[ℝ]W)
    (hP : ∀ x y,P (J x y)=J₀ x (P y)) (hK : ∀ x y,K x (I y)=I (J₀ x y))
    (z : Y) (x : X) :
    let S := fun y=>(K y).symm.toContinuousLinearMap.adjoint (I z)-I z
    let U := fun y=>(J y).symm.toContinuousLinearMap.adjoint (P.adjoint z)-P.adjoint z
    (∀ y,U y=P.adjoint (I.adjoint (S y))) ∧
      (DifferentiableAt ℝ S x →
        hsSq e (fderiv ℝ U x) ≤ ‖P.adjoint.comp I.adjoint‖^2*hsSq e (fderiv ℝ S x)) := by
  intro S U
  have hEq (y : X) : U y=P.adjoint (I.adjoint (S y)) := by
    change (J y).symm.toContinuousLinearMap.adjoint (P.adjoint z)-P.adjoint z =
      P.adjoint (I.adjoint ((K y).symm.toContinuousLinearMap.adjoint (I z)-I z))
    rw [inverse_compress I hI (K y) (J₀ y) (hK y),map_sub,inverse_root P (J y) (J₀ y) (hP y)]
  refine ⟨hEq,?_⟩
  intro hd
  let C := P.adjoint.comp I.adjoint
  have hFun : U=C ∘ S := funext hEq
  have hD := (C.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  rw [hFun,hD]
  exact hs_comp_left e C (fderiv ℝ S x)

#print axioms inverse_compress
#print axioms weighted_initial_only
end
end ColdStartV13.VisitStackInitialFibreInverse
