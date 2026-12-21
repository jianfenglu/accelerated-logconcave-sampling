import ColdStartV13.V13SignedAngularAdjointColumn
open Set Filter MeasureTheory
open scoped Topology
open ColdStartV13.SignedAngularCenterColumn
namespace ColdStartV13.SignedAngularNoiseBlock
noncomputable section
variable {A W:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
/-- The original angular correction has zero external-center entry.
The full canonical inverse reduces exactly to the noise inverse on it. -/
theorem inverse_on_noise (O:A×W→W) (p:A×W) (u:W)
    (hO:DifferentiableAt ℝ O p)
    (hN:Function.Bijective (fderiv ℝ (fun w=>O (p.1,w)) p.2)) :
    (fderiv ℝ (fun q:A×W=>(q.1,O q)) p).inverse (0,u)=
      (0,(fderiv ℝ (fun w=>O (p.1,w)) p.2).inverse u):=by
  let D:=fderiv ℝ (fun q:A×W=>(q.1,O q)) p
  let L:=fderiv ℝ O p
  let N:=fderiv ℝ (fun w=>O (p.1,w)) p.2
  have hI:D.IsInvertible:=triangular_invertible O p hO hN
  have hNI:N.IsInvertible:=⟨(LinearEquiv.ofBijective N.toLinearMap hN).toContinuousLinearEquiv,rfl⟩
  have hD:D=(ContinuousLinearMap.fst ℝ A W).prod L:=
    ((ContinuousLinearMap.fst ℝ A W).hasFDerivAt.prodMk hO.hasFDerivAt).fderiv
  have hn:N=L.comp (ContinuousLinearMap.inr ℝ A W):=
    (hO.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).fderiv
  have he:D (0,N.inverse u)=(0,u):=by
    rw [hD]
    apply Prod.ext
    · rfl
    · change L (0,N.inverse u)=u
      have hh:=congrArg (fun L:W→L[ℝ]W=>L (N.inverse u)) hn
      exact hh.symm.trans (hNI.self_apply_inverse u)
  change D.inverse (0,u)=(0,N.inverse u)
  exact (congrArg D.inverse he).symm.trans (hI.inverse_apply_self _)
end
end ColdStartV13.SignedAngularNoiseBlock
#print axioms ColdStartV13.SignedAngularNoiseBlock.inverse_on_noise

