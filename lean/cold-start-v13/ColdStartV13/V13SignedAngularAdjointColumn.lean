import ColdStartV13.V13SignedAngularAdjointRegularity
import ColdStartV13.V13SignedAngularCenterColumn
open Set Filter MeasureTheory
open scoped Topology
open ColdStartV13.SignedAngularAdjointRegularity ColdStartV13.SignedAngularCenterColumn
namespace ColdStartV13.SignedAngularAdjointColumn
noncomputable section
variable {A W:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
/-- The full inverse applied to a physical center direction is exactly
the original Gaussian-adjoint column. This removes any need to estimate
the noise inverse and center Hessian as independent tensors. -/
theorem center_column_exact (O:A×W→W) (p:A×W) (v:A) (hO:DifferentiableAt ℝ O p)
    (hN:Function.Bijective (fderiv ℝ (fun w=>O (p.1,w)) p.2)) :
    (fderiv ℝ (fun q:A×W=>(q.1,O q)) p).inverse (v,0)=
      (v,-(fderiv ℝ (fun w=>O (p.1,w)) p.2).inverse (fderiv ℝ (fun x=>O (x,p.2)) p.1 v)):=by
  let D:=fderiv ℝ (fun q:A×W=>(q.1,O q)) p
  let L:=fderiv ℝ O p
  let N:=fderiv ℝ (fun w=>O (p.1,w)) p.2
  let C:=fderiv ℝ (fun x=>O (x,p.2)) p.1
  have hI:D.IsInvertible:=triangular_invertible O p hO hN
  have hNI:N.IsInvertible:=⟨(LinearEquiv.ofBijective N.toLinearMap hN).toContinuousLinearEquiv,rfl⟩
  have hD:D=(ContinuousLinearMap.fst ℝ A W).prod L:=
    ((ContinuousLinearMap.fst ℝ A W).hasFDerivAt.prodMk hO.hasFDerivAt).fderiv
  have hc:C=L.comp (ContinuousLinearMap.inl ℝ A W):=
    (hO.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)).fderiv
  have hn:N=L.comp (ContinuousLinearMap.inr ℝ A W):=
    (hO.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).fderiv
  have he:D (v,-N.inverse (C v))=(v,0):=by
    rw [hD]
    apply Prod.ext
    · rfl
    change L (v,-N.inverse (C v))=0
    have hpp : (v,-N.inverse (C v))=(v,(0:W))+(0,-N.inverse (C v)):=by simp
    rw [hpp,map_add,←show C v=L (v,0) from by rw [hc];rfl,
      ←show N (-N.inverse (C v))=L (0,-N.inverse (C v)) from by rw [hn];rfl,map_neg,hNI.self_apply_inverse,add_neg_cancel]
  change D.inverse (v,0)=(v,-N.inverse (C v))
  exact (congrArg D.inverse he).symm.trans (hI.inverse_apply_self _)

theorem physical_scaled_center_column (O:A×W→W) (x v:A) (w:W) (r:ℝ)
    (hO:DifferentiableAt ℝ O (r⁻¹ • x,w))
    (hN:Function.Bijective (fderiv ℝ (fun y=>O (r⁻¹ • x,y)) w)) :
    let P:=fun q:A×W=>(q.1,O q)
    let J:=(fderiv ℝ P (r⁻¹ • x,w)).inverse
    (J (r⁻¹ • v,0)).2=
      -(fderiv ℝ (fun y=>O (r⁻¹ • x,y)) w).inverse (fderiv ℝ (fun y=>O (r⁻¹ • y,w)) x v):=by
  intro P J
  have h:=congrArg Prod.snd (center_column_exact O (r⁻¹ • x,w) (r⁻¹ • v) hO hN)
  have hx : DifferentiableAt ℝ (fun y=>O (y,w)) (r⁻¹ • x):=(hO.hasFDerivAt.comp (r⁻¹ • x) (hasFDerivAt_prodMk_left (r⁻¹ • x) w)).differentiableAt
  have hs:=((hasFDerivAt_id (𝕜:=ℝ) x).const_smul r⁻¹)
  have hd: fderiv ℝ (fun y=>O (r⁻¹ • y,w)) x=(fderiv ℝ (fun y=>O (y,w)) (r⁻¹ • x)).comp (r⁻¹ • ContinuousLinearMap.id ℝ A):=
    (hx.hasFDerivAt.comp x hs).fderiv
  rw [hd]
  exact h
end
end ColdStartV13.SignedAngularAdjointColumn
#print axioms ColdStartV13.SignedAngularAdjointColumn.physical_scaled_center_column

