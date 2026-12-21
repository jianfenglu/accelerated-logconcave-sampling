import ColdStartV13.ClockActualAxisReadout
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace ColdStartV13.VisitGaussianJointAxisInverse
open scoped ContDiff
noncomputable section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "Z" => E×E
local notation "L" => E→L[ℝ]E

def dw (T:Z→E) (p:Z):L:=
  (fderiv ℝ T p).comp (ContinuousLinearMap.inr ℝ E E)

def dx (T:Z→E) (p:Z):L:=
  (fderiv ℝ T p).comp (ContinuousLinearMap.inl ℝ E E)

omit [CompleteSpace E] in
theorem fderiv_right_at (T:Z→E) (hd:Differentiable ℝ T) (x w:E):
    HasFDerivAt (fun w=>T (x,w)) (dw T (x,w)) w:=by
  have h:HasFDerivAt (fun v:E=>(x,v)) (ContinuousLinearMap.inr ℝ E E) w:=by
    have h:=((ContinuousLinearMap.inr ℝ E E).hasFDerivAt (x:=w)).const_add (x,0)
    simpa only [ContinuousLinearMap.inr_apply,Prod.mk_add_mk,add_zero,zero_add] using h
  exact (hd (x,w)).hasFDerivAt.comp w h

omit [CompleteSpace E] in
theorem fderiv_left_at (T:Z→E) (hd:Differentiable ℝ T) (x w:E):
    HasFDerivAt (fun x=>T (x,w)) (dx T (x,w)) x:=by
  have h:HasFDerivAt (fun y:E=>(y,w)) (ContinuousLinearMap.inl ℝ E E) x:=by
    have h:=((ContinuousLinearMap.inl ℝ E E).hasFDerivAt (x:=x)).const_add (0,w)
    simpa only [ContinuousLinearMap.inl_apply,Prod.mk_add_mk,add_zero,zero_add] using h
  exact (hd (x,w)).hasFDerivAt.comp x h

omit [CompleteSpace E] in
theorem inverse_at (T:Z→E) (hd:Differentiable ℝ T) (φ:E→E≃E)
    (hφ:∀x w,φ x w=T (x,w)) (hi:∀x,Differentiable ℝ (φ x).symm) (x w:E):
    ∃u:Lˣ,(u:L)=dw T (x,w) ∧ Ring.inverse (dw T (x,w))=fderiv ℝ (φ x).symm (φ x w):=by
  let J:=dw T (x,w)
  let I:=fderiv ℝ (φ x).symm (φ x w)
  have hh:HasFDerivAt (φ x) J w:=by
    rw [show (⇑(φ x):E→E)=(fun w=>T (x,w)) from funext (hφ x)]
    exact fderiv_right_at T hd x w
  have hI:HasFDerivAt (φ x).symm I (φ x w):=(hi x _).hasFDerivAt
  have eL:I.comp J=ContinuousLinearMap.id ℝ E:=by
    have h:=hI.comp w hh
    rw [show (⇑(φ x).symm ∘ ⇑(φ x))=(id:E→E) from funext ((φ x).symm_apply_apply)] at h
    exact h.fderiv.symm.trans (hasFDerivAt_id w).fderiv
  have eR:J.comp I=ContinuousLinearMap.id ℝ E:=by
    have hh':HasFDerivAt (φ x) J ((φ x).symm (φ x w)):=by
      simpa only [Equiv.symm_apply_apply] using hh
    have h:=hh'.comp (φ x w) hI
    rw [show (⇑(φ x) ∘ ⇑(φ x).symm)=(id:E→E) from funext ((φ x).apply_symm_apply)] at h
    exact h.fderiv.symm.trans (hasFDerivAt_id (φ x w)).fderiv
  let u:Lˣ:=⟨J,I,eR,eL⟩
  exact ⟨u,rfl,Ring.inverse_unit u⟩

theorem smooth (T:Z→E) (hT:ContDiff ℝ 2 T) (φ:E→E≃E)
    (hφ:∀x w,φ x w=T (x,w)) (hi:∀x,Differentiable ℝ (φ x).symm):
    ContDiff ℝ 1 (fun p:Z=>-((Ring.inverse (dw T p)).comp (dx T p))) ∧
    ∀x w,-((Ring.inverse (dw T (x,w))).comp (dx T (x,w)))=
      -((fderiv ℝ (φ x).symm (φ x w)).comp (fderiv ℝ (fun b=>T (b,w)) x)):=by
  have hDT:ContDiff ℝ 1 (fderiv ℝ T):=hT.fderiv_right (m:=1) (by norm_num)
  have hJ:ContDiff ℝ 1 (dw T):=hDT.clm_comp contDiff_const
  have hD:ContDiff ℝ 1 (dx T):=hDT.clm_comp contDiff_const
  have hd:=hT.differentiable (by norm_num)
  have hI:ContDiff ℝ 1 (fun p=>Ring.inverse (dw T p)):=by
    rw [contDiff_iff_contDiffAt]
    intro p
    obtain ⟨u,hu,_⟩:=inverse_at T hd φ hφ hi p.1 p.2
    have hInv:ContDiffAt ℝ 1 (Ring.inverse:L→L) (dw T p):=by
      rw [←hu]
      exact contDiffAt_ringInverse ℝ u
    exact hInv.comp p hJ.contDiffAt
  refine ⟨(hI.clm_comp hD).neg,?_⟩
  intro x w
  obtain ⟨_,_,h⟩:=inverse_at T hd φ hφ hi x w
  rw [h,(fderiv_left_at T hd x w).fderiv]
end
end ColdStartV13.VisitGaussianJointAxisInverse
#print axioms ColdStartV13.VisitGaussianJointAxisInverse.smooth
