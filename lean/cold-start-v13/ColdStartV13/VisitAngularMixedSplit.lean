import ColdStartV13.VisitNativeArrayBilinear
namespace ColdStartV13.VisitAngularMixedSplit
open InnerProductSpace
open scoped RealInnerProductSpace
open ColdStartV13.VisitNativeArrayBilinear
noncomputable section
set_option maxHeartbeats 900000
variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
omit [CompleteSpace Y] in
theorem add_left {f g h : E→Y} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (x u v : E) :
    B (fun x=>f x+g x) h x u v=B f h x u v+B g h x u v := by
  have h' := ((hf x).hasFDerivAt.add (hg x).hasFDerivAt).fderiv
  change B (f+g) h x u v=_
  unfold B; rw [h',add_apply,add_apply,inner_add_left,inner_add_left]; ring
omit [CompleteSpace Y] in
theorem add_right {f g h : E→Y} (hg : Differentiable ℝ g) (hh : Differentiable ℝ h) (x u v : E) :
    B f (fun x=>g x+h x) x u v=B f g x u v+B f h x u v := by
  have h' := ((hg x).hasFDerivAt.add (hh x).hasFDerivAt).fderiv
  change B f (g+h) x u v=_
  unfold B; rw [h',add_apply,add_apply,inner_add_right,inner_add_right]; ring
omit [CompleteSpace Y] in
theorem commute (f g : E→Y) (x u v : E) : B f g x u v=B g f x u v := by
  unfold B
  rw [real_inner_comm (fderiv ℝ f x v),real_inner_comm (fderiv ℝ f x u),add_comm]
theorem adjoint_left (A : X→L[ℝ]Y) (f : E→X) (g : E→Y)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (x u v : E) :
    B (A ∘ f) g x u v=B f (A.adjoint ∘ g) x u v := by
  unfold B
  rw [fderiv_comp x A.differentiableAt (hf x),fderiv_comp x A.adjoint.differentiableAt (hg x)]
  simp only [A.fderiv,A.adjoint.fderiv,ContinuousLinearMap.comp_apply,A.adjoint_inner_right]
theorem cross (A D : X→L[ℝ]Y) (h : A.adjoint.comp D=0) (z : E→X)
    (hz : Differentiable ℝ z) (x u v : E) : B (A ∘ z) (D ∘ z) x u v=0 := by
  rw [adjoint_left A z _ hz (D.differentiable.comp hz)]
  unfold B
  have he : A.adjoint ∘ (D ∘ z)=fun _=>0 := funext (fun x=>DFunLike.congr_fun h (z x))
  rw [he,(hasFDerivAt_const (0:X) x).fderiv]
  simp
/-- The exact displayed §6.3 mixed cancellation: after the common angular
column, one gets two and only two lower-precision projected perturbations.
A, D are lift m and lift dot m at the current gain. No test is averaged or
replaced by an unconditional law in this identity. -/
theorem decompose (A D : X→L[ℝ]Y) (h : A.adjoint.comp D=0) (z : E→X) (H W : E→Y)
    (hz : Differentiable ℝ z) (hH : Differentiable ℝ H) (hW : Differentiable ℝ W) (x u v : E) :
    B (fun y=>A (z y)+H y) (fun y=>D (z y)+W y) x u v =
      B z (fun y=>A.adjoint (W y)+D.adjoint (H y)) x u v+B H W x u v := by
  have ha := A.differentiable.comp hz
  have hd := D.differentiable.comp hz
  change B (fun y=>(A ∘ z) y+H y) (fun y=>(D ∘ z) y+W y) x u v =
    B z (fun y=>(A.adjoint ∘ W) y+(D.adjoint ∘ H) y) x u v+B H W x u v
  rw [add_left ha hH,add_right hd hW,add_right hd hW,cross A D h z hz,
    adjoint_left A z W hz hW,commute H (D ∘ z),adjoint_left D z H hz hH,
    add_right (A.adjoint.differentiable.comp hW) (D.adjoint.differentiable.comp hH)]
  ring
theorem radial_scale (A D : Y→L[ℝ]Y) (h : A.adjoint.comp D=ContinuousLinearMap.id ℝ Y)
    (H W : E→Y) (hH : Differentiable ℝ H) (hW : Differentiable ℝ W) (x u v : E) :
    B H W x u v = B (A ∘ W) (D ∘ H) x u v := by
  rw [adjoint_left A W (D ∘ H) hW (D.differentiable.comp hH)]
  have he : A.adjoint ∘ (D ∘ H)=H := funext (fun x=>DFunLike.congr_fun h (H x))
  rw [he,commute]
end
end ColdStartV13.VisitAngularMixedSplit
#print axioms ColdStartV13.VisitAngularMixedSplit.decompose
#print axioms ColdStartV13.VisitAngularMixedSplit.radial_scale
