import ColdStartV13.VisitPositionFixedJacobianHessian
import ColdStartV13.VisitStackTriangularEnergy
import Mathlib.Analysis.Calculus.FDeriv.Mul

namespace ColdStartV13.VisitStackRawObservedEquation
open ContinuousLinearMap
noncomputable section
variable {X A R : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup R] [NormedSpace ℝ R]

/-- Exact stacked read decomposition: the primitive tape entering every
force read is a linear function of position, raw input and *observed*
ancestors. The chronological observed dependence is not replaced by
an independent test buffer. -/
def routed (Lx : X→L[ℝ]R) (La Lb : A→L[ℝ]R) (F : X×A→A) (y : X×A) : R :=
  Lx y.1+La y.2+Lb (F y)

theorem vertical_equation (Lx : X→L[ℝ]R) (La Lb : A→L[ℝ]R)
    (F : X×A→A) (g : R→A) (hF : Differentiable ℝ F) (hg : Differentiable ℝ g)
    (h : ∀ y,F y=y.2+g (routed Lx La Lb F y)) (x : X) (z v : A) :
    let J := fderiv ℝ (fun z=>F (x,z)) z
    let D := fderiv ℝ g (routed Lx La Lb F (x,z))
    let w := J v-v
    w=D ((La+Lb) v)+(D.comp Lb) w := by
  intro J D w
  let P := fun a=>F (x,a)
  let f := fun a=>routed Lx La Lb F (x,a)
  have hd : HasFDerivAt P J z :=
    ((hF (x,z)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right (𝕜:=ℝ) x z)).differentiableAt.hasFDerivAt
  have hf : HasFDerivAt f (La+Lb.comp J) z := by
    have hc := (La.hasFDerivAt (x:=z)).const_add (Lx x)
    have hP := Lb.hasFDerivAt.comp z hd
    exact hc.add hP
  have hh := (hasFDerivAt_id (𝕜:=ℝ) z).add ((hg (f z)).hasFDerivAt.comp z hf)
  have heq : P=(fun a=>a+g (f a)) := funext fun a=>h (x,a)
  have hJ : J=ContinuousLinearMap.id ℝ A+D.comp (La+Lb.comp J) := by
    change fderiv ℝ P z=_
    rw [heq]
    exact hh.fderiv
  have hv := DFunLike.congr_fun hJ v
  simp only [add_apply,id_apply,comp_apply] at hv
  change J v-v=D (La v+Lb v)+D (Lb (J v-v))
  rw [←map_add,map_sub,show La v+Lb v+(Lb (J v)-Lb v)=La v+Lb (J v) by abel]
  exact (sub_eq_iff_eq_add).2 (by rw [add_comm]; exact hv)

/-- At fixed observed array, the same bare chronological coupling
absorbs the (partial W) energy. The Hessian term tests the full
chronologically routed column, not merely the current block. -/
theorem derivative_equation {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (La Lb : A→L[ℝ]R) (D : Y→R→L[ℝ]A) (W : Y→A) (v : A) {y : Y}
    {D' : Y→L[ℝ](R→L[ℝ]A)} {W' : Y→L[ℝ]A}
    (hD : HasFDerivAt D D' y) (hW : HasFDerivAt W W' y)
    (h : ∀ z,W z=D z ((La+Lb) v + Lb (W z))) (η : Y) :
    W' η=D' η ((La+Lb) v+Lb (W y))+(D y).comp Lb (W' η) := by
  let g : Y→R := fun z=>(La+Lb) v+Lb (W z)
  have hg : HasFDerivAt g (Lb.comp W') y := (Lb.hasFDerivAt.comp y hW).const_add _
  have hh := hD.clm_apply hg
  have he : (fun z=>D z (g z))=W := (funext h).symm
  rw [he] at hh
  have hw := hW.unique hh
  have hη := DFunLike.congr_fun hw η
  simpa only [g,add_apply,comp_apply,ContinuousLinearMap.apply_apply,ContinuousLinearMap.flip_apply,add_comm] using hη

#print axioms vertical_equation
#print axioms derivative_equation
end
end ColdStartV13.VisitStackRawObservedEquation
