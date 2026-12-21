import ColdStartV13.VisitStackAuxiliaryBPNativeShear
import ColdStartV13.VisitChartContinuity
import ColdStartV13.VisitStackAuxiliaryLayerDetAlgebra

namespace ColdStartV13.VisitStackAuxiliaryBPShearDensity
open ContinuousLinearMap Module
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitStackAuxiliaryBPNativeShear (shearPack shearAmbient unshearAmbient)
open ColdStartV13.VisitChartContinuity (obs)
open scoped ContDiff
noncomputable section
variable {p h d : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (M p h) d
local notation "T" => State d (M p h)
local notation "S" => VisitTerminalAllNodeTape.B p h d

/-- The actual reverse shear adds a linear perturbation whose output
is purely spatial and whose input reads only the unchanged bank. -/
theorem inverse_shear_det (t : ℝ) : (unshearAmbient (p:=p) (h:=h) (d:=d) t).det=1 := by
  let Q : A→L[ℝ]X := -(t • readBlock (slot (p:=p) (h:=h) none))
  let K : Module.End ℝ T :=
    ((Q.comp (ContinuousLinearMap.snd ℝ X A)).prod (0 : T→L[ℝ]A)).toLinearMap
  let P : Module.End ℝ T :=
    ((0 : T→L[ℝ]X).prod (ContinuousLinearMap.snd ℝ X A)).toLinearMap
  have hPK : P*K=0 := by
    apply LinearMap.ext
    intro x
    change ((0:X),(0:A))=0
    rfl
  have hKP : K*P=K := by
    apply LinearMap.ext
    intro x
    change (Q x.2,(0:A))=(Q x.2,0)
    rfl
  have hU : (unshearAmbient (p:=p) (h:=h) (d:=d) t).toLinearMap=1+K := by
    apply LinearMap.ext
    intro x
    change (x.1-t • readBlock (slot (p:=p) (h:=h) none) x.2,x.2)=
      (x.1+Q x.2,x.2+0)
    simp [Q,sub_eq_add_neg]
  have hDet := VisitStackAuxiliaryLayerDetAlgebra.one_add_of_switched_zero K P hPK
  rw [hKP] at hDet
  change LinearMap.det (unshearAmbient (p:=p) (h:=h) (d:=d) t).toLinearMap=1
  rw [hU,hDet]

/-- Exact positive density formula after the literal physical
terminal shear. This follows just from the original inverse
chart, chain rule and the actual unit determinant of the shear. -/
theorem actual (E : S≃S) (t : ℝ) (f : T→ℝ)
    (_hf : ContDiff ℝ 2 f) (_hfP : ∀x,0<f x)
    (_hC₀ : ContDiff ℝ 3 (native E)) (hI₀ : ContDiff ℝ 3 (native E).symm)
    (_hC₁ : ContDiff ℝ 3 (native (E.trans (shearPack t))))
    (_hI₁ : ContDiff ℝ 3 (native (E.trans (shearPack t))).symm) :
    ∀y,obs (native (E.trans (shearPack t))) f (shearAmbient t y)=obs (native E) f y := by
  let C₀ := native E
  let C₁ := native (E.trans (shearPack t))
  let U : T→L[ℝ]T := unshearAmbient t
  let F := shearAmbient (p:=p) (h:=h) (d:=d) t
  have hC : (⇑C₁.symm)=(⇑C₀.symm) ∘ ⇑U :=
    funext (VisitStackAuxiliaryBPNativeShear.inverse E t)
  have hu (y : T) : U (F y)=y := by
    change (y.1+t • peek (slot none) y-t • peek (slot none) y,y.2)=y
    rw [add_sub_cancel_right]
  have hdet : U.det=1 := inverse_shear_det (p:=p) (h:=h) (d:=d) t
  intro y
  change obs C₁ f (F y)=obs C₀ f y
  unfold obs
  rw [hC,Function.comp_apply,hu]
  rw [fderiv_comp (F y) (hI₀.differentiable (by decide) (U (F y))) U.differentiableAt,U.fderiv,hu]
  change |LinearMap.det ((fderiv ℝ C₀.symm y).toLinearMap.comp U.toLinearMap)| * f (C₀.symm y)=_
  rw [LinearMap.det_comp,show LinearMap.det U.toLinearMap=1 from hdet,mul_one]

end
end ColdStartV13.VisitStackAuxiliaryBPShearDensity
#print axioms ColdStartV13.VisitStackAuxiliaryBPShearDensity.inverse_shear_det
#print axioms ColdStartV13.VisitStackAuxiliaryBPShearDensity.actual
