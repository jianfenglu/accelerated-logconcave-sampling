import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul

namespace ColdStartV13.VisitStackTestedPullback
open ContinuousLinearMap
open scoped ContDiff
noncomputable section
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Transport the full true twice differentiated read through a
linear coordinate pack. The tested vector is not differentiated. -/
theorem tested_field (P : X→L[ℝ]Y) (g : Y→Z) (hg : ContDiff ℝ 2 g) (x w : X) :
    fderiv ℝ (fun a=>fderiv ℝ (g∘P) a w) x =
      ((ContinuousLinearMap.apply ℝ Z (P w)).comp
        (fderiv ℝ (fderiv ℝ g) (P x))).comp P := by
  have h₁ : Differentiable ℝ g := hg.differentiable (by norm_num)
  have h₂ : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m:=1) (n:=2) (by norm_num)).differentiable (by norm_num)
  have hEq : (fun a=>fderiv ℝ (g∘P) a w)=fun a=>(fderiv ℝ g (P a)) (P w) := by
    funext a
    have h := ((h₁ (P a)).hasFDerivAt.comp a P.hasFDerivAt).fderiv
    exact DFunLike.congr_fun h w
  rw [hEq]
  exact ((ContinuousLinearMap.apply ℝ Z (P w)).hasFDerivAt.comp x
    ((h₂ (P x)).hasFDerivAt.comp x P.hasFDerivAt)).fderiv

/-- The same formula keeps a nonconstant underlying physical probe,
such as position at fixed the observed array, in the actual
differentiation. -/
theorem pointwise_probe {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (P : X→L[ℝ]Y) (g : Y→Z) (hg : ContDiff ℝ 2 g) (w : X)
    (α : T→X) {t : T} (hα : DifferentiableAt ℝ α t) :
    fderiv ℝ (fun t=>fderiv ℝ (g∘P) (α t) w) t =
      (((ContinuousLinearMap.apply ℝ Z (P w)).comp
        (fderiv ℝ (fderiv ℝ g) (P (α t)))).comp P).comp (fderiv ℝ α t) := by
  have h₁ : Differentiable ℝ g := hg.differentiable (by norm_num)
  have h₂ : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m:=1) (n:=2) (by norm_num)).differentiable (by norm_num)
  have hEq : (fun t=>fderiv ℝ (g∘P) (α t) w)=fun t=>(fderiv ℝ g (P (α t))) (P w) := by
    funext a
    have h := ((h₁ (P (α a))).hasFDerivAt.comp (α a) P.hasFDerivAt).fderiv
    exact DFunLike.congr_fun h w
  rw [hEq]
  have hG := (h₂ (P (α t))).hasFDerivAt.comp (α t) P.hasFDerivAt
  have h := ((ContinuousLinearMap.apply ℝ Z (P w)).hasFDerivAt.comp (α t) hG).comp t hα.hasFDerivAt
  simpa only [Function.comp_def,ContinuousLinearMap.apply_apply,ContinuousLinearMap.comp_assoc] using h.fderiv

#print axioms tested_field
#print axioms pointwise_probe
end
end ColdStartV13.VisitStackTestedPullback
