import ColdStartV13.VisitActualInitialTimePDE
import ColdStartV13.VisitMovingRelativeNativeScore
import ColdStartV13.VisitInitialPhysicalFields

namespace ColdStartV13.VisitInitialEntropyMaterial
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTimeChartJacobi ColdStartV13.VisitChartDivergence
open ColdStartV13.VisitInitialReferencePDE ColdStartV13.VisitMovingRelativeNativeScore
open ColdStartV13.VisitInitialPhysicalFields ColdStartV13.FisherHeatPointwise
open scoped RealInnerProductSpace
noncomputable section

section Chain
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem material_partial (L : ℝ×E→ℝ) (Y : ℝ→E) (t : ℝ) (v : E) (w : ℝ)
    (hL : DifferentiableAt ℝ L (t,Y t)) (hY : HasDerivAt Y v t)
    (hTime : HasDerivAt (fun s=>L (s,Y t)) w t) :
    HasDerivAt (fun s=>L (s,Y s)) (w+fderiv ℝ (fun z=>L (t,z)) (Y t) v) t := by
  let D := fderiv ℝ L (t,Y t)
  have h₀ : HasDerivAt (fun s=>L (s,Y t)) (D (1,0)) t :=
    hL.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (Y t)))
  have h₁ : fderiv ℝ (fun z=>L (t,z)) (Y t) v=D (0,v) := by
    exact congrArg (fun T : E→L[ℝ]ℝ=>T v)
      ((hL.hasFDerivAt.comp (Y t) (hasFDerivAt_prodMk_right (𝕜:=ℝ) t (Y t))).fderiv)
  have h := hL.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hY)
  change HasDerivAt (fun s=>L (s,Y s)) (D (1,v)) t at h
  have he : D (1,v)=w+fderiv ℝ (fun z=>L (t,z)) (Y t) v := by
    rw [h₁,←h₀.unique hTime,←map_add]
    simp
  exact h.congr_deriv he
end Chain

variable {d n : ℕ}
local notation "E" => State d n
local notation "X" => Space d

/-- Exact true reference/chart log defect expressed on the fixed raw
physical array law. The expectation uses the original μ, not a
different source chosen at each clock time. -/
def j (P : Measure X) (R : X→L[ℝ]ArraySpace n d) (T : ℝ×E→E)
    (t : ℝ) (y : E) :=
  Real.log (rdens P R 0 y) - Real.log |(jac T t y).det| -
    Real.log (rdens P R t (T (t,y)))

/-- Material derivative of the actual initial log defect before the
true observed-law Haar adjoint. Native e and reference B are exactly
the e/B of the named initial clock, and V is their physical difference. -/
theorem derivative (P : Measure X) [IsProbabilityMeasure P]
    (R : X→L[ℝ]ArraySpace n d) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X)
    (T : ℝ×E→E) (hT : ContDiff ℝ 2 T) (t : ℝ) (ht : 0<1-t^2)
    (e : E≃E) (he : ∀ y,e y=T (t,y)) (hi : ContDiff ℝ 2 e.symm) (y : E)
    (hW : Differentiable ℝ (adv T e t))
    (hB : Differentiable ℝ (initVel (logDensity P (1-t^2)) R t)) :
    let B := initVel (logDensity P (1-t^2)) R t
    let V := fun x=>adv T e t x-B x
    HasDerivAt (fun s=>j P R T s y)
      (-div V (e y)-fderiv ℝ (Real.log ∘ rdens P R t) (e y) (V (e y))) t := by
  intro B V
  let Y := fun s : ℝ=>T (s,y)
  let L := fun v : ℝ×E=>Real.log (rdens P R v.1 v.2)
  let W := adv T e t
  have hY₀ : HasDerivAt Y (vel T t y) t :=
    ((hT.differentiable (by norm_num) (t,y)).hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
  have hey : Y t=e y := (he y).symm
  have hVel : W (e y)=vel T t y := by unfold W adv; rw [e.symm_apply_apply]
  have hY : HasDerivAt Y (W (Y t)) t := by rw [hey,hVel];exact hY₀
  have hL : DifferentiableAt ℝ L (t,Y t) :=
    (ref_log_smooth P R t ht (Y t)).differentiableAt (by norm_num)
  have hRef := initial_reference_continuity P R hR t ht (Y t)
  dsimp only at hRef
  have hMat := material_partial L Y t (W (Y t))
    (-div B (Y t)-fderiv ℝ (Real.log ∘ rdens P R t) (Y t) (B (Y t))) hL hY hRef
  dsimp only [L] at hMat
  rw [hey] at hMat
  change HasDerivAt (fun s=>Real.log (rdens P R s (Y s)))
    (-div B (e y)-fderiv ℝ (Real.log ∘ rdens P R t) (e y) (B (e y))+
      fderiv ℝ (Real.log ∘ rdens P R t) (e y) (W (e y))) t at hMat
  have hJac := time_jacobi T hT t y e he (hi.differentiable (by norm_num))
  have H := ((hasDerivAt_const t (Real.log (rdens P R 0 y))).sub hJac).sub hMat
  have hdiv : div V (e y)=div W (e y)-div B (e y) :=
    congrFun (divsub hW hB) (e y)
  change HasDerivAt (fun s=>j P R T s y) _ t at H
  apply H.congr_deriv
  rw [hdiv]
  change _ = -(div W (e y)-div B (e y)) -
    fderiv ℝ (Real.log ∘ rdens P R t) (e y) (W (e y)-B (e y))
  rw [map_sub]
  dsimp only [W]
  ring

#print axioms material_partial
#print axioms derivative
end
end ColdStartV13.VisitInitialEntropyMaterial
