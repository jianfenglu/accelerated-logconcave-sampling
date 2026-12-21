import ColdStartV13.VisitGainTimeInitialFullInversePrice
import ColdStartV13.VisitGainTimeInitialFullHessianPrice
import ColdStartV13.VisitGainTimeInitialFourthScale

/-! Choose the literal original continuous initial chart with explicit
global derivative prices. The same replacement and its inverse are used
for the old phase law under every precision. -/
namespace ColdStartV13.VisitGainTimeInitialFullChartPrice
open Set MeasureTheory ContinuousLinearMap
open scoped NNReal
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitFullArrayChart
open ColdStartV13.VisitFreshChartControls (initial_control)
open ColdStartV13.VisitInitialPhysicalCotangent (initial_is_b)
open ColdStartV13.VisitLiteralTimeVelocity (chartT)
open ColdStartV13.VisitRootMomentumInverse (initialMomentumAt)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "S" => State d n

theorem replace_smooth (R : X→L[ℝ]A) (g : X→X→X)
    (hG : ContDiff ℝ 3 (fun y : X×X=>g y.1 y.2)) :
    ContDiff ℝ 3 (replaceRow R g) := by
  have hR : ContDiff ℝ 3 (fun z : S=>R.adjoint z.2) := R.adjoint.contDiff.comp contDiff_snd
  have hf := hG.comp (contDiff_fst.prodMk hR)
  exact contDiff_fst.prodMk (contDiff_snd.add (R.contDiff.comp (hf.sub hR)))

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (R : X→L[ℝ]A) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X) :
    ∃ e : S≃S, (∀z,e z=chartT C.frame C.p1 R (t,z)) ∧
      ContDiff ℝ 3 e ∧ ContDiff ℝ 3 e.symm ∧
      LipschitzWith (10:NNReal) e.symm ∧
      ∀z,‖fderiv ℝ (fderiv ℝ e) z‖≤117440512 := by
  obtain ⟨D,hD,hS,hI,_⟩ := VisitGainTimeInitialSideMultiplier.actual C ht
  let e := rowEquiv R hR D
  let θ (x : X) : X≃ᵐX := ⟨D x,(hS.continuous.comp
      (continuous_const.prodMk continuous_id)).measurable,
    (hI.continuous.comp (continuous_const.prodMk continuous_id)).measurable⟩
  have hE (x z : X) : θ x z=initialMomentumAt C.frame C.p1 ((2*t,x),z) :=
    (hD x z).trans (initial_is_b C.frame C.p1 t x z).symm
  have hA : 90≤C.A := by have := C.hA; omega
  have hv : 2*t∈Icc (0:ℝ) 1 := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  obtain ⟨_,hChart⟩ := initial_control hA C.k16 (show C.k=2^C.s from rfl) C.cut C.hk C.hsc C.hU
    C.hlip C.x₀ C.hmode (2*t) hv θ hE
  have he (y : S) : e y=chartT C.frame C.p1 R (t,y) := by
    change replaceRow R (fun x z=>D x z) y=
      replaceRow R (fun x z=>initialMomentumAt C.frame C.p1 ((2*t,x),z)) y
    exact congrArg (fun g : X→X→X=>replaceRow R g y) (funext (fun x=>funext (hE x)))
  refine ⟨e,he,replace_smooth R (fun x z=>D x z) hS,
    replace_smooth R (fun x z=>(D x).symm z) hI,?_,?_⟩
  · exact VisitGainTimeInitialFullInversePrice.actual R hR D (hS.differentiable (by norm_num))
      (hI.differentiable (by norm_num)) hChart
  · intro z
    exact (VisitGainTimeInitialFullHessianPrice.actual C ht R hR D hD z).trans
      (VisitGainTimeInitialFourthScale.hessian C)

#print axioms replace_smooth
#print axioms actual
end
end ColdStartV13.VisitGainTimeInitialFullChartPrice
