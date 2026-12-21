import ColdStartV13.V0808DirectT4ClockLowerRead
import ColdStartV13.VisitActualRawGaussianBounds
import ColdStartV13.VisitTameChartDensity
import ColdStartV13.V0808MixedHeldScheduledOU

/-! Full upper ambient log derivative, on the exact original positive
upper factor. Existing raw Gaussian control is carried through the
actual priced root chart, and continuous density uniqueness prevents
changing the selected Haar representative. -/
namespace ColdStartV13.V0808DirectT4ClockUpperTame
open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff
open ColdStartV13.VisitArrayConditioning (Space lift lift_isometry)
open ColdStartV13.VisitSparePhysical (basis basis_unit)
open ColdStartV13.VisitNativeAncestralDensity (vol)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitFullArrayChart (rowEquiv)
open ColdStartV13.VisitRootMomentumInverse (actual_initial_momentum_diffeomorphism_three_price)
open ColdStartV13.VisitStackPriceCalculus (Priced)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808MixedHeldScheduledOU (density_unique)
open private row_priced from ColdStartV13.V0808DirectT4ClockLowerRead
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem forward_price (D : Inputs d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) : Priced E := by
  let C := D.C
  let R := D.rootMap
  obtain ⟨B,θ,hBθ,hLit,_,_,_,_,hOn,_,_⟩ :=
    V0808InitialPositionSelectedChart.actual C ht D.root E he
  have hA : 90≤C.A := by have := C.hA; omega
  have hv : 2*t∈Icc (0:ℝ) 1 :=
    ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  obtain ⟨B',hB',_,_,_,hPF,_⟩ :=
    actual_initial_momentum_diffeomorphism_three_price (depth:=0)
      hA C.k16 (show C.k=2^C.s from rfl) C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode (2*t) hv
  have hSame : B=B' :=
    funext (fun x=>Equiv.ext (fun z=>(hBθ x z).trans ((hLit x z).trans (hB' x z).symm)))
  have hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X := lift_isometry _ (basis_unit D.root)
  have hEE : E=rowEquiv R hR B := Equiv.ext hOn
  rw [hEE,hSame]
  exact row_priced R (fun x=>⇑(B' x)) hPF

theorem ratio (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hv : 10≤v)
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (rv : D.Factor E v) :
    TameRatio rv.fullDensity 1 := by
  obtain ⟨hE,hEi,hI⟩ := V0808DirectT4ClockLowerRead.chart D.C ht D.root E he
  have hF := forward_price D ht E he
  obtain ⟨f,hLaw,hf,hP,⟨M,hM,hR⟩,C,c,L,l,hC,hc,hL,hl,hU,hLow⟩ :=
    VisitActualRawGaussianBounds.actual_native_raw_gaussian_bounds D.C.frame D.depth hξ D.hist
      D.step D.H D.nw D.time D.C.p1 D.g₁ D.g₂ D.paths hpaths D.reduction
      (fun j=>(D.reduction_bounds j).1) (fun j=>(D.reduction_bounds j).2) hv
  have hT : TameRatio f 1 :=
    ⟨hf.of_le (by norm_num),C,L,c,l,M,hC,hL,hc,hl,hM.le,hU,hLow,
      (fun y=>by simpa only [pow_one] using hR y)⟩
  let m := vol d (D.count+1)
  let : m.IsAddHaarMeasure := by unfold m vol; infer_instance
  let g : D.Ambient→ℝ := obs E f
  have h := VisitTameChartDensity.tame_density_after_priced_chart m E hE hEi hF hI f hf hT
  have hLaw' : D.fullLaw E v=RelativeDeBruijn.densityLaw m g := by
    unfold Inputs.fullLaw
    rw [hLaw]
    exact h.1
  have hG : ContDiff ℝ 2 g := h.2.1
  have hGR : TameRatio g 1 := h.2.2
  have hG₀ (y : D.Ambient) : 0≤g y :=
    mul_nonneg (abs_nonneg _) (hP (E.symm y)).le
  have hEq : g=rv.fullDensity := density_unique g rv.fullDensity hG.continuous
    rv.fullSmooth.continuous hG₀ (fun y=>(rv.fullPos y).le) (hLaw'.symm.trans rv.fullLaw)
  exact hEq ▸ hGR

theorem actual (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hv : 10≤v)
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (rv : D.Factor E v) :
    ∃ K : ℝ,0≤K ∧ ∀ y : D.Ambient,
      ‖fderiv ℝ (fun z=>Real.log (rv.fullDensity z)) y‖≤K*(1+‖y‖) := by
  obtain ⟨_,_,_,_,_,K,_,_,_,_,hK,_,_,hD⟩ := ratio D hξ hpaths ht hv E he rv
  refine ⟨K,hK,fun y=>?_⟩
  have hp : 0<rv.fullDensity y := rv.fullPos y
  have hf : DifferentiableAt ℝ rv.fullDensity y :=
    rv.fullSmooth.differentiable (by norm_num) y
  rw [fderiv.log hf hp.ne',norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  have hDy : ‖fderiv ℝ rv.fullDensity y‖≤K*(1+‖y‖)*rv.fullDensity y := by
    simpa only [pow_one] using hD y
  calc
    _ ≤ (rv.fullDensity y)⁻¹*(K*(1+‖y‖)*rv.fullDensity y) :=
      mul_le_mul_of_nonneg_left hDy (inv_nonneg.mpr hp.le)
    _ = K*(1+‖y‖)*((rv.fullDensity y)⁻¹*rv.fullDensity y) := by ring
    _ = K*(1+‖y‖) := by rw [inv_mul_cancel₀ hp.ne',mul_one]

end
end ColdStartV13.V0808DirectT4ClockUpperTame
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockUpperTame.forward_price
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockUpperTame.ratio
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockUpperTame.actual
