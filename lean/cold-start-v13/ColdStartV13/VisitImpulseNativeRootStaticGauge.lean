import ColdStartV13.VisitInitialEntropyNativeGauge
import ColdStartV13.VisitFreshInitialLogPrices
import ColdStartV13.VisitFreshPiola
import ColdStartV13.VisitFreshChartControls
import ColdStartV13.VisitChartContinuity
import ColdStartV13.VisitTimeChartJacobi
import ColdStartV13.VisitInitialScheduledForceSmooth
import ColdStartV13.VisitInitialPhysicalCotangent
import ColdStartV13.VisitInitialOutputMarkedEnergy
import ColdStartV13.VisitImpulseConcreteClockCore

namespace ColdStartV13.VisitImpulseNativeRootStaticGauge
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitInitialEntropyMaterial ColdStartV13.VisitTimeChartJacobi
open ColdStartV13.VisitInitialReferencePDE ColdStartV13.VisitFullArrayChart
open ColdStartV13.VisitInitialEntropyRootDet ColdStartV13.VisitInitialEntropyGaussianSpectators
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitCoefficientInitialNativeLag
open ColdStartV13.VisitFreshChartControls
open ColdStartV13.VisitLiteralTimeVelocity ColdStartV13.VisitRootMomentumInverse
open ColdStartV13.ComparisonTableTree ColdStartV13.InitialBlockCoordinates ColdStartV13.VisitImpulseInitialRead
open ColdStartV13.VisitFreshNativeLag
open ColdStartV13.VisitFreshInitialLogPrices ColdStartV13.VisitFreshPiola
open ColdStartV13.VisitInitialScheduledForceSmooth ColdStartV13.VisitChartContinuity
open ColdStartV13.VisitInitialOutputMarkedEnergy ColdStartV13.VisitInitialPhysicalCotangent
open ColdStartV13.GibbsCurvature ColdStartV13.FisherHeatPointwise
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "E" => State d n

/-- The terminal scalar of the original initial clock is the very
same Gaussian kinetic RN defect plus old/new heat-reference term as
the root step of the static tree. This is a pointwise statement on
the actual root read, so no density witness selection enters it. -/
theorem actual (C : Data d) (R : X→L[ℝ]ArraySpace n d)
    (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X) (y : E) :
    let P := gibbs (scaledPotential C.U C.a)
    let z := R.adjoint y.2
    let B := initialBlock C.frame (y.1,z)
    j P R (chartT C.frame C.p1 R) (1/2) y =
      Real.log (stdDensity z)-Real.log (stdDensity B)-
        Real.log (fderiv ℝ (fun v : X=>initialBlock C.frame (y.1,v)) z).det +
        (logDensity P 1 y.1-logDensity P (1-(1/2:ℝ)^2) (y.1+(1/2:ℝ) • B)) := by
  intro P z B
  let c : ℝ := 1/2
  let T := chartT C.frame C.p1 R
  have hA : 90≤C.A := by have := C.hA; omega
  have hu : 2*c∈Icc (0:ℝ) 1 := by norm_num [c]
  have hr : 0<1-c^2 := by norm_num [c]
  let : IsProbabilityMeasure P := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc
      C.hU.continuous C.x₀ C.hmode))
  obtain ⟨θ,hθ,_,_,_,_⟩ := actual_initial_prices hA C.k16 rfl C.cut C.hk C.hsc
    C.hU C.hlip C.x₀ C.hmode (2*c) hu
  have hθM : Matches C c θ := hθ
  obtain ⟨hΘ,hΘpos⟩ := initial_control hA C.k16 rfl C.cut
    C.hk C.hsc C.hU C.hlip C.x₀ C.hmode (2*c) hu θ hθM
  let D := initialBlock C.frame
  have hDθ (x z : X) : θ x z=D (x,z) := by
    have h := hθM x z
    rw [show 2*c=1 by norm_num [c]] at h
    exact h.trans (actual_Bc C.frame C.p1 x z)
  have hDif : Differentiable ℝ D := by
    have hEq : D=fun z : X×X=>θ z.1 z.2 := funext (fun z=>(hDθ z.1 z.2).symm)
    rw [hEq]
    exact hΘ.differentiable (by norm_num)
  have hpos (x z : X) : 0<(fderiv ℝ (θ x) z).det := by
    rw [←jac_eq_fibre (fun a : X×X=>θ a.1 a.2) (hΘ.differentiable (by norm_num)) (x,z)]
    exact (hΘpos (x,z)).1
  have hTe (v : E) : T (c,v)=replaceRow R (fun x z=>D (x,z)) v := by
    unfold T chartT
    rw [show (fun x z=>initialMomentumAt C.frame C.p1 ((2*c,x),z)) =
      (fun x z=>D (x,z)) from funext (fun x=>funext (fun z=>
        (initial_is_b C.frame C.p1 c x z).trans
          ((literal C c hθM x z).symm.trans (hDθ x z))))]
  have hF := actual_force_rows hA C.k16 rfl C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode
  have hT : Differentiable ℝ T := (chart_smooth C.frame C.p1 hF R).differentiable (by norm_num)
  have hJ : (jac T c y).det=(fderiv ℝ (fun v : X=>D (y.1,v)) z).det := by
    rw [←jac_slice hT,show (fun x=>T (c,x))=replaceRow R (fun x z=>D (x,z)) from funext hTe,
      replace_det R hR D hDif y]
  have hPos : 0<(fderiv ℝ (fun v : X=>D (y.1,v)) z).det := by
    rw [show (fun v : X=>D (y.1,v))=⇑(θ y.1) from funext (fun v=>(hDθ y.1 v).symm)]
    exact hpos y.1 z
  have hRef := reference_difference P R hR (fun x z=>D (x,z)) c hr y
  dsimp only at hRef
  rw [smoothed_log,Real.sq_sqrt hr.le,smoothed_log,one_pow] at hRef
  have hStd : Real.log (stdDensity z)-Real.log (stdDensity B)=(1/2:ℝ)*(‖B‖^2-‖z‖^2) := by
    have h₀ : 0 < ((Real.sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ X := by positivity
    unfold stdDensity
    rw [Real.log_mul h₀.ne' (Real.exp_pos _).ne',Real.log_mul h₀.ne' (Real.exp_pos _).ne',
      Real.log_exp,Real.log_exp]
    ring
  change j P R T c y=_
  unfold j
  rw [hTe,hJ,abs_of_pos hPos]
  change Real.log (rdens P R 0 y)-Real.log (rdens P R c (replaceRow R (fun x z=>D (x,z)) y)) =
    (1/2:ℝ)*(‖B‖^2-‖z‖^2) + (-logDensity P (1-c^2) (y.1+c • B))-(-logDensity P 1 y.1) at hRef
  linarith only [hRef,hStd]

end
end ColdStartV13.VisitImpulseNativeRootStaticGauge
#print axioms ColdStartV13.VisitImpulseNativeRootStaticGauge.actual
