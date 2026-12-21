import ColdStartV13.VisitGainTimeInitialTableGeometry

/-! The two genuinely instantiated initial Hessians have the same
quadratic form at the same old raw point. This does not require choosing
a new frame or averaging a comparison error. -/
namespace ColdStartV13.VisitGainTimeInitialFrameSquare
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitActualPathHessianPrice ColdStartV13.VisitPositionHessianRoot
open ColdStartV13.VisitGainTimeInitialDirectBorel
open ColdStartV13.VisitGainTimeInitialTableGeometry (radius retained)
open ColdStartV13.VisitGainTimeInitialDirectGeometry (geometry)
open ColdStartV13.VisitCoefficientSplitArray (keep)
open ColdStartV13.VisitInitialEntropyJointTest (clipClock clipClock_eq)
open ColdStartV13.VisitMeanForcePressureGeometry (prior)
open ColdStartV13.VisitMeanForcePhysicalHessian (gradient_clm)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.HeatFlowVelocity ColdStartV13.GaussianConvolution
open scoped RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (s : ℝ) (x z : X) (y : ArraySpace (Total C.p C.H+1) d) :
    let B := pathFrame C.U C.a (C.w t u none).d (C.reg ht u none) x (C.obs t u none x)
    let q : TestParam d := (t,((s,x),(readBlock ((0:Fin (Total C.p C.H)).castSucc) y,z)))
    ‖B (keep y) z‖^2=‖HessRoot C q z‖^2 := by
  intro B q
  let w := (C.w t u none).d
  let V := pathPotential C.U C.a w
  let X₀ := pathRead x w (C.obs t u none x) (keep y)
  let X₁ := centre C (clipped q)
  have hC : X₀=X₁ := retained C ht u s x z y
  have hV₀ : 0<1-t^2 := by
    nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hV : V=heatPotential (prior C) (1-t^2) := by
    change smoothedPotential (prior C) (pathRadius w)=_
    rw [show pathRadius w=Real.sqrt (1-t^2) from radius C t u]
    exact (heatPotential_eq_smoothed (prior C) hV₀).symm
  have hR : ContDiff ℝ 2 V := C.reg ht u none
  have hPSD (x w : X) : 0≤fderiv ℝ (fderiv ℝ V) x w w :=
    ((path_potential_regular C.hk C.pars.1 (C.gain ht u none) C.hU C.hsc C.hlip C.x₀ C.hmode).2.1 x w).1
  have hQ := hessianRoot_inner V hR hPSD X₀ z z
  rw [hessianRoot_adjoint,real_inner_self_eq_norm_sq] at hQ
  have hHeat : ContDiff ℝ 2 (heatPotential (prior C) (1-t^2)) := hV ▸ hR
  have hG := (gradient_clm (heatPotential (prior C) (1-t^2)) hHeat X₁).2 z z
  let H := VisitGainTimeInitialHessian.matrix C t X₁
  have hInner : inner ℝ (H z) z=
      fderiv ℝ (fderiv ℝ (heatPotential (prior C) (1-t^2))) X₁ z z := hG
  have hRoot := (geometry C q).2.1 z
  change ‖HessRoot C q z‖^2 = inner ℝ z (VisitGainTimeInitialHessian.matrix C (clipClock t) X₁ z) at hRoot
  rw [clipClock_eq ht] at hRoot
  calc
    _ = fderiv ℝ (fderiv ℝ V) X₀ z z := hQ
    _ = fderiv ℝ (fderiv ℝ (heatPotential (prior C) (1-t^2))) X₁ z z := by rw [hV,hC]
    _ = inner ℝ (H z) z := hInner.symm
    _ = _ := (real_inner_comm _ _).trans hRoot.symm

#print axioms actual
end
end ColdStartV13.VisitGainTimeInitialFrameSquare
