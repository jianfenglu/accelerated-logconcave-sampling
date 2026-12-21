import ColdStartV13.VisitMeanForcePhysicalFrontier
import ColdStartV13.VisitMeanForceZeroGainReferenceLaws
import ColdStartV13.GibbsLowerCurvatureTransport
import ColdStartV13.SourceShiftedPlane
import ColdStartV13.VisitCoefficientPhysicalCube

namespace ColdStartV13.VisitMeanForcePressureGeometry
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitMeanForcePhysicalImpulse
open ColdStartV13.ComparisonTableRead ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitProjectionWeights ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.ComparisonTableTree
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.GibbsCurvature ColdStartV13.HeatFlowVelocity ColdStartV13.ForceMixing
open ColdStartV13.GaussianConvolution ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.ComparisonPosteriorForce ColdStartV13.PosteriorMoments
open ColdStartV13.SourceShiftedPlane ColdStartV13.ScoreAlgebra ColdStartV13.ShiftedPlaneAlgebra
open ColdStartV13.CurvatureBridge
open scoped NNReal ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

open Lean Elab Term Meta in
local elab "pressure_hessian_strongconvex%" : term => do
  let mod := `ColdStartV13.GibbsLowerCurvatureTransport
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ `strongConvex_of_hessian))

def prior (C : Data d) : Measure X := gibbs (scaledPotential C.U C.a)

instance prior_probability (C : Data d) : IsProbabilityMeasure (prior C) :=
  gibbs_probability (scaled_integrable C.pars.1 (gibbs_integrable_of_mode
    (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode))

def rootOf {p n : ℕ} (a : Index p n) : Root p := ⟨(entry a).1.1, by
  let x := entry a
  have hx : x∈ComparisonTableRead.frontier p n := List.get_mem _ _
  obtain ⟨y,hy,he⟩ := frontier_ancestor hx (k:=0) (Nat.zero_le n)
  have hr := congrArg (fun u : Clock p×List (Clock p)=>u.1) he
  change y.1.1=x.1.1 at hr
  change (x.1.1)∈rootIndices p
  rw [←hr]
  unfold ComparisonTableRead.frontier rootNodes at hy
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
  exact hj⟩

theorem path_length {p n : ℕ} (a : Index p n) : (entry a).1.2.length=n :=
  frontier_depth (List.get_mem _ _)

theorem radius_eq {p n : ℕ} (q : ℝ) (a : Index p n) :
    radius q (rootOf a).val (entry a).1.2=leafRadius q a := rfl

/-- Actual Gibbs heat leaf and the comparison frame use the same
posterior force; strong convexity and the Lipschitz derivative are
from its exact normalized Hessian, not assumed at a free leaf. -/
theorem curved (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1) :
    let V := heatPotential (prior C) (r^2)
    let m := C.a/(C.κ+C.a)
    let a : ℝ≥0 := ⟨C.a,C.pars.1.le⟩
    0<m ∧ ContDiff ℝ 2 V ∧ StrongConvexOn (univ : Set X) m V ∧
      LipschitzWith a (fderiv ℝ V) ∧ C.frame.force r=gradient V := by
  intro V m a
  have hEq : V=smoothedPotential (prior C) r := by
    dsimp only [V]
    rw [heatPotential_eq_smoothed _ (sq_pos_of_pos hr),Real.sqrt_sq hr.le]
  have hS : ContDiff ℝ 2 V := by rw [hEq]; exact smoothedPotential_contDiff (prior C) hr
  have hH : HessianBounds V m C.a := by
    rw [hEq]
    exact (v13_normalized_posterior_curvature C.hk C.pars.1 hr hr₁ C.hsc
      (C.hU.differentiable one_ne_zero) C.hlip C.x₀ C.hmode).2.1
  have hSC : StrongConvexOn (univ : Set X) m V := (pressure_hessian_strongconvex%) hS hH
  let F := scaledPotential C.U C.a
  have hF : ContDiff ℝ 1 F := C.hU.comp (contDiff_id.const_smul (Real.sqrt _))
  have hGrad := GainFieldLipschitz.lipschitz_scaled_gradient (C.hU.differentiable one_ne_zero) C.hlip a
  have hZ := scaled_integrable C.pars.1 (gibbs_integrable_of_mode
    (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode)
  have hForce : C.frame.force r=gradient V := by
    rw [hEq,VisitCoefficientPhysicalCube.native_force C r]
    exact funext (meanForce_eq_gradient_smoothed hF hGrad hZ hr)
  have hL : LipschitzWith a (gradient V) := by
    rw [←hForce,VisitCoefficientPhysicalCube.native_force C r]
    exact v13_meanForce_lipschitz (a:=a) C.hk C.pars.1 C.hsc C.hU C.hlip C.x₀ C.hmode hr hr₁
  refine ⟨?_,hS,hSC,lipschitz_fderiv_of_gradient hL,hForce⟩
  unfold m
  exact div_pos C.pars.1 (add_pos_of_nonneg_of_pos (zero_le_one.trans C.hk) C.pars.1)

/-- The literal J has finite conjugate at every physical slope, even
on an exceptional raw-energy slice where a positive bill is infinite. -/
theorem terminal_finite (C : Data d) (g : X) :
    finiteConjugate (heatPotential (prior C) 1) g := by
  have h := curved C (r:=1) one_pos le_rfl
  dsimp only at h
  rw [one_pow] at h
  exact finite_conjugate_of_strong_convex h.1 h.2.1.continuous h.2.2.1 g

#print axioms rootOf
#print axioms path_length
#print axioms curved
#print axioms terminal_finite
end
end ColdStartV13.VisitMeanForcePressureGeometry
