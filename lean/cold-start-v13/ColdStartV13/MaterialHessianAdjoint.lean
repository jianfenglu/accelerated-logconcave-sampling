import ColdStartV13.GainHeatTilt
import ColdStartV13.GainHeatNormalizedOperator
import ColdStartV13.GainHeatSpatialEnergy

/-! The weighted commuting derivative of the true material posterior
Hessian. The gradient factor of the gain cancels before taking any
spatial derivatives or invoking a weighted Bochner estimate. -/
namespace ColdStartV13.MaterialHessianAdjoint

open Set InnerProductSpace
open Finset (mul_sum sum_add_distrib)
open ColdStartV13.GaussianSobolev (V basisDir partialD)
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.GaussianConvolution
open ColdStartV13.RelativeDeBruijn ColdStartV13.FisherSpatialCalculus
open ColdStartV13.GainHeatHessian ColdStartV13.GainHeatTilt ColdStartV13.GainHeatNormalizedOperator
open ColdStartV13.WeightedRowBochner ColdStartV13.GainActualForwardClock
open ColdStartV13.HeatMomentJoint (smoothed_potential_joint_contDiffOn positiveVariance)
open private directional_affine from ColdStartV13.GainHeatTilt
open private adjoint_C1 from ColdStartV13.WeightedRowBochner
open scoped NNReal ContDiff Topology BigOperators
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "W" => V ι

set_option maxHeartbeats 650000 in
/-- Actual spatial derivative of the tested material Hessian that occurs
in the second horizontal coefficient. The weighted divergence uses the
original tilted law. There is no residual denominator in the gain. -/
theorem actual_material_weighted_spatial_commute {U : W→ℝ} {κ a r t : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (ht : 0<t) (ht1 : t<1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : W) (hmode : ∀ x,U x₀≤U x) (x u v : W) (k : ι) (z : W) :
    let F := scaledPotential U a
    let μ := gibbs F
    let f := meanForce μ F
    let R := Real.sqrt (1-t^2)
    let ρ := r*R
    let c := r*t
    let y := fun q : W=>x+c • q
    let P := smoothedPotential μ ρ
    let H := hessEntry P u v
    let M := fun q : W => (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (ρ,y q)
      (-r*t/R,r • q+c • (-r • f ρ (y q)))).comp (ContinuousLinearMap.inr ℝ ℝ W)
    let V₀ := tiltPotential P x c
    let B := fun j q=>r*directional H (basisDir j) (y q)
    let U₁ := fun j q=>hessEntry P u (basisDir j) (y q)
    let U₂ := fun j q=>hessEntry P v (basisDir j) (y q)
    partialD k (fun q=>inner ℝ u (M q v)) z =
      divergence V₀ (fun j=>partialD k (B j)) z +
      (∑ j,partialD k (partialD j V₀) z*B j z) +
      (2*r^2*t)*(∑ j,(U₁ j z*partialD k (U₂ j) z+U₂ j z*partialD k (U₁ j) z)) := by
  intro F μ f R ρ c y P H M V₀ B U₁ U₂
  have hR : 0<R := Real.sqrt_pos.mpr (by nlinarith [mul_pos (sub_pos.mpr ht1) (show 0<1+t by linarith)])
  have hρ : 0<ρ := mul_pos hr hR
  have hZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  let _ : MeasureTheory.IsProbabilityMeasure μ := gibbs_probability hZ
  have hY : ContDiff ℝ 5 y := by unfold y; fun_prop
  have hP : ContDiff ℝ 5 P := by
    have hp := smoothed_potential_joint_contDiffOn μ 5
    have hc : ContDiff ℝ 5 (fun q : W=>(ρ,q)) := contDiff_const.prodMk contDiff_id
    exact contDiffOn_univ.mp (hp.comp hc.contDiffOn (fun _ _=>hρ))
  have hHc (a b : W) : ContDiff ℝ 3 (hessEntry P a b) := by
    unfold hessEntry
    exact directional_contDiff (n:=3) (directional_contDiff (n:=4) (by convert hP using 1; norm_num) a) b
  have hVc : ContDiff ℝ 2 V₀ := by
    unfold V₀ tiltPotential GaussianSobolev.potential
    exact (contDiff_const.mul (contDiff_norm_sq ℝ)).add
      ((hP.of_le (by norm_num)).comp (hY.of_le (by norm_num)))
  have hBc (j : ι) : ContDiff ℝ 2 (B j) := by
    exact contDiff_const.mul ((directional_contDiff (n:=2) (by convert hHc u v using 1; norm_num) (basisDir j)).comp
      (hY.of_le (by norm_num)))
  have hUC (j : ι) : ContDiff ℝ 1 (U₁ j) ∧ ContDiff ℝ 1 (U₂ j) :=
    ⟨((hHc u (basisDir j)).of_le (by norm_num)).comp (hY.of_le (by norm_num)),
     ((hHc v (basisDir j)).of_le (by norm_num)).comp (hY.of_le (by norm_num))⟩
  have hG (j : ι) : tiltGrad H x c j=fun q=>t*B j q := by
    funext q
    change directional (fun w=>H (x+c • w)) (basisDir j) q = _
    rw [directional_affine _ ((hHc u v).differentiable (by norm_num))]
    change (r*t)*directional H (basisDir j) (y q)=t*(r*directional H (basisDir j) (y q))
    ring
  have hAdj (j : ι) (q : W) :
      adjoint V₀ j (tiltGrad H x c j) q=t*adjoint V₀ j (B j) q := by
    rw [hG j]
    unfold adjoint
    rw [show partialD j (fun w=>t*B j w) q=t*partialD j (B j) q from
      congrFun (directional_const_mul ((hBc j).differentiable (by norm_num)) t (basisDir j)) q]
    ring
  have hCancel (q : W) : divergence V₀ (tiltGrad H x c) q/t=divergence V₀ B q := by
    unfold divergence
    simp_rw [hAdj,← mul_sum]
    exact mul_div_cancel_left₀ _ ht.ne'
  have hMat : (fun q=>inner ℝ u (M q v))=
      (fun q=>divergence V₀ B q+(2*r^2*t)*∑ j,U₁ j q*U₂ j q) := by
    funext q
    let d := r • q+c • (-r • f ρ (y q))
    let S := Ioi (0:ℝ) ×ˢ (Set.univ : Set W)
    have hp : (ρ,y q)∈S := ⟨hρ,mem_univ _⟩
    have hF : ContDiffOn ℝ 2 (Function.uncurry f) S :=
      actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 2
    have hJ : ContDiffAt ℝ 2 (Function.uncurry f) (ρ,y q) :=
      (hF _ hp).contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hp)
    have hEq := centerJacobian_derivative_eq_uncurry hJ (-r*t/R,d)
    have hId := centerJacobian_test_derivative hk ha hρ hU hsc hLip x₀ hmode
      (y q) u v (-r*t/R) d
    change inner ℝ u ((fderiv ℝ (fun p : ℝ×W=>fderiv ℝ (f p.1) p.2)
      (ρ,y q) (-r*t/R,d)) v)=_ at hId
    rw [hEq] at hId
    have hT := v13_radius_transport_tilted_divergence hk ha hr ht ht1 hU hsc hLip x₀ hmode x q u v
    change inner ℝ u (M q v)=_ at hId
    change _=divergence V₀ (tiltGrad H x c) q/t+(2*r^2*t)*∑ j,U₁ j q*U₂ j q at hT
    rw [hCancel] at hT
    exact hId.trans hT
  have hD : ∀ j,Differentiable ℝ (adjoint V₀ j (B j)) :=
    fun j=>(adjoint_C1 hVc (hBc j) j).differentiable_one
  have hF (j : ι) : Differentiable ℝ (fun q=>U₁ j q*U₂ j q) :=
    (hUC j).1.differentiable_one.mul (hUC j).2.differentiable_one
  rw [hMat]
  change directional (fun q=>divergence V₀ B q+(2*r^2*t)*∑ j,U₁ j q*U₂ j q) (basisDir k) z=_
  unfold divergence
  rw [directional_add (Differentiable.fun_sum (fun j _=>hD j))
    ((Differentiable.fun_sum (fun j _=>hF j)).const_mul _)]
  rw [directional_sum hD,directional_const_mul (Differentiable.fun_sum (fun j _=>hF j)),
    directional_sum hF]
  have hRD (j : ι) := directional_mul (hUC j).1.differentiable_one
    (hUC j).2.differentiable_one (basisDir k)
  have hComm (j : ι) := weighted_adjoint_comm V₀ hVc (hBc j) k j z
  simp_rw [hRD]
  change (∑ j,partialD k (adjoint V₀ j (B j)) z)+_ = _
  simp_rw [hComm,sum_add_distrib]
  rfl

end
end ColdStartV13.MaterialHessianAdjoint

#print axioms ColdStartV13.MaterialHessianAdjoint.actual_material_weighted_spatial_commute
