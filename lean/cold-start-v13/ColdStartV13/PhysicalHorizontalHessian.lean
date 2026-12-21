import ColdStartV13.GainSkewRegularity
import ColdStartV13.GainHeatSpatialEnergy
import ColdStartV13.GainHeatForce
import ColdStartV13.GainHeatRadiusBound
import ColdStartV13.GainSpatialHS
import ColdStartV13.ObservationDerivatives
import ColdStartV13.RegSpaceForceIdentity

namespace ColdStartV13.PhysicalHorizontalHessian
open Set Finset MeasureTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.GainSkewScalar ColdStartV13.GainSkewRegularity ColdStartV13.GainForwardClock
open ColdStartV13.GainActualForwardClock ColdStartV13.GainHeatForce
open ColdStartV13.GainHeatSpatialEnergy ColdStartV13.GainHeatHessian
open ColdStartV13.RelativeDeBruijn ColdStartV13.GaussianConvolution ColdStartV13.V13PosteriorForce
open private ColdStartV13.GainGlobal.trajectories_gronwall from ColdStartV13.GainGlobal
open private ColdStartV13.GainHeatRadiusBound.hessEntry_eq_bilin from ColdStartV13.GainHeatRadiusBound
open private ColdStartV13.GainSpatialHS.linear_dual_parseval from ColdStartV13.GainSpatialHS
open private ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz from ColdStartV13.ForceTestedFrechet
open scoped NNReal ContDiff
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "W" => V ι

private theorem hs_precomp (B C : W→L[ℝ]W) :
    (∑ j,‖B (C (basisDir j))‖^2) ≤ ‖C‖^2*(∑ j,‖B (basisDir j)‖^2) := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [sum_comm (f:=fun j i=>(B (C (basisDir j))) i ^ 2),
    sum_comm (f:=fun j i=>(B (basisDir j)) i ^ 2),mul_sum]
  apply sum_le_sum
  intro i _
  let P : W→L[ℝ]ℝ := (EuclideanSpace.proj i).comp B
  let b := (toDual ℝ W).symm P
  have hEq : (toDual ℝ W).symm (P.comp C)=C.adjoint b := by
    apply (toDual ℝ W).injective
    ext y
    simp only [LinearIsometryEquiv.apply_symm_apply,comp_apply,toDual_apply_apply]
    rw [real_inner_comm,C.adjoint_inner_right,real_inner_comm]
    exact toDual_symm_apply.symm
  change (∑ j,((P.comp C) (basisDir j))^2)≤‖C‖^2*∑ j,(P (basisDir j))^2
  rw [← ColdStartV13.GainSpatialHS.linear_dual_parseval,
    ← ColdStartV13.GainSpatialHS.linear_dual_parseval,hEq,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (by
    simpa only [ContinuousLinearMap.adjoint.norm_map] using C.adjoint.le_opNorm b) 2


set_option maxHeartbeats 850000 in
/-- One true Gaussian spatial derivative of the tested posterior Hessian
along the scalar source. Only the tested tensor, not the full tensor
Hilbert–Schmidt norm, is summed. -/
theorem actual_horizontal_hessian_hs {U : W→ℝ} {κ a r s : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : W) (hmode : ∀ x,U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (A : W×W→ℝ→W)
    (hA : ∀ p,A p 0=p.2 ∧ ∀ t∈Icc 0 s,HasDerivWithinAt (A p)
      (-r • axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) r p.1 t (A p t))
      (Icc 0 s) t)
    (x h : W) :
    let F := scaledPotential U a
    let R := Real.sqrt (1-s^2)
    let G := Real.exp (a*r^2*s)
    let E := 8*a*s*G/R
    let Y := fun w=>x+(r*s) • A (x,w) s
    let Hh := fun w=>fderiv ℝ (meanForce (gibbs F) F (r*R)) (Y w) h
    Differentiable ℝ Hh ∧
      ∀ w,∑ j,‖fderiv ℝ Hh w (basisDir j)‖^2≤E^2*‖h‖^2 := by
  intro F R G E Y Hh
  let f := meanForce (gibbs F) F (r*R)
  let T := fun w=>fderiv ℝ (fun z=>A (x,z) s) w
  let aN : ℝ≥0 := ⟨a,ha.le⟩
  have hR : 0<R := Real.sqrt_pos.mpr (by nlinarith [mul_pos (sub_pos.mpr hs1) hs])
  have hρ : 0<r*R := mul_pos hr hR
  have hρ1 : r*R≤1 :=
    (mul_le_of_le_one_right hr.le (Real.sqrt_le_one.mpr (by nlinarith))).trans hr1
  have hK (p : ℝ) (hp : 0<p) (hpr : p≤r) : LipschitzWith aN (meanForce (gibbs F) F p) :=
    actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode p hp (hpr.trans hr1)
  obtain ⟨B,hB,hBC,_,_⟩ := v13_scalar_skew_is_c1 hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1
  have hsMem : s∈Icc 0 s := right_mem_Icc.mpr hs.le
  have hAB (p : W×W) : A p s=B p s :=
    axis_paths_agree A B (meanForce (gibbs F) F) hr hs hs1 aN hK hA hB p s hsMem
  have hAD : Differentiable ℝ (fun w=>A (x,w) s) := by
    have hEq : (fun w=>A (x,w) s)=(fun w=>B (x,w) s) := funext (fun w=>hAB (x,w))
    rw [hEq]
    exact ((hBC s hsMem).comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)
  have hFwd : LipschitzWith ⟨G,(Real.exp_pos _).le⟩ (fun w=>A (x,w) s) := by
    let Vt := fun t v=>-r • axisForce (gibbs F) F r x t v
    let K : ℝ≥0 := ⟨a*r^2,by positivity⟩
    have hL (t : ℝ) (ht : t∈Icc 0 s) : LipschitzWith K (Vt t) := by
      have hp : 0<r*Real.sqrt (1-t^2) := by
        apply mul_pos hr (Real.sqrt_pos.mpr _)
        nlinarith [mul_pos (sub_pos.mpr (ht.2.trans_lt hs1)) (show 0<1+t by linarith [ht.1])]
      have hp1 : r*Real.sqrt (1-t^2)≤r :=
        mul_le_of_le_one_right hr.le (Real.sqrt_le_one.mpr (by nlinarith))
      apply LipschitzWith.of_dist_le_mul
      intro u v
      have h' := (hK _ hp hp1).norm_sub_le (x+(r*t) • u) (x+(r*t) • v)
      change ‖Vt t u-Vt t v‖≤(a*r^2)*‖u-v‖
      change ‖-r • axisForce (gibbs F) F r x t u- -r • axisForce (gibbs F) F r x t v‖≤_
      rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hr]
      simp only [add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hr.le ht.1)] at h'
      change ‖axisForce (gibbs F) F r x t u-axisForce (gibbs F) F r x t v‖≤
        a*(r*t*‖u-v‖) at h'
      exact (mul_le_mul_of_nonneg_left h' hr.le).trans (by
        have hh : t≤1 := ht.2.trans hs1.le
        calc
          _ = (a*r^2*‖u-v‖)*t := by ring
          _ ≤ _ := mul_le_of_le_one_right (by positivity) hh)
    apply LipschitzWith.of_dist_le_mul
    intro u v
    have h' := ColdStartV13.GainGlobal.trajectories_gronwall hL
      ((hA (x,u)).2) ((hA (x,v)).2) s hsMem
    rw [(hA (x,u)).1,(hA (x,v)).1,sub_zero,mul_comm (dist u v)] at h'
    change dist (A (x,u) s) (A (x,v) s)≤G*dist u v at h'
    exact h'
  have hTN (w : W) : ‖T w‖≤G := norm_fderiv_le_of_lipschitz ℝ hFwd

  have hF : ContDiff ℝ 1 F := hU.comp
    (show ContDiff ℝ 1 (fun v : W=>Real.sqrt a • v) by fun_prop)
  have hZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  have hL := ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz (hU.differentiable one_ne_zero) aN hLip
  have hGL : LipschitzWith aN (gradient F) :=
    ColdStartV13.GainFieldLipschitz.lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip aN
  have hf2 : ContDiff ℝ 2 f := by
    have he : f=ColdStartV13.RegSpaceForceIdentity.posteriorForce F (r*R) :=
      funext (meanForce_eq_gradient_smoothed hF hGL hZ hρ)
    rw [he]
    exact (ColdStartV13.RegSpaceForceIdentity.posteriorForce_contDiff F (show 0<aN from ha)
      hF hL hZ hρ).of_le (by simp)
  let μ := gibbs F
  let P := smoothedPotential μ (r*R)
  obtain ⟨hPr,hCurv,_⟩ := ColdStartV13.SmoothGibbsCurvature.v13_normalized_posterior_curvature
    hk ha hρ hρ1 hsc (hU.differentiable one_ne_zero) hLip x₀ hmode
  let _ : IsProbabilityMeasure μ := hPr
  have hP : ContDiff ℝ 2 P := smoothedPotential_contDiff μ hρ
  let H₀ := fun y=>fderiv ℝ f y h
  have hH₀C : ContDiff ℝ 1 H₀ := (hf2.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const
  have hEntry (i : ι) (y : W) : H₀ y i=hessEntry P h (basisDir i) y := by
    have hi (v : W) : inner ℝ (basisDir i) v=v i := by
      rw [real_inner_comm]
      unfold basisDir
      rw [EuclideanSpace.inner_single_right]
      simp
    have hh := v13_forceJacobian_entry hk ha hρ hU hsc hLip x₀ hmode y (basisDir i) h
    change inner ℝ (basisDir i) (H₀ y)=hessEntry P (basisDir i) h y at hh
    rw [hi,ColdStartV13.GainHeatRadiusBound.hessEntry_eq_bilin hP] at hh
    rw [ColdStartV13.GainHeatRadiusBound.hessEntry_eq_bilin hP]
    exact hh.trans ((hP.contDiffAt.isSymmSndFDerivAt (by norm_num [minSmoothness])).eq _ _)
  have hHraw (y : W) : (∑ j,‖fderiv ℝ H₀ y (basisDir j)‖^2)≤
      (8*a/(r*R))^2*‖h‖^2 := by
    have h' := (v13_tested_hessian_spatial_energies hk ha hρ hρ1 hU hsc hLip x₀ hmode y h).1
    have h'' : observationHessian F (r*R) y h≤a*‖h‖^2 := (hCurv y h).2
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    rw [sum_comm]
    have hD (i j : ι) : (fderiv ℝ H₀ y (basisDir j)) i =
        directional (hessEntry P h (basisDir i)) (basisDir j) y := by
      have hd := ((EuclideanSpace.proj i : W→L[ℝ]ℝ).hasFDerivAt.comp y
        ((hH₀C.differentiable one_ne_zero y).hasFDerivAt)).fderiv
      rw [show (⇑(EuclideanSpace.proj i : W→L[ℝ]ℝ) ∘ H₀)=_ from funext (hEntry i)] at hd
      exact (congrArg (fun L : W→L[ℝ]ℝ=>L (basisDir j)) hd).symm
    simp_rw [hD]
    rw [← EuclideanSpace.real_norm_sq_eq h]
    exact h'.trans ((mul_le_mul_of_nonneg_left h'' (by positivity)).trans_eq (by ring))
  have hDy (w : W) : HasFDerivAt Y ((r*s) • T w) w :=
    ((hAD w).hasFDerivAt.const_smul (r*s)).const_add x
  refine ⟨(hH₀C.differentiable one_ne_zero).comp (fun w=>(hDy w).differentiableAt),fun w=>?_⟩
  have hD : fderiv ℝ Hh w=(fderiv ℝ H₀ (Y w)).comp ((r*s) • T w) :=
    ((hH₀C.differentiable one_ne_zero (Y w)).hasFDerivAt.comp w (hDy w)).fderiv
  rw [hD]
  have hC : ‖(r*s) • T w‖≤r*s*G := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hr.le hs.le)]
    exact mul_le_mul_of_nonneg_left (hTN w) (by positivity)
  exact (hs_precomp _ _).trans <|
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hC 2) (hHraw (Y w))
      (sum_nonneg (fun _ _=>sq_nonneg _)) (by positivity)).trans_eq (by
        dsimp [E]; field_simp [hr.ne',hR.ne'])

end
end ColdStartV13.PhysicalHorizontalHessian

#print axioms ColdStartV13.PhysicalHorizontalHessian.actual_horizontal_hessian_hs
