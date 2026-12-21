import ColdStartV13.PhysicalHorizontalAdjoint
import ColdStartV13.PhysicalHorizontalInverse
import ColdStartV13.GainAxisNativeHessianCaps
import ColdStartV13.GainClockBochnerBounded
import ColdStartV13.GainClockInverseHSCap
import ColdStartV13.GainHeatRadiusBound
import ColdStartV13.RegSpaceForceIdentity
import ColdStartV13.PhysicalHorizontalHessian
import ColdStartV13.GainSpatialHS
import ColdStartV13.ClockAxisInverseSmooth

/-! A dimension-free single adjoint/Sobolev step of the actual pure
horizontal source. The Hessian and inverse-Jacobian derivatives are
tested before summing Gaussian coordinates. -/
namespace ColdStartV13.PhysicalHorizontalRMS
open Set Finset MeasureTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.GaussianConvolution
open ColdStartV13.GainActualForwardClock ColdStartV13.GainSkewScalar
open ColdStartV13.GainSkewRegularity ColdStartV13.GainForwardClock
open ColdStartV13.PhysicalHorizontalAdjoint ColdStartV13.PhysicalHorizontalInverse
open ColdStartV13.GainAxisNativeJacobian ColdStartV13.GainAxisNativeHessianCaps
open ColdStartV13.GainAxisPhysicalWitness ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.GainClockInverseVariation ColdStartV13.GainClockInverseHSCap
open ColdStartV13.GainClockBochnerBounded ColdStartV13.GainAxisInverseOperator
open ColdStartV13.ClockAxisInverseSmooth ColdStartV13.ObservationDerivatives
open ColdStartV13.GainHeatHessian ColdStartV13.GainHeatSpatialEnergy
open ColdStartV13.GainFieldLipschitz ColdStartV13.RelativeDeBruijn ColdStartV13.V13PosteriorForce
open private ColdStartV13.GainGlobal.trajectories_gronwall from ColdStartV13.GainGlobal
open private ColdStartV13.GainHeatRadiusBound.hessEntry_eq_bilin from ColdStartV13.GainHeatRadiusBound
open private ColdStartV13.GainSpatialHS.linear_dual_parseval from ColdStartV13.GainSpatialHS
open private ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz from ColdStartV13.ForceTestedFrechet
open private adjoint_growth adjoint_contDiff growth_finset_sum
  from ColdStartV13.GaussianSobolevGrowth
open scoped NNReal ContDiff Topology

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "W" => V ι

set_option maxHeartbeats 750000 in
private theorem column_gaussian_energy (V₀ : W→W) (hV : ContDiff ℝ 2 V₀)
    {b C : ℝ} (hb : 0≤b) (hC : 0≤C)
    (h0 : ∀ w,‖V₀ w‖≤b) (h1 : ∀ w,∑ j,‖fderiv ℝ V₀ w (basisDir j)‖^2≤C) :
    MemLp (divergence (fun i z=>V₀ z i)) 2 (gaussian ι) ∧
    (∫ w,(divergence (fun i z=>V₀ z i) w)^2 ∂gaussian ι)≤b^2+C := by
  let U := fun i (w : W)=>V₀ w i
  have hU (i : ι) : ContDiff ℝ 2 (U i) :=
    (EuclideanSpace.proj i : W→L[ℝ]ℝ).contDiff.comp hV
  have hDer (i j : ι) (w : W) : partialD j (U i) w=(fderiv ℝ V₀ w (basisDir j)) i := by
    have h := ((EuclideanSpace.proj i : W→L[ℝ]ℝ).hasFDerivAt.comp w
      ((hV.differentiable (by norm_num) w).hasFDerivAt)).fderiv
    exact congrArg (fun L : W→L[ℝ]ℝ=>L (basisDir j)) h
  have h0' (i : ι) (w : W) : |U i w|≤b :=
    (PiLp.norm_apply_le (V₀ w) i).trans (h0 w)
  have h1' (i j : ι) (w : W) : |partialD j (U i) w|≤Real.sqrt C := by
    rw [hDer]
    refine (PiLp.norm_apply_le (fderiv ℝ V₀ w (basisDir j)) i).trans ?_
    apply (Real.le_sqrt (norm_nonneg _) hC).mpr
    exact (Finset.single_le_sum (fun k _=>sq_nonneg (‖fderiv ℝ V₀ w (basisDir k)‖))
      (mem_univ j)).trans (h1 w)
  refine ⟨?_,?_⟩
  · apply PolyGrowth.memLp_two
    · exact growth_finset_sum univ _ (fun i _=>adjoint_growth
        (growth_of_bound hb (h0' i)) (growth_of_bound (Real.sqrt_nonneg C) (h1' i i)))
    · exact (continuous_finsetSum univ (fun i _=>(adjoint_contDiff (k:=1) (hU i) i).continuous)).measurable
  · have hI0 (i : ι) : Integrable (fun w=>(U i w)^2) (gaussian ι) := by
      have h := growth_of_bound hb (h0' i)
      simpa only [pow_two] using (h.mul h).integrable
        ((hU i).continuous.measurable.mul (hU i).continuous.measurable)
    have hI1 (i j : ι) : Integrable (fun w=>(partialD j (U i) w)^2) (gaussian ι) := by
      have h := growth_of_bound (Real.sqrt_nonneg C) (h1' i j)
      have hM : Measurable (partialD j (U i)) := by
        rw [show partialD j (U i)=_ from funext (hDer i j)]
        exact ((EuclideanSpace.proj i : W→L[ℝ]ℝ).continuous.comp
          ((hV.continuous_fderiv (by norm_num)).clm_apply continuous_const)).measurable
      simpa only [pow_two] using (h.mul h).integrable (hM.mul hM)
    have hBch := divergence_energy_le_bounded_first U hU
      (le_trans hb (le_max_left b (Real.sqrt C)))
      (fun i w=>(h0' i w).trans (le_max_left _ _))
      (fun i j w=>(h1' i j w).trans (le_max_right _ _))
    refine hBch.trans ?_
    rw [← integral_finsetSum _ (fun i _=>hI0 i)]
    have hJ (i : ι) : (∑ j,∫ w,(partialD j (U i) w)^2 ∂gaussian ι)=
        ∫ w,∑ j,(partialD j (U i) w)^2 ∂gaussian ι :=
      (integral_finsetSum _ (fun j _=>hI1 i j)).symm
    simp_rw [hJ]
    rw [← integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hI1 i j))]
    apply add_le_add
    · have hh : ∀ w,∑ i,(U i w)^2≤b^2 := fun w=>by
        rw [← EuclideanSpace.real_norm_sq_eq]
        exact pow_le_pow_left₀ (norm_nonneg _) (h0 w) 2
      exact (integral_mono (integrable_finsetSum _ (fun i _=>hI0 i))
        (integrable_const _) hh).trans_eq (by simp)
    · have hh : ∀ w,∑ i,∑ j,(partialD j (U i) w)^2≤C := fun w=>by
        simp_rw [hDer]
        rw [sum_comm]
        simp_rw [← EuclideanSpace.real_norm_sq_eq]
        exact h1 w
      exact (integral_mono (integrable_finsetSum _ (fun i _=>
        integrable_finsetSum _ (fun j _=>hI1 i j))) (integrable_const _) hh).trans_eq (by simp)

set_option maxHeartbeats 1700000 in
/-- Original scalar horizontal source at a positive endpoint. The
result directly bounds the first adjoint column in Gaussian Sobolev
energy with only one tested output, and hence the true force slope. -/
theorem actual_horizontal_rms {U : W→ℝ} {κ a r s : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : W) (hmode : ∀ x,U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (hSmall : a*(r*s)^2≤1/8)
    (A : W×W→ℝ→W)
    (hA : ∀ p,A p 0=p.2 ∧ ∀ t∈Icc 0 s,HasDerivWithinAt (A p)
      (-r • axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) r p.1 t (A p t))
      (Icc 0 s) t)
    (x h : W) :
    let F := scaledPotential U a
    let R := Real.sqrt (1-s^2)
    let G := Real.exp (a*r^2*s)
    let C := 512*a*r^2*s/R
    let E := 8*a*s*G/R
    let Y := fun w=>x+(r*s) • A (x,w) s
    let H := fun w=>fderiv ℝ (meanForce (gibbs F) F (r*R)) (Y w)
    let J := fun w=>(fderiv ℝ (fun z=>A (x,z) s) w).inverse
    let V₀ := fun w=>r • J w (H w h)
    (∀ w,‖V₀ w‖≤(r*G*a)*‖h‖) ∧
    (∀ w,∑ j,‖fderiv ℝ V₀ w (basisDir j)‖^2≤
        (2*r^2*(G^4*C^2*a^2+G^2*E^2))*‖h‖^2) ∧
    MemLp (divergence (fun i z=>V₀ z i)) 2 (gaussian ι) ∧
    (∫ w,(divergence (fun i z=>V₀ z i) w)^2 ∂gaussian ι)≤
      ((r*G*a)^2+2*r^2*(G^4*C^2*a^2+G^2*E^2))*‖h‖^2 := by
  intro F R G C E Y H J V₀
  let aN : ℝ≥0 := ⟨a,ha.le⟩
  let f := meanForce (gibbs F) F (r*R)
  let T := fun w=>fderiv ℝ (fun z=>A (x,z) s) w
  have hR : 0<R := Real.sqrt_pos.mpr (by nlinarith [mul_pos (sub_pos.mpr hs1) hs])
  have hρ : 0<r*R := mul_pos hr hR
  have hρ1 : r*R≤1 :=
    (mul_le_of_le_one_right hr.le (Real.sqrt_le_one.mpr (by nlinarith))).trans hr1
  have hK (p : ℝ) (hp : 0<p) (hpr : p≤r) : LipschitzWith aN (meanForce (gibbs F) F p) :=
    actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode p hp (hpr.trans hr1)
  obtain ⟨B,hB,_,_,hBφ⟩ := v13_scalar_skew_is_c1 hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1
  have hsMem : s∈Icc 0 s := right_mem_Icc.mpr hs.le
  have hAB (p : W×W) : A p s=B p s :=
    axis_paths_agree A B (meanForce (gibbs F) F) hr hs hs1 aN hK hA hB p s hsMem
  obtain ⟨φ,hφB,hφC,_,_⟩ := hBφ s hsMem x
  have hφ (w : W) : φ w=A (x,w) s := (hφB w).trans (hAB (x,w)).symm
  have hA3 : ContDiff ℝ ∞ (fun w=>A (x,w) s) := by
    have hA' := (actual_axis_solution_tests hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1
      hSmall A hA (some ())).1
    let ac := fun w : W=>includeBlock none x+includeBlock (some ()) w
    have hAc : ContDiff ℝ ∞ ac := contDiff_const.add (includeBlock (ι:=ι) (some ())).contDiff
    have hAe (w : W) : projectBlock none (ac w)=x ∧ projectBlock (some ()) (ac w)=w := by
      constructor <;> apply PiLp.ext <;> intro j <;> simp [ac,projectBlock_apply,includeBlock_apply]
    have he : (fun w=>A (x,w) s) = projectBlock (some ()) ∘ padded (fun x w=>A (x,w) s) (some ()) ∘ ac := by
      funext w
      change _=projectBlock (some ()) (includeBlock (some ()) (A
        (projectBlock none (ac w),projectBlock (some ()) (ac w)) s))
      rw [project_includeBlock,(hAe w).1,(hAe w).2]
    rw [he]
    exact (projectBlock (ι:=ι) (some ())).contDiff.comp ((hA'.of_le (by simp)).comp hAc)
  have hφS : ContDiff ℝ ∞ φ := by rw [show (⇑φ:W→W)=_ from funext hφ]; exact hA3
  have hφI := actual_axis_inverse_smooth hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 A hA x φ hφ hφS
  have hJφ (w : W) : J w=fderiv ℝ φ.symm (φ w) := by
    obtain ⟨_,hj⟩ := actual_axis_inverse_gain_jet hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 A hA x w
    exact (hj s hsMem).1 φ hφ
  have hJC : ContDiff ℝ 2 J := by
    rw [funext hJφ]
    exact ((hφI.fderiv_right (m:=∞) (by simp)).comp hφS).of_le (by simp)
  have hTC : ContDiff ℝ 1 T := hA3.fderiv_right (m:=1) (by simp)
  have hTI (w : W) : (T w).comp (J w)=ContinuousLinearMap.id ℝ W ∧
      (J w).comp (T w)=ContinuousLinearMap.id ℝ W := by
    rw [hJφ,show T w=fderiv ℝ φ w by rw [show (⇑φ:W→W)=_ from funext hφ]]
    exact (equiv_fderiv_inverse_pair φ w
      (hφS.differentiable (by simp) w) (hφI.differentiable (by simp) _)).symm
  have hJN (w : W) : ‖J w‖≤G := by
    rw [hJφ]
    exact actual_axis_inverse_operator hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 x A hA φ hφ w
  have hF : ContDiff ℝ 1 F := hU.comp
    (show ContDiff ℝ 1 (fun v : W=>Real.sqrt a • v) by fun_prop)
  have hZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  have hL := ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz
    (hU.differentiable one_ne_zero) aN hLip
  have hGL : LipschitzWith aN (gradient F) :=
    ColdStartV13.GainFieldLipschitz.lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip aN
  have hFC : ContDiff ℝ 3 f := by
    rw [show f=ColdStartV13.RegSpaceForceIdentity.posteriorForce F (r*R) from
      funext (meanForce_eq_gradient_smoothed hF hGL hZ hρ)]
    exact (ColdStartV13.RegSpaceForceIdentity.posteriorForce_contDiff F (show 0<aN from ha)
      hF hL hZ hρ).of_le (by simp)
  have hYC : ContDiff ℝ 2 Y := by
    have hAc : ContDiff ℝ 2 (fun w=>A (x,w) s) := hA3.of_le (by simp)
    exact contDiff_const.add (hAc.const_smul (r*s))
  have hHC : ContDiff ℝ 2 H := (hFC.fderiv_right (m:=2) (by norm_num)).comp hYC
  let Hh := fun w=>H w h
  have hHhC : ContDiff ℝ 2 Hh := hHC.clm_apply contDiff_const
  have hVC : ContDiff ℝ 2 V₀ := (hJC.clm_apply hHhC).const_smul _
  have hHN (w : W) : ‖H w‖≤a := norm_fderiv_le_of_lipschitz ℝ
    (actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode _ hρ hρ1)
  have hHh (w : W) : ‖Hh w‖≤a*‖h‖ := ((H w).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hHN w) (norm_nonneg _))
  have hV₀ (w : W) : ‖V₀ w‖≤(r*G*a)*‖h‖ := by
    change ‖r • (J w) (Hh w)‖≤_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    refine (mul_le_mul_of_nonneg_left ((J w).le_opNorm _) hr.le).trans ?_
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul (hJN w) (hHh w) (norm_nonneg _) (Real.exp_pos _).le) hr.le).trans_eq (by ring)
  have hHt (w : W) : (∑ j,‖fderiv ℝ Hh w (basisDir j)‖^2)≤E^2*‖h‖^2 :=
    (ColdStartV13.PhysicalHorizontalHessian.actual_horizontal_hessian_hs hk ha hr hr1 hU hsc hLip
      x₀ hmode hs hs1 A hA x h).2 w
  have hDT (w z : W) : (∑ j,‖fderiv ℝ T w (basisDir j) z‖^2)≤C^2*‖z‖^2 := by
    have hh := (actual_native_axis_hessian_caps hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1
      hSmall A hA x w z).2
    rw [energy_coord_eq_sq_norm,sum_comm] at hh
    simp_rw [← EuclideanSpace.real_norm_sq_eq] at hh
    exact hh
  have hDJ (w z v : W) :
      fderiv ℝ J w v z = -(J w) (fderiv ℝ T w v (J w z)) := by
    have hd := variation_derivative_from_left_inverse T J
      (fun _=>-(ContinuousLinearMap.id ℝ W)) J w v z
      (hTC.differentiable one_ne_zero w) (hJC.differentiable (by norm_num) w)
      (differentiableAt_const _) (fun u=>by rw [(hTI u).1,neg_neg]) (hTI w).2
    simpa only [fderiv_const_apply,zero_apply,zero_add] using hd
  have hD₀ (w : W) :
      ∑ j,‖fderiv ℝ V₀ w (basisDir j)‖^2≤(2*r^2*(G^4*C^2*a^2+G^2*E^2))*‖h‖^2 := by
    let X₁ := fun j : ι=>fderiv ℝ T w (basisDir j) (J w (Hh w))
    let X₂ := fun j : ι=>fderiv ℝ Hh w (basisDir j)
    have hD (j : ι) : fderiv ℝ V₀ w (basisDir j)=r • ((J w) (-(X₁ j)+(X₂ j))) := by
      have hd := (((hJC.differentiable (by norm_num) w).hasFDerivAt.clm_apply
        ((hHhC.differentiable (by norm_num) w).hasFDerivAt)).const_smul r).fderiv
      have hd' := congrArg (fun L : W→L[ℝ]W=>L (basisDir j)) hd
      change fderiv ℝ V₀ w (basisDir j)=
        r • ((J w) (X₂ j)+fderiv ℝ J w (basisDir j) (Hh w)) at hd'
      rw [hd',hDJ]
      change r • ((J w) (X₂ j)+ -(J w) (X₁ j))=r • (J w) (-X₁ j+X₂ j)
      rw [map_add,map_neg]
      abel
    have hB₁ : (∑ j,‖X₁ j‖^2)≤C^2*((G*a)^2*‖h‖^2) := by
      have hN : ‖J w (Hh w)‖≤(G*a)*‖h‖ :=
        (((J w).le_opNorm _).trans (mul_le_mul (hJN w) (hHh w) (norm_nonneg _)
          (Real.exp_pos _).le)).trans_eq (by ring)
      exact (hDT w _).trans (mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (norm_nonneg _) hN 2).trans_eq (by ring)) (sq_nonneg _))
    have hB₂ : (∑ j,‖X₂ j‖^2)≤E^2*‖h‖^2 := hHt w
    have hPt (j : ι) : ‖fderiv ℝ V₀ w (basisDir j)‖^2≤
        (2*r^2*G^2)*(‖X₁ j‖^2+‖X₂ j‖^2) := by
      rw [hD,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
      have hN : r*‖J w (-X₁ j+X₂ j)‖≤(r*G)*(‖X₁ j‖+‖X₂ j‖) := by
        have hh := norm_add_le (-X₁ j) (X₂ j)
        rw [norm_neg] at hh
        exact (mul_le_mul_of_nonneg_left (((J w).le_opNorm _).trans
          (mul_le_mul (hJN w) hh (norm_nonneg _) (Real.exp_pos _).le)) hr.le).trans_eq (by ring)
      exact (pow_le_pow_left₀ (by positivity) hN 2).trans
        (by nlinarith [sq_nonneg ((r*G)*(‖X₁ j‖-‖X₂ j‖))])
    calc
      _ ≤ ∑ j,(2*r^2*G^2)*(‖X₁ j‖^2+‖X₂ j‖^2) := sum_le_sum (fun j _=>hPt j)
      _ = (2*r^2*G^2)*((∑ j,‖X₁ j‖^2)+(∑ j,‖X₂ j‖^2)) := by rw [← mul_sum,sum_add_distrib]
      _ ≤ (2*r^2*G^2)*(C^2*((G*a)^2*‖h‖^2)+E^2*‖h‖^2) :=
        mul_le_mul_of_nonneg_left (add_le_add hB₁ hB₂) (by positivity)
      _ = _ := by ring
  obtain ⟨hM,hI⟩ := column_gaussian_energy V₀ hVC (by positivity) (by positivity) hV₀ hD₀
  exact ⟨hV₀,hD₀,hM,hI.trans_eq (by ring)⟩

set_option maxHeartbeats 950000 in
/-- Pure horizontal RMS of the true original force slope, not only of
an auxiliary divergence. At all interior gains the unchanged force
and the adjoint field use exactly the same scalar trajectory. -/
theorem actual_axis_force_first_rms {U : W→ℝ} {κ a r s : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : W) (hmode : ∀ x,U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (hSmall : a*(r*s)^2≤1/8)
    (A : W×W→ℝ→W)
    (hA : ∀ p,A p 0=p.2 ∧ ∀ t∈Icc 0 s,HasDerivWithinAt (A p)
      (-r • axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) r p.1 t (A p t))
      (Icc 0 s) t)
    (x h : W) (t : ℝ) (ht : t∈Ioo 0 s) :
    let F := scaledPotential U a
    let R := Real.sqrt (1-t^2)
    let G := Real.exp (a*r^2*t)
    let C := 512*a*r^2*t/R
    let E := 8*a*t*G/R
    MemLp (fun w=>deriv (fun u=>inner ℝ (axisForce (gibbs F) F r x u (A (x,w) u)) h) t)
      2 (gaussian ι) ∧
    (∫ w,(deriv (fun u=>inner ℝ (axisForce (gibbs F) F r x u (A (x,w) u)) h) t)^2
        ∂gaussian ι)≤
      ((r*G*a)^2+2*r^2*(G^4*C^2*a^2+G^2*E^2))*‖h‖^2 := by
  intro F R G C E
  let f := meanForce (gibbs F) F
  let K : ℝ≥0 := ⟨a,ha.le⟩
  have hK (p : ℝ) (hp : 0<p) (hpr : p≤r) : LipschitzWith K (f p) :=
    actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode p hp (hpr.trans hr1)
  obtain ⟨B,hB,φ,hφ,hQB⟩ := actual_scalar_gain_pointwise hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 x
  have he (p : W×W) (u : ℝ) (hu : u∈Icc 0 s) : A p u=B p u :=
    axis_paths_agree A B f hr hs hs1 K hK hA hB p u hu
  have hφA (q : W) : φ t q=A (x,q) t :=
    (hφ t (Ioo_subset_Icc_self ht) q).trans (he (x,q) t (Ioo_subset_Icc_self ht)).symm
  have hsub : Icc 0 t⊆Icc 0 s := Icc_subset_Icc_right ht.2.le
  have hA' (p : W×W) : A p 0=p.2 ∧ ∀ u∈Icc 0 t,HasDerivWithinAt (A p)
      (-r • axisForce (gibbs F) F r p.1 u (A p u)) (Icc 0 t) u :=
    ⟨(hA p).1,fun u hu=>((hA p).2 u (hsub hu)).mono hsub⟩
  have ht1 := ht.2.trans hs1
  have hSmall' : a*(r*t)^2≤1/8 := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hr.le ht.1.le) (mul_le_mul_of_nonneg_left ht.2.le hr.le) 2)
    ha.le).trans hSmall
  have hD (w : W) :
      deriv (fun u=>inner ℝ (axisForce (gibbs F) F r x u (A (x,w) u)) h) t =
        divergence (fun i z=>(r • (fderiv ℝ (fun q=>A (x,q) t) z).inverse
          ((fderiv ℝ (f (r*R)) (x+(r*t) • A (x,z) t)) h)) i) w := by
    have hEv :
        (fun u=>inner ℝ (axisForce (gibbs F) F r x u (A (x,w) u)) h) =ᶠ[𝓝 t]
        (fun u=>inner ℝ (axisForce (gibbs F) F r x u (B (x,w) u)) h) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      rw [he (x,w) u (Ioo_subset_Icc_self hu)]
    rw [hEv.deriv_eq,(hQB t ht w h).deriv]
    congr 1
    funext i z
    obtain ⟨_,hj⟩ := actual_axis_inverse_gain_jet hk ha hr hr1 hU hsc hLip x₀ hmode
      ht.1 ht1 A hA' x z
    have hJ : (fderiv ℝ (fun q=>A (x,q) t) z).inverse=fderiv ℝ (φ t).symm (φ t z) :=
      (hj t (right_mem_Icc.mpr ht.1.le)).1 (φ t) hφA
    change (r • (fderiv ℝ (φ t).symm (φ t z))
      ((fderiv ℝ (f (r*R)) (x+(r*t) • φ t z)) h)) i=_
    rw [← hJ,hφA]
  simp_rw [hD]
  exact (actual_horizontal_rms hk ha hr hr1 hU hsc hLip x₀ hmode ht.1 ht1 hSmall' A hA' x h).2.2

end
end ColdStartV13.PhysicalHorizontalRMS

#print axioms ColdStartV13.PhysicalHorizontalRMS.actual_horizontal_rms

#print axioms ColdStartV13.PhysicalHorizontalRMS.actual_axis_force_first_rms
