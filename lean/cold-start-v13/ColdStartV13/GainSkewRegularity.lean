import ColdStartV13.GainSmoothCutoff
import ColdStartV13.GainLiftedSmooth
import ColdStartV13.GainSkewScalar

/-! C² of the genuine gain endpoint, and C¹ of the actual skew field. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter
open scoped NNReal Topology

namespace ColdStartV13.GainSkewRegularity
open ColdStartV13.HeatMomentJoint

open ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
open ColdStartV13.GainCenterField ColdStartV13.GainPath ColdStartV13.GainFlow
open ColdStartV13.GainFieldLipschitz ColdStartV13.CurvatureBridge
open ColdStartV13.GainSmoothCutoff ColdStartV13.GainLiftedSmooth
open ColdStartV13.ForceMixing ColdStartV13.GainSkewScalar

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

open private continuous_liftedCenter from ColdStartV13.GainCenterField
open private continuous_velocityLinear from ColdStartV13.PosteriorHessianContinuity
open private trajectories_gronwall from ColdStartV13.GainGlobal
open private actualVelocity_axis axisGain_c1 from ColdStartV13.GainSkewScalar

set_option maxHeartbeats 800000 in
/-- C² of the genuine gain paths jointly in center and initial datum.
This does not strengthen the original prior from C¹ to C². -/
theorem v13_gain_path_C2 {U : E→ℝ} {κ a r : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (G : ℝ→Gain) (hG : ContDiff ℝ 3 G)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hg : ∀ t ∈ Icc t₀ t₁, G t ∈ disk)
    (Y : State E → ℝ → E×E)
    (hY : ∀ p, Y p t₀ = p.2 ∧ ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt (Y p)
      (actualVelocity (gibbs (scaledPotential U a)) (scaledPotential U a) r p.1 G t (Y p t))
      (Icc t₀ t₁) t) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc t₀ t₁, ContDiff ℝ 2 (fun p => Y p t) ∧
      LipschitzWith K (fun p => Y p t) := by
  let F := scaledPotential U a
  let μ := gibbs F
  let T := {t | G t ∈ disk}
  let A := fun p : State E => fun t => (p.1,Y p t)
  let v := liftedVelocity μ F r G
  have hT : IsOpen T := disk_open.preimage hG.continuous
  have hk' : 0 < κ := zero_lt_one.trans_le hk
  have hZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr hk') hsc hU.continuous x₀ hmode)
  let a₀ : ℝ≥0 := ⟨a,ha.le⟩
  have hFF : ContDiff ℝ 1 F := hU.comp (contDiff_const.smul contDiff_id)
  have hFL : LipschitzWith a₀ (gradient F) :=
    lipschitz_scaled_gradient (hU.differentiable (by norm_num)) hLip a₀
  have hV : ContDiffOn ℝ 2 (Function.uncurry v) (T ×ˢ Set.univ) := by
    refine lifted_gain_velocity_joint_contDiffOn hFF hFL hZ hr G 2 ?_
    change ContDiff ℝ ((2:WithTop ℕ∞)+1) G
    convert hG using 1
    norm_num
  have hA₀ (p : State E) : A p t₀ = p := by simp [A,(hY p).1]
  have hA (p : State E) (t : ℝ) (htt : t ∈ Icc t₀ t₁) : HasDerivWithinAt (A p)
      (v t (A p t)) (Icc t₀ t₁) t :=
    (hasDerivWithinAt_const t (Icc t₀ t₁) p.1).prodMk ((hY p).2 t htt)
  let k := fun t => ‖ContinuousLinearMap.inr ℝ E (E×E)‖₊ *
    (‖velocityLinear (E:=E) r (deriv G t)‖₊ * (a₀ * ‖liftedCenter (E:=E) r (G t)‖₊))
  have hDg : Continuous (deriv G) := hG.continuous_deriv (by norm_num)
  have hkC : Continuous k :=
    continuous_const.mul (((continuous_velocityLinear r).comp
      hDg).nnnorm.mul (continuous_const.mul
        (((continuous_liftedCenter r).comp hG.continuous).nnnorm)))
  obtain ⟨tk,_,hK⟩ := isCompact_Icc.exists_isMaxOn
    ⟨t₀,left_mem_Icc.mpr ht.le⟩ hkC.continuousOn
  let K : ℝ≥0 := k tk
  have hv (t : ℝ) (htt : t ∈ Icc t₀ t₁) : LipschitzWith K (v t) :=
    (v13_lifted_lipschitz hk ha hr hr1 hU hsc hLip x₀ hmode G t (hg t htt)).weaken (hK htt)
  let K' : ℝ≥0 := ⟨Real.exp (K*(t₁-t₀)),(Real.exp_pos _).le⟩
  have hAL (t : ℝ) (htt : t ∈ Icc t₀ t₁) : LipschitzWith K' (fun p => A p t) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    have h := trajectories_gronwall hv (hA p) (hA q) t htt
    rw [hA₀,hA₀] at h
    rw [mul_comm (dist p q)] at h
    refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) dist_nonneg)
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right htt.2 _) K.coe_nonneg
  have hAC := compact_spatial_flow_C2 v ht T hT hg hV K hv A hA₀ hA
  refine ⟨K',fun t htt => ⟨contDiff_snd.comp (hAC t htt),?_⟩⟩
  simpa only [one_mul,Function.comp_def,A] using (LipschitzWith.prod_snd.comp (hAL t htt))

omit [MeasurableSpace E] [BorelSpace E] in
private theorem equiv_inv_contDiff_two (e : E≃E) (hE : ContDiff ℝ 2 e)
    (hI : ContDiff ℝ 1 e.symm) : ContDiff ℝ 2 e.symm := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  let x := e.symm z
  let J := fderiv ℝ (⇑e) x
  let K := fderiv ℝ (⇑e.symm) z
  have hex : e x = z := e.apply_symm_apply z
  have hJ : HasFDerivAt (⇑e) J x := (hE.differentiable (by norm_num) x).hasFDerivAt
  have hK : HasFDerivAt (⇑e.symm) K (e x) := by
    rw [hex]
    exact (hI.differentiable one_ne_zero _).hasFDerivAt
  have hId : K.comp J = ContinuousLinearMap.id ℝ E := by
    have h := (hK.comp x hJ).fderiv
    rw [show (⇑e.symm ∘ ⇑e : E→E) = id from funext e.symm_apply_apply,fderiv_id] at h
    exact h.symm
  have hInj : Function.Injective J := by
    intro a b h
    have hi := congrArg K h
    change (K.comp J) a = (K.comp J) b at hi
    rwa [hId] at hi
  have hsur := (LinearMap.injective_iff_surjective (f:=J.toLinearMap)).mp hInj
  let L := ContinuousLinearEquiv.ofBijective J (LinearMap.ker_eq_bot.mpr hInj)
    (LinearMap.range_eq_top.mpr hsur)
  have hL : HasFDerivAt (⇑e) (L : E→L[ℝ]E) x := hJ
  have hEc := hE.contDiffAt (x:=x)
  have hst := hEc.hasStrictFDerivAt' hL (by norm_num)
  let R := hEc.localInverse hL (by norm_num)
  have hR : ContDiffAt ℝ 2 R (e x) := hEc.to_localInverse hL (by norm_num)
  have hR' : ∀ᶠ y in 𝓝 (e x), e (R y) = y := hst.eventually_right_inverse
  have hEq : (⇑e.symm : E→E) =ᶠ[𝓝 (e x)] R := by
    filter_upwards [hR'] with y hy
    apply e.injective
    rw [e.apply_symm_apply,hy]
  rw [← hex]
  exact hR.congr_of_eventuallyEq hEq

set_option maxHeartbeats 800000 in
/-- The exact scalar-clock skew field is continuously differentiable.
Its M is the inverse-times-center derivative of the same
gain flow that appears in the weak stationarity identity. -/
theorem v13_scalar_skew_is_c1 {U : E→ℝ} {κ a r s : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (hs : 0 < s) (hs1 : s < 1) :
    let F := scaledPotential U a
    let μ := gibbs F
    let Γ := stdGaussian E
    ∃ A : E×E→ℝ→E,
      (∀ p, A p 0 = p.2 ∧ ∀ t ∈ Icc 0 s, HasDerivWithinAt (A p)
        (-r • axisForce μ F r p.1 t (A p t)) (Icc 0 s) t) ∧
      (∀ t ∈ Icc 0 s, ContDiff ℝ 2 (fun p => A p t)) ∧
      (∃ K : ℝ≥0, ∀ t ∈ Icc 0 s, LipschitzWith K (fun p => A p t)) ∧
      ∀ t ∈ Icc 0 s, ∀ x : E, ∃ φ : E≃E, (∀ w, φ w = A (x,w) t) ∧
        ContDiff ℝ 2 φ ∧ ContDiff ℝ 2 φ.symm ∧
        let M := fun w => -((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun b => A (b,w) t) x))
        let S := fun w => axisForce μ F r x t (φ w) - meanForce μ F r x
        ContDiff ℝ 1 M ∧ ContDiff ℝ 1 S ∧ ∀ δ : ℝ,
          ContDiff ℝ 1 (fun p : E×E => δ • (M p.1 p.2,-S p.1)) ∧
          ∀ ψ : E×E→ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
            (∫ p, fderiv ℝ ψ p (δ • (M p.1 p.2,-S p.1)) ∂(Γ.prod Γ)) = 0 := by
  intro F μ Γ
  obtain ⟨A,hA,_,hφ⟩ := v13_scalar_skew_weak_stationary hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1
  let Y := fun p : State E => fun t => (A (p.1,p.2.1) t,p.2.2)
  have hDisk (t : ℝ) (ht : t ∈ Icc 0 s) : axisGain t ∈ disk := by
    change t^2+(0:ℝ)^2 < 1
    have hh : t < 1 := ht.2.trans_lt hs1
    nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < 1+t by linarith [ht.1])]
  have hY (p : State E) : Y p 0 = p.2 ∧ ∀ t ∈ Icc 0 s, HasDerivWithinAt (Y p)
      (actualVelocity μ F r p.1 axisGain t (Y p t)) (Icc 0 s) t := by
    refine ⟨by simp [Y,(hA (p.1,p.2.1)).1], fun t ht => ?_⟩
    rw [actualVelocity_axis]
    exact ((hA (p.1,p.2.1)).2 t ht).prodMk (hasDerivWithinAt_const t (Icc 0 s) p.2.2)
  have hAxis : ContDiff ℝ 3 axisGain := contDiff_id.prodMk contDiff_const
  obtain ⟨K,hK⟩ := v13_gain_path_C2 hk ha hr hr1 hU hsc hLip x₀ hmode axisGain hAxis hs hDisk Y hY
  let j := fun p : E×E => (p.1,(p.2,(0:E)))
  have hj : ContDiff ℝ 2 j := contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have hjL : LipschitzWith 1 j :=
    by simpa only [max_self] using
      (LipschitzWith.prod_fst (α:=E) (β:=E)).prodMk
        ((LipschitzWith.prod_snd (α:=E) (β:=E)).prodMk (LipschitzWith.const' (K:=1) (0:E)))
  have hAC (t : ℝ) (ht : t ∈ Icc 0 s) : ContDiff ℝ 2 (fun p => A p t) :=
    contDiff_fst.comp (((hK t ht).1).comp hj)
  have hAL (t : ℝ) (ht : t ∈ Icc 0 s) : LipschitzWith K (fun p => A p t) := by
    simpa only [mul_one,one_mul,Function.comp_def,Y,j] using
      (LipschitzWith.prod_fst.comp (((hK t ht).2).comp hjL) :
        LipschitzWith (1*(K*1)) (fun p => A p t))
  refine ⟨A,hA,hAC,⟨K,hAL⟩,fun t ht x => ?_⟩
  obtain ⟨φ,hφa,hφc,hφi,hMC,hSC,hstat⟩ := hφ t ht x
  have hφC : ContDiff ℝ 2 φ := by
    rw [show (⇑φ : E→E) = fun w => A (x,w) t from funext hφa]
    exact (hAC t ht).comp (contDiff_const.prodMk contDiff_id)
  have hφI := equiv_inv_contDiff_two φ hφC hφi
  let M := fun w => -((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun b => A (b,w) t) x))
  let S := fun w => axisForce μ F r x t (φ w)-meanForce μ F r x
  have hM : ContDiff ℝ 1 M := by
    have hCy : ContDiff ℝ 1 (fun w : E => fderiv ℝ (fun b => A (b,w) t) x) := by
      have he (w : E) : fderiv ℝ (fun b => A (b,w) t) x =
          (fderiv ℝ (fun p => A p t) (x,w)).comp (ContinuousLinearMap.inl ℝ E E) := by
        have hh := ((hAC t ht).differentiable (by norm_num) (x,w)).hasFDerivAt
        exact (hh.comp x (hasFDerivAt_prodMk_left (𝕜:=ℝ) x w)).fderiv
      rw [show (fun w : E => fderiv ℝ (fun b => A (b,w) t) x) = _ from funext he]
      exact (((hAC t ht).fderiv_right (m:=1) (by norm_num)).comp
        (contDiff_const.prodMk contDiff_id)).clm_comp contDiff_const
    exact (((hφI.fderiv_right (m:=1) (by norm_num)).comp hφc).clm_comp hCy).neg
  have hR : 0 < r*Real.sqrt (1-t^2) := by
    apply mul_pos hr (Real.sqrt_pos.mpr _)
    have ht1 : t < 1 := ht.2.trans_lt hs1
    nlinarith [mul_pos (sub_pos.mpr ht1) (show 0 < 1+t by linarith [ht.1])]
  have hk' : 0 < κ := zero_lt_one.trans_le hk
  have hZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr hk') hsc hU.continuous x₀ hmode)
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  let a₀ : ℝ≥0 := ⟨a,ha.le⟩
  have hFF : ContDiff ℝ 1 F := hU.comp (contDiff_const.smul contDiff_id)
  have hFL : LipschitzWith a₀ (gradient F) :=
    lipschitz_scaled_gradient (hU.differentiable (by norm_num)) hLip a₀
  let center := fun w : E => x + (r*t) • φ w
  have hc : ContDiff ℝ 1 center := contDiff_const.add (contDiff_const.smul hφc)
  have hGrad : ContDiff ℝ 1 (fun w : E => gradient (smoothedPotential μ (r*Real.sqrt (1-t^2)))
      (center w)) := by
    have hh := (smoothed_center_deriv_joint_contDiffOn μ 1).comp (s:=Set.univ)
      (contDiff_const.prodMk hc).contDiffOn (fun _ _ => hR)
    exact (toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp (contDiffOn_univ.mp hh)
  have hS : ContDiff ℝ 1 S := by
    have he (w : E) : S w = gradient (smoothedPotential μ (r*Real.sqrt (1-t^2))) (center w) -
        meanForce μ F r x := by
      unfold S axisForce center
      rw [meanForce_eq_gradient_smoothed hFF hFL hZ hR]
    rw [show S = _ from funext he]
    exact hGrad.sub contDiff_const
  refine ⟨φ,hφa,hφC,hφI,hM,hS,fun δ => ⟨?_,hstat δ⟩⟩
  change ContDiff ℝ 1 (fun p : E×E => δ • (M p.1 p.2,-S p.1))
  exact (contDiff_const (c:=δ)).smul
    (((hM.comp contDiff_fst).clm_apply contDiff_snd).prodMk ((hS.comp contDiff_fst).neg))

open private trajectories_eq from ColdStartV13.GainGlobal
open private deriv_axisGain from ColdStartV13.GainSkewScalar

set_option maxHeartbeats 800000 in
/-- The exact skew velocity grows at most linearly. Uniform bounds for M
come from the genuinely bi-Lipschitz scalar gain transport and the
verified Lipschitz dependence on its external center. -/
theorem v13_scalar_skew_linear_growth {U : E→ℝ} {κ a r s : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (hs : 0 < s) (hs1 : s < 1)
    (A : E×E→ℝ→E)
    (hA : ∀ p, A p 0 = p.2 ∧ ∀ t ∈ Icc 0 s, HasDerivWithinAt (A p)
      (-r • axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) r p.1 t (A p t))
      (Icc 0 s) t)
    (K : ℝ≥0) (hK : LipschitzWith K (fun p => A p s))
    (x : E) (φ : E≃E) (hφ : ∀ w, φ w = A (x,w) s) :
    let F := scaledPotential U a
    let μ := gibbs F
    let M := fun w => -((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun b => A (b,w) s) x))
    let S := fun w => axisForce μ F r x s (φ w)-meanForce μ F r x
    ∃ C B : ℝ≥0, ∀ (δ : ℝ) (p : E×E), ‖δ • (M p.1 p.2,-S p.1)‖ ≤
      |δ| *((C:ℝ)*‖p‖+B) := by
  intro F μ M S
  have hDisk (t : ℝ) (ht : t ∈ Icc 0 s) : axisGain t ∈ disk := by
    change t^2+(0:ℝ)^2 < 1
    have hh : t < 1 := ht.2.trans_lt hs1
    nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < 1+t by linarith [ht.1])]
  let a₀ : ℝ≥0 := ⟨a,ha.le⟩
  let K₁ : ℝ≥0 := 2*‖r‖₊^2*a₀*‖((1,0):Gain)‖₊
  have hVel (t : ℝ) (ht : t ∈ Icc 0 s) :
      LipschitzWith K₁ (actualVelocity μ F r x axisGain t) :=
    (v13_gainField_space_uniform hk ha hr hr1 hU hsc hLip x₀ hmode x (hDisk t ht)
      (deriv axisGain t)).weaken (by simp [K₁,a₀,deriv_axisGain])
  obtain ⟨L,Φ,_,hΦI,hΦ⟩ := ColdStartV13.GainGlobal.v13_gain_compact_flow hk ha hr hr1 hU hsc
    hLip x₀ hmode x axisGain axisGain_c1 hs hDisk
  have hΦA (z : E×E) : Φ z = (φ z.1,z.2) := by
    obtain ⟨Z,hZ0,hZs,hZD⟩ := hΦ z
    let Y := fun t => (A (x,z.1) t,z.2)
    have hY (t : ℝ) (ht : t ∈ Icc 0 s) :
        HasDerivWithinAt Y (actualVelocity μ F r x axisGain t (Y t)) (Icc 0 s) t := by
      rw [actualVelocity_axis]
      exact ((hA (x,z.1)).2 t ht).prodMk (hasDerivWithinAt_const t (Icc 0 s) z.2)
    have hYZ : Z 0 = Y 0 := by simp [Y,hZ0,(hA (x,z.1)).1]
    rw [← hZs,trajectories_eq hVel hZD hY hYZ (right_mem_Icc.mpr hs.le),hφ]
  have hInv (w : E) : φ.symm w = (Φ.symm (w,0)).1 := by
    have hh : Φ (φ.symm w,0) = (w,0) := by rw [hΦA,φ.apply_symm_apply]
    exact congrArg Prod.fst ((Φ.symm_apply_apply (φ.symm w,0)).symm.trans
      (congrArg Φ.symm hh))
  have hφInv : LipschitzWith L φ.symm := by
    have hEq : (⇑φ.symm : E→E) = fun w => (Φ.symm (w,0)).1 := funext hInv
    rw [hEq]
    simpa only [mul_one,one_mul,Function.comp_def] using
      (LipschitzWith.prod_fst.comp (hΦI.comp (LipschitzWith.prodMk_right (0:E))))
  have hφLip : LipschitzWith K φ := by
    rw [show (⇑φ : E→E) = fun w => A (x,w) s from funext hφ]
    simpa only [mul_one,Function.comp_def] using (hK.comp (LipschitzWith.prodMk_left x))
  let r₀ : ℝ≥0 := ⟨r,hr.le⟩
  have hQ : LipschitzWith (K₁/r₀) (axisForce μ F r x s) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    have hh := (hVel s (right_mem_Icc.mpr hs.le)).dist_le_mul (u,0) (v,0)
    simp only [actualVelocity_axis,Prod.dist_eq,dist_self,max_eq_left dist_nonneg] at hh
    rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg hr.le] at hh
    have hco : ((K₁/r₀:ℝ≥0):ℝ) = (K₁:ℝ)/r := NNReal.coe_div _ _
    rw [dist_eq_norm,hco,div_mul_eq_mul_div]
    exact (le_div_iff₀ hr).mpr (by simpa only [mul_comm] using hh)
  let C₁ := L*K
  let C₂ : ℝ≥0 := (K₁/r₀)*K
  have hS : LipschitzWith C₂ S := by
    apply LipschitzWith.of_dist_le_mul
    intro y w
    have h := (hQ.comp hφLip).dist_le_mul y w
    change dist (axisForce μ F r x s (φ y)-meanForce μ F r x)
      (axisForce μ F r x s (φ w)-meanForce μ F r x) ≤ (C₂:ℝ)*dist y w
    simpa only [dist_sub_right,Function.comp_def,C₂] using h
  have hM (w : E) : ‖M w‖ ≤ (C₁:ℝ) := by
    have hC : LipschitzWith K (fun b => A (b,w) s) := by
      simpa only [mul_one,Function.comp_def] using (hK.comp (LipschitzWith.prodMk_right w))
    dsimp only [M,C₁]
    rw [norm_neg,NNReal.coe_mul]
    exact ((fderiv ℝ φ.symm (φ w)).opNorm_comp_le _).trans
      (mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hφInv)
        (norm_fderiv_le_of_lipschitz ℝ hC) (norm_nonneg _) L.coe_nonneg)
  let B := ‖S 0‖₊
  refine ⟨C₁+C₂,B,fun δ p => ?_⟩
  rw [norm_smul,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [Prod.norm_def,norm_neg,NNReal.coe_add, max_le_iff]
  constructor
  · have h := (ContinuousLinearMap.le_opNorm (M p.1) p.2).trans
      (mul_le_mul (hM p.1) (norm_snd_le p) (norm_nonneg _) (by positivity))
    exact h.trans ((mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right C₂.coe_nonneg) (norm_nonneg p)).trans
      (le_add_of_nonneg_right B.coe_nonneg))
  · have hh := hS.dist_le_mul p.1 0
    rw [dist_eq_norm,dist_zero_right] at hh
    have h := (norm_le_norm_sub_add (S p.1) (S 0)).trans
      (add_le_add (hh.trans (mul_le_mul_of_nonneg_left (norm_fst_le p) C₂.coe_nonneg)) le_rfl)
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left C₁.coe_nonneg) (norm_nonneg p)) le_rfl)

end
end ColdStartV13.GainSkewRegularity
