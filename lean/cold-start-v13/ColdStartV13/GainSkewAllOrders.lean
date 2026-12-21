import ColdStartV13.GainSmoothAllOrders
import ColdStartV13.GainSkewRegularity
import ColdStartV13.GainLiftedSmooth
import ColdStartV13.GainSkewScalar

/-! All finite-order regularity of the actual gain endpoints and their inverses. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter
open scoped NNReal Topology

namespace ColdStartV13.GainSkewAllOrders
open ColdStartV13.HeatMomentJoint ColdStartV13.GainSmoothAllOrders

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

set_option maxHeartbeats 800000 in
/-- Arbitrary finite-order smoothness of the true lifted gain path,
using the actual uniform spatial Lipschitz bound and heat-regularized field.
No extra smoothness of the original target is assumed. -/
theorem v13_gain_path_order (n : ℕ) {U : E→ℝ} {κ a r : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (G : ℝ→Gain) (hG : ContDiff ℝ ((n:WithTop ℕ∞)+1) G)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hg : ∀ t ∈ Icc t₀ t₁, G t ∈ disk)
    (Y : State E → ℝ → E×E)
    (hY : ∀ p, Y p t₀ = p.2 ∧ ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt (Y p)
      (actualVelocity (gibbs (scaledPotential U a)) (scaledPotential U a) r p.1 G t (Y p t))
      (Icc t₀ t₁) t) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc t₀ t₁, ContDiff ℝ (n:WithTop ℕ∞) (fun p => Y p t) ∧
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
  have hV : ContDiffOn ℝ (n:WithTop ℕ∞) (Function.uncurry v) (T ×ˢ Set.univ) := by
    exact lifted_gain_velocity_joint_contDiffOn hFF hFL hZ hr G n hG
  have hA₀ (p : State E) : A p t₀ = p := by simp [A,(hY p).1]
  have hA (p : State E) (t : ℝ) (htt : t ∈ Icc t₀ t₁) : HasDerivWithinAt (A p)
      (v t (A p t)) (Icc t₀ t₁) t :=
    (hasDerivWithinAt_const t (Icc t₀ t₁) p.1).prodMk ((hY p).2 t htt)
  let k := fun t => ‖ContinuousLinearMap.inr ℝ E (E×E)‖₊ *
    (‖velocityLinear (E:=E) r (deriv G t)‖₊ * (a₀ * ‖liftedCenter (E:=E) r (G t)‖₊))
  have hDg : Continuous (deriv G) := hG.continuous_deriv (by simpa only [add_zero,add_comm (1:WithTop ℕ∞) (n:WithTop ℕ∞)] using add_le_add_right (show (0:WithTop ℕ∞) ≤ n by positivity) 1)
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
  have hAC := compact_spatial_endpoint_order n (State E) v ht T hT hg hV K hv A hA₀ hA
  refine ⟨K',fun t htt => ⟨contDiff_snd.comp (hAC t htt),?_⟩⟩
  simpa only [one_mul,Function.comp_def,A] using (LipschitzWith.prod_snd.comp (hAL t htt))


omit [MeasurableSpace E] [BorelSpace E] in
theorem equiv_inv_contDiff_succ (n : ℕ) (e : E≃E)
    (hE : ContDiff ℝ ((n:WithTop ℕ∞)+1) e)
    (hI : ContDiff ℝ 1 e.symm) : ContDiff ℝ ((n:WithTop ℕ∞)+1) e.symm := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  let x := e.symm z
  let J := fderiv ℝ (⇑e) x
  let K := fderiv ℝ (⇑e.symm) z
  have hex : e x = z := e.apply_symm_apply z
  have hJ : HasFDerivAt (⇑e) J x := (hE.differentiable (by positivity) x).hasFDerivAt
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
  have hst := hEc.hasStrictFDerivAt' hL (by positivity)
  let R := hEc.localInverse hL (by norm_num)
  have hR : ContDiffAt ℝ ((n:WithTop ℕ∞)+1) R (e x) := hEc.to_localInverse hL (by norm_num)
  have hR' : ∀ᶠ y in 𝓝 (e x), e (R y) = y := hst.eventually_right_inverse
  have hEq : (⇑e.symm : E→E) =ᶠ[𝓝 (e x)] R := by
    filter_upwards [hR'] with y hy
    apply e.injective
    rw [e.apply_symm_apply,hy]
  rw [← hex]
  exact hR.congr_of_eventuallyEq hEq


end
end ColdStartV13.GainSkewAllOrders
