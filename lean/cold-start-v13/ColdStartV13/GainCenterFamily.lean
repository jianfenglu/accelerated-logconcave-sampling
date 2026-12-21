import ColdStartV13.GainCenterField
import ColdStartV13.GainBackward

/-! Joint C¹ center-observation flow with the actual pushed Gaussian law. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter
open ColdStartV13.GaussianObservation ColdStartV13.GaussianObservationTwo
open ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
open ColdStartV13.GainPath ColdStartV13.GainFlow ColdStartV13.GainFieldLipschitz
open ColdStartV13.ForceMixing ColdStartV13.ForceContinuity ColdStartV13.GainCenterField
open ColdStartV13.GainFlowJoint ColdStartV13.GainBackward ColdStartV13.CurvatureBridge
open scoped NNReal Topology

open private ColdStartV13.GainCenterField.continuous_liftedCenter from ColdStartV13.GainCenterField
open private ColdStartV13.PosteriorHessianContinuity.continuous_velocityLinear
  from ColdStartV13.PosteriorHessianContinuity

namespace ColdStartV13.GainCenterFamily

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : NormedSpace ℝ ℝ := NormedField.toNormedSpace
private local instance : NormedAddCommGroup (State E→L[ℝ]State E) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (State E→L[ℝ]State E) :=
  ContinuousLinearMap.toNormedSpace

set_option maxHeartbeats 800000 in
/-- The actual from-zero gain transport can be chosen jointly C¹ and
globally Lipschitz in the external center and the initial observation,
with a uniform bound over the compact time interval. -/
theorem v13_gain_from_zero_center_family {U : E → ℝ} {κ a r : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (G : ℝ→Gain) (hG : ContDiff ℝ 1 G)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hg : ∀ t ∈ Icc t₀ t₁, G t ∈ disk) (hzero : G t₀ = 0) :
    let F := scaledPotential U a
    let μ := gibbs F
    let Γ := (stdGaussian E).prod (stdGaussian E)
    ∃ M : ℝ≥0, ∃ Y : State E → ℝ → E×E,
      (∀ p, Y p t₀ = p.2 ∧ ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt (Y p)
        (actualVelocity μ F r p.1 G t (Y p t)) (Icc t₀ t₁) t) ∧
      (∀ t ∈ Icc t₀ t₁, ContDiff ℝ 1 (fun p => Y p t) ∧ LipschitzWith M (fun p => Y p t)) ∧
      ∀ x t, t ∈ Icc t₀ t₁ →
        Measure.map (fun z => Y (x,z) t) Γ = (pairObservationJoint μ x r (G t).1 (G t).2).fst := by
  intro F μ Γ
  let v := liftedVelocity μ F r G
  let D := fun p : ℝ×State E => liftedJacobian μ r (G p.1) (deriv G p.1) p.2
  obtain ⟨P,J,hP,hJ₀,hJ,hJD⟩ := v13_lifted_flow_variation hk ha hr hr1 hU hsc hLip x₀ hmode G hG ht hg
  have hk' : 0 < κ := zero_lt_one.trans_le hk
  have hZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr hk') hsc hU.continuous x₀ hmode)
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  let a₀ : ℝ≥0 := ⟨a,ha.le⟩
  have hFF : ContDiff ℝ 1 F := hU.comp (contDiff_const.smul contDiff_id)
  have hFL : LipschitzWith a₀ (gradient F) :=
    lipschitz_scaled_gradient (hU.differentiable (by norm_num)) hLip a₀
  let k := fun t => ‖ContinuousLinearMap.inr ℝ E (E×E)‖₊ *
    (‖velocityLinear (E:=E) r (deriv G t)‖₊ * (a₀ * ‖liftedCenter (E:=E) r (G t)‖₊))
  have hDg : Continuous (deriv G) := by
    have h := (contDiff_one_iff_fderiv.mp hG).2
    simpa only [fderiv_apply_one_eq_deriv] using h.clm_apply (continuous_const (y:=(1:ℝ)))
  have hkC : Continuous k :=
    continuous_const.mul (((ColdStartV13.PosteriorHessianContinuity.continuous_velocityLinear r).comp
      hDg).nnnorm.mul (continuous_const.mul
        (((ColdStartV13.GainCenterField.continuous_liftedCenter r).comp hG.continuous).nnnorm)))
  have hne : (Icc t₀ t₁).Nonempty := ⟨t₀,left_mem_Icc.mpr ht.le⟩
  obtain ⟨tk,_,hK⟩ := isCompact_Icc.exists_isMaxOn hne hkC.continuousOn
  let K : ℝ≥0 := k tk
  have hL (t : ℝ) (ht' : t ∈ Icc t₀ t₁) : LipschitzWith K (v t) :=
    (v13_lifted_lipschitz hk ha hr hr1 hU hsc hLip x₀ hmode G t (hg t ht')).weaken (hK ht')
  have hD (t : ℝ) (ht' : t ∈ Icc t₀ t₁) (p : State E) : HasFDerivAt (v t) (D (t,p)) p :=
    liftedVelocity_hasFDerivAt hFF hFL hZ hr G t (hg t ht') p
  have hDc (t : ℝ) (ht' : t ∈ Icc t₀ t₁) (p : State E) : ContinuousAt D (t,p) :=
    liftedJacobian_continuousAt μ hr G hG (t,p) (hg t ht')
  have hJC := variation_joint_continuousOn ht v K hL D hD hDc P (fun p => (hP p).1)
    (fun p t ht' => (hP p).2 t ht') J hJ₀ hJ
  let Y := fun p : State E => fun t => (P p t).2
  let M : ℝ≥0 := ⟨Real.exp (K*(t₁-t₀)), (Real.exp_pos _).le⟩
  have hYL (t : ℝ) (ht' : t ∈ Icc t₀ t₁) : LipschitzWith M (fun p => Y p t) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    have h :=
      dist_le_of_trajectories_ODE_of_mem (s:=fun _ => Set.univ)
        (fun t htt => (hL t (Ico_subset_Icc_self htt)).lipschitzOnWith)
        (fun t htt => ((hP p).2 t htt).continuousWithinAt)
        (fun t htt => ((hP p).2 t (Ico_subset_Icc_self htt)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem htt)) (fun _ _ => Set.mem_univ _)
        (fun t htt => ((hP q).2 t htt).continuousWithinAt)
        (fun t htt => ((hP q).2 t (Ico_subset_Icc_self htt)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem htt)) (fun _ _ => Set.mem_univ _) le_rfl t ht'
    rw [(hP p).1,(hP q).1] at h
    have hm : Real.exp ((K:ℝ)*(t-t₀)) ≤ M :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht'.2 t₀) K.coe_nonneg)
    have hle : dist (Y p t) (Y q t) ≤ dist (P p t) (P q t) := by
      rw [Prod.dist_eq]
      exact le_max_right .. 
    exact hle.trans ((h.trans (mul_le_mul_of_nonneg_left hm dist_nonneg)).trans_eq (mul_comm _ _))
  have hYC (t : ℝ) (ht' : t ∈ Icc t₀ t₁) : ContDiff ℝ 1 (fun p => Y p t) := by
    have hc : Continuous (fun p => J p t) := continuousOn_univ.mp
      (hJC.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ _ => ⟨ht',trivial⟩))
    have hdiff : ContDiff ℝ 1 (fun p => P p t) := (contDiff_one_iff_fderiv).mpr
      ⟨fun p => (hJD t ht' p).differentiableAt,
       hc.congr (fun p => (hJD t ht' p).fderiv.symm)⟩
    exact contDiff_snd.comp hdiff
  have hY (p : State E) : Y p t₀ = p.2 ∧ ∀ t ∈ Icc t₀ t₁,
      HasDerivWithinAt (Y p) (actualVelocity μ F r p.1 G t (Y p t)) (Icc t₀ t₁) t := by
    refine ⟨congrArg Prod.snd (hP p).1,fun t ht' => ?_⟩
    have hFst (s : ℝ) (hs : s ∈ Icc t₀ t₁) :
        HasDerivWithinAt (fun u => (P p u).1) (0:E) (Icc t₀ t₁) s :=
      (ContinuousLinearMap.fst ℝ E (E×E)).hasFDerivAt.comp_hasDerivWithinAt s ((hP p).2 s hs)
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hFst
      (fun _ _ => by simp : ∀ s ∈ Icc t₀ t₁, ‖(0:E)‖ ≤ (0:ℝ))
      (convex_Icc t₀ t₁) (left_mem_Icc.mpr ht.le) ht'
    simp only [zero_mul,norm_le_zero_iff,sub_eq_zero,(hP p).1] at h
    have h' := (ContinuousLinearMap.snd ℝ E (E×E)).hasFDerivAt.comp_hasDerivWithinAt t ((hP p).2 t ht')
    exact h'.congr_deriv (by change actualVelocity μ F r (P p t).1 G t (P p t).2 = _; rw [h])
  refine ⟨M,Y,hY,fun t ht' => ⟨hYC t ht',hYL t ht'⟩,fun x t ht' => ?_⟩
  obtain ⟨Yn,hYn₀,hYn,hΝ⟩ := v13_gain_transport_from_zero hk ha hr hr1 hU hsc hLip x₀ hmode x G hG ht hg hzero
  have hL' (s : ℝ) (hs : s ∈ Icc t₀ t₁) : LipschitzWith K (actualVelocity μ F r x G s) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    have h := (hL s hs).dist_le_mul (x,p) (x,q)
    have hh : dist ((v s (x,p)).2) ((v s (x,q)).2) ≤ dist (v s (x,p)) (v s (x,q)) := by
      rw [Prod.dist_eq]
      exact le_max_right .. 
    have he : dist (x,p) (x,q) = dist p q := by rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
    rw [he] at h
    exact hh.trans h
  have heq (z : E×E) : EqOn (Y (x,z)) (Yn z) (Icc t₀ t₁) := by
    refine ODE_solution_unique_of_mem_Icc_right (s:=fun _ => Set.univ)
      (fun s hs => (hL' s (Ico_subset_Icc_self hs)).lipschitzOnWith)
      (fun s hs => ((hY (x,z)).2 s hs).continuousWithinAt)
      (fun s hs => ((hY (x,z)).2 s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
      (fun _ _ => Set.mem_univ _)
      (fun s hs => (hYn z s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hYn z s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
      (fun _ _ => Set.mem_univ _) ((hY (x,z)).1.trans (hYn₀ z).symm)
  rw [show (fun z => Y (x,z) t) = (fun z => Yn z t) from funext (fun z => heq z ht')]
  exact hΝ t ht'

end
end ColdStartV13.GainCenterFamily
