import ColdStartV13.GainWeakTime
import ColdStartV13.V13SignedAngularPhysicalAdjoint
import ColdStartV13.V13SignedAngularProductDiv
import ColdStartV13.V13SignedAngularCenterColumn
import ColdStartV13.V13SignedAngularWeakJets

/-! Weak time differentiation of the Gaussian-adjoint gain identity. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter
open scoped NNReal Topology

namespace ColdStartV13.SignedAngularReferenceVariation
open ColdStartV13.GainWeakTime

noncomputable section

section Actual

open ColdStartV13.GaussianObservation ColdStartV13.GaussianObservationTwo
open ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
open ColdStartV13.GainPath ColdStartV13.GainFlow ColdStartV13.GainFieldLipschitz
open ColdStartV13.GainCenterField ColdStartV13.GainCenterFamily ColdStartV13.GainCenterVariation
open ColdStartV13.GainWeakDivergence ColdStartV13.ForceMixing ColdStartV13.CurvatureBridge

open private ColdStartV13.GainCenterField.continuous_liftedCenter from ColdStartV13.GainCenterField
open private ColdStartV13.PosteriorHessianContinuity.continuous_velocityLinear
  from ColdStartV13.PosteriorHessianContinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : NormedSpace ℝ ℝ := NormedField.toNormedSpace
private local instance : NormedAddCommGroup ((E×E)→L[ℝ](E×E)) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ ((E×E)→L[ℝ](E×E)) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E→L[ℝ](E×E)) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E→L[ℝ](E×E)) := ContinuousLinearMap.toNormedSpace

set_option maxHeartbeats 1000000 in
/-- Third identity of v13 Eq. (variation), in weak Gaussian-adjoint form:
the time derivative of the actual posterior force tested against a
compact C¹ Gaussian-input function is the adjoint of the exact
variational velocity `-J D_x v` (equivalently `r J dg H`). -/
theorem reference_with_law {U : E → ℝ} {κ a r : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (G : ℝ→Gain) (hG : ContDiff ℝ 1 G)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hg : ∀ t ∈ Icc t₀ t₁, G t ∈ disk) (hzero : G t₀ = 0)
    (x : E) :
    let F := scaledPotential U a
    let μ := gibbs F
    let Γ := (stdGaussian E).prod (stdGaussian E)
    ∃ Φ : ℝ → (E×E) ≃ (E×E),
      (∀ z, Φ t₀ z = z ∧ ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt (fun s => Φ s z)
        (actualVelocity μ F r x G t (Φ t z)) (Icc t₀ t₁) t) ∧
      (∀t∈Icc t₀ t₁, ContDiff ℝ 1 (Φ t) ∧ ContDiff ℝ 1 (Φ t).symm ∧
        Measure.map (Φ t) Γ = (pairObservationJoint μ x r (G t).1 (G t).2).fst) ∧
      ∀ t ∈ Ioo t₀ t₁, ∀ ψ : E×E→ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → ∀ h : E,
        HasDerivAt (fun s => ∫ z, ψ z * inner ℝ (pairForce μ F r x (G s) (Φ s z)) h ∂Γ)
          (∫ z, fderiv ℝ ψ z
            (-((fderiv ℝ (Φ t).symm (Φ t z))
              ((centerJacobian μ r (G t) (deriv G t) (x,Φ t z)) h))) ∂Γ) t := by
  classical
  intro F μ Γ
  let S := Ioo t₀ t₁
  obtain ⟨Y,hY,hWeak⟩ :=
    v13_gain_weak_gaussian_divergence hk ha hr hr1 hU hsc hLip x₀ hmode G hG ht hg hzero
  choose Φ₀ hΦ₀ hWeak₀ using fun t htt => hWeak t htt x
  let Φ : ℝ → (E×E) ≃ (E×E) :=
    fun t => if hh : t ∈ Icc t₀ t₁ then Φ₀ t hh else Equiv.refl _
  have hΦY (t : ℝ) (htt : t ∈ Icc t₀ t₁) (z : E×E) : Φ t z = Y (x,z) t := by
    dsimp [Φ]
    split
    · rename_i hh
      exact hΦ₀ t hh z
    · contradiction
  have hk' : 0 < κ := zero_lt_one.trans_le hk
  have hZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr hk') hsc hU.continuous x₀ hmode)
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  let a₀ : ℝ≥0 := ⟨a,ha.le⟩
  have hFL : LipschitzWith a₀ (gradient F) :=
    lipschitz_scaled_gradient (hU.differentiable (by norm_num)) hLip a₀
  let f := fun x t => actualVelocity μ F r x G t
  have hDg : Continuous (deriv G) := by
    have h := (contDiff_one_iff_fderiv.mp hG).2
    simpa only [fderiv_apply_one_eq_deriv] using h.clm_apply (continuous_const (y:=(1:ℝ)))
  have hne : (Icc t₀ t₁).Nonempty := ⟨t₀,left_mem_Icc.mpr ht.le⟩
  obtain ⟨td,_,hd⟩ := isCompact_Icc.exists_isMaxOn hne hDg.nnnorm.continuousOn
  let K : ℝ≥0 := 2*‖r‖₊^2*a₀*‖deriv G td‖₊
  have hL (y : E) (t : ℝ) (ht' : t ∈ Icc t₀ t₁) : LipschitzWith K (f y t) :=
    (v13_gainField_space_uniform hk ha hr hr1 hU hsc hLip x₀ hmode y (hg t ht')
      (deriv G t)).weaken (mul_le_mul_of_nonneg_left (hd ht') zero_le)
  have hΦpath (z : E×E) (t : ℝ) (htt : t∈Icc t₀ t₁) :
      HasDerivWithinAt (fun s => Φ s z) (f x t (Φ t z)) (Icc t₀ t₁) t := by
    rw [hΦY t htt]
    exact ((hY (x,z)).2 t htt).congr (fun s hs => hΦY s hs z) (hΦY t htt z)
  have hΦinit (z : E×E) : Φ t₀ z=z :=
    (hΦY t₀ (left_mem_Icc.mpr ht.le) z).trans (hY (x,z)).1
  let N : ℝ≥0 := ⟨Real.exp (K*(t₁-t₀)),(Real.exp_pos _).le⟩
  have hInvLip (t : ℝ) (htt : t ∈ Icc t₀ t₁) : LipschitzWith N (Φ t).symm := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    have hsub : Icc t₀ t ⊆ Icc t₀ t₁ := Icc_subset_Icc_right htt.2
    have h := trajectories_backward_dist htt.1 (fun s hs => hL x s (hsub hs))
      (fun s hs => (hΦpath ((Φ t).symm z) s (hsub hs)).mono hsub)
      (fun s hs => (hΦpath ((Φ t).symm w) s (hsub hs)).mono hsub)
    rw [hΦinit,hΦinit,(Φ t).apply_symm_apply,(Φ t).apply_symm_apply] at h
    exact (h.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right htt.2 t₀) K.coe_nonneg))
      dist_nonneg)).trans_eq (mul_comm _ _)
  obtain ⟨_,Y₁,hY₁,hY₁C,hPush⟩ := v13_gain_from_zero_center_family hk ha hr hr1 hU hsc hLip x₀ hmode G hG ht hg hzero
  have hY₁Eq (p : State E) (t : ℝ) (htt : t∈Icc t₀ t₁) : Y p t = Y₁ p t :=
    forward_paths_agree (f p.1) (hL p.1) (fun z => Y (p.1,z)) (fun z => Y₁ (p.1,z))
      (fun z => ⟨(hY (p.1,z)).1,(hY₁ (p.1,z)).1⟩)
      (fun z => (hY (p.1,z)).2) (fun z => (hY₁ (p.1,z)).2) p.2 htt
  have hYC (t : ℝ) (htt : t ∈ Icc t₀ t₁) : ContDiff ℝ 1 (fun p => Y p t) := by
    rw [show (fun p => Y p t) = fun p => Y₁ p t from funext (fun p => hY₁Eq p t htt)]
    exact (hY₁C t htt).1
  have hΦC (t : ℝ) (htt : t∈Icc t₀ t₁) : ContDiff ℝ 1 (Φ t) := by
    rw [show (Φ t : E×E→E×E) = fun z => Y (x,z) t from funext (hΦY t htt)]
    exact (hYC t htt).comp (contDiff_const.prodMk contDiff_id)
  have hΦI (t : ℝ) (htt : t∈Icc t₀ t₁) : ContDiff ℝ 1 (Φ t).symm :=
    equiv_symm_contDiff (Φ t) (hΦC t htt) (hInvLip t htt)
  let J := fun t z => fderiv ℝ (Φ t).symm (Φ t z)
  let C := fun t z => fderiv ℝ (fun u => Y (u,z) t) x
  let H := fun t z => centerJacobian μ r (G t) (deriv G t) (x,Φ t z)
  let M := fun t z => -((J t z).comp (C t z))
  let D := fun t z => -((J t z).comp (H t z))
  have hMdot (z : E×E) (t : ℝ) (htt : t ∈ Icc t₀ t₁) :
      HasDerivWithinAt (fun s => M s z) (D t z) (Icc t₀ t₁) t := by
    obtain ⟨Y₂,B₂,J₂,C₂,hY₂,hV₂⟩ := v13_gain_center_variation hk ha hr hr1 hU hsc hLip
      x₀ hmode G hG ht hg x z
    have hY₂Eq (p : State E) (s : ℝ) (hss : s∈Icc t₀ t₁) : Y p s = Y₂ p s :=
      forward_paths_agree (f p.1) (hL p.1) (fun w => Y (p.1,w)) (fun w => Y₂ (p.1,w))
        (fun w => ⟨(hY (p.1,w)).1,(hY₂ (p.1,w)).1⟩)
        (fun w => (hY (p.1,w)).2) (fun w => (hY₂ (p.1,w)).2) p.2 hss
    have hJ₂ (s : ℝ) (hss : s∈Icc t₀ t₁) : J₂ s = J s z := by
      have hB : HasFDerivAt (Φ s) (B₂ s) z :=
        (hV₂ s hss).1.congr_of_eventuallyEq (Eventually.of_forall (fun w =>
          (hΦY s hss w).trans (hY₂Eq (x,w) s hss)))
      have hh : HasFDerivAt (Φ s) (B₂ s) ((Φ s).symm (Φ s z)) := by
        rw [(Φ s).symm_apply_apply]
        exact hB
      have hI := ((hΦI s hss).differentiable (by norm_num) (Φ s z)).hasFDerivAt
      have hComp := hh.comp (Φ s z) hI
      have hId : HasFDerivAt ((Φ s) ∘ (Φ s).symm) (ContinuousLinearMap.id ℝ (E×E)) (Φ s z) :=
        (hasFDerivAt_id (Φ s z)).congr_of_eventuallyEq
          (Eventually.of_forall (fun w => (Φ s).apply_symm_apply w))
      have he : (B₂ s).comp (J s z) = ContinuousLinearMap.id ℝ (E×E) := hComp.unique hId
      calc
        J₂ s = (J₂ s).comp ((B₂ s).comp (J s z)) := by rw [he,ContinuousLinearMap.comp_id]
        _ = J s z := by rw [← ContinuousLinearMap.comp_assoc,(hV₂ s hss).2.2.1,ContinuousLinearMap.id_comp]
    have hC₂ (s : ℝ) (hss : s∈Icc t₀ t₁) : C₂ s = C s z :=
      ((hV₂ s hss).2.1.congr_of_eventuallyEq (Eventually.of_forall (fun u => hY₂Eq (u,z) s hss))).fderiv.symm
    have hMEq (s : ℝ) (hss : s∈Icc t₀ t₁) : M s z = -((J₂ s).comp (C₂ s)) := by
      simp only [M,hJ₂ s hss,hC₂ s hss]
    have h := (hV₂ t htt).2.2.2
    have h' := h.congr (fun s hss => hMEq s hss) (hMEq t htt)
    simpa only [D,H,hJ₂ t htt,← hY₂Eq (x,z) t htt,← hΦY t htt z] using h'
  have hJc (t : ℝ) (htt : t∈Icc t₀ t₁) : Continuous (J t) :=
    ((contDiff_one_iff_fderiv.mp (hΦI t htt)).2).comp (hΦC t htt).continuous
  have hCc (t : ℝ) (htt : t∈Icc t₀ t₁) : Continuous (C t) := by
    let I := ContinuousLinearMap.inl ℝ E (E×E)
    have h : Continuous (fun z : E×E => (fderiv ℝ (fun p : State E => Y p t) (x,z)).comp I) :=
      (((contDiff_one_iff_fderiv.mp (hYC t htt)).2).comp
        (continuous_const.prodMk continuous_id)).clm_comp continuous_const
    apply h.congr
    intro z
    let j : E→State E := fun y => (y,z)
    have hj : HasFDerivAt j I x := hasFDerivAt_prodMk_left x z
    have hd' : HasFDerivAt (fun p : State E => Y p t)
        (fderiv ℝ (fun p : State E => Y p t) (x,z)) (j x) :=
      ((hYC t htt).differentiable (by norm_num) _).hasFDerivAt
    exact (hd'.comp x hj).fderiv.symm
  have hHc (t : ℝ) (htt : t∈Icc t₀ t₁) : Continuous (H t) := by
    let Δ := fun z => liftedJacobian μ r (G t) (deriv G t) (x,Φ t z)
    let I := ContinuousLinearMap.inl ℝ E (E×E)
    let P := ContinuousLinearMap.snd ℝ E (E×E)
    have hΔ : Continuous Δ := by
      apply continuous_iff_continuousAt.mpr
      intro z
      let c := fun w : E×E => (t,x,Φ t w)
      have hc : Continuous c := continuous_const.prodMk (continuous_const.prodMk (hΦC t htt).continuous)
      have hh := liftedJacobian_continuousAt μ hr G hG (c z) (hg t htt)
      exact hh.comp hc.continuousAt
    have hh : Continuous (fun z => P.comp ((Δ z).comp I)) :=
      continuous_const.clm_comp (hΔ.clm_comp continuous_const)
    apply hh.congr
    intro z
    apply ContinuousLinearMap.ext
    intro w
    change (H t z) (liftedCenter r (G t) (w,0)) = (H t z) w
    simp [liftedCenter]
  let k := fun t => ‖ContinuousLinearMap.inr ℝ E (E×E)‖₊ *
    (‖velocityLinear (E:=E) r (deriv G t)‖₊ * (a₀ * ‖liftedCenter (E:=E) r (G t)‖₊))
  have hkC : Continuous k :=
    continuous_const.mul (((ColdStartV13.PosteriorHessianContinuity.continuous_velocityLinear r).comp
      hDg).nnnorm.mul (continuous_const.mul
        (((ColdStartV13.GainCenterField.continuous_liftedCenter r).comp hG.continuous).nnnorm)))
  obtain ⟨tk,_,hK⟩ := isCompact_Icc.exists_isMaxOn hne hkC.continuousOn
  let P := ContinuousLinearMap.snd ℝ E (E×E)
  let I := ContinuousLinearMap.inl ℝ E (E×E)
  let Cst : ℝ := ‖P‖ * ((k tk:ℝ)*‖I‖)
  have hCst₀ : 0 ≤ Cst := by dsimp [Cst]; positivity
  have hHs (t : ℝ) (htt : t∈Icc t₀ t₁) (z : E×E) : ‖H t z‖ ≤ Cst := by
    let Δ := liftedJacobian μ r (G t) (deriv G t) (x,Φ t z)
    have he : H t z = P.comp (Δ.comp I) := by
      apply ContinuousLinearMap.ext
      intro w
      change (H t z) w = (H t z) (liftedCenter r (G t) (w,0))
      simp [liftedCenter]
    have hV := v13_lifted_lipschitz hk ha hr hr1 hU hsc hLip x₀ hmode G t (hg t htt)
    have hV' := hV.weaken (hK htt)
    have hFF : ContDiff ℝ 1 F := hU.comp (contDiff_const.smul contDiff_id)
    have hdf := liftedVelocity_hasFDerivAt hFF hFL hZ hr G t (hg t htt) (x,Φ t z)
    have hΔ : ‖Δ‖ ≤ k tk := by
      have heq : fderiv ℝ (liftedVelocity μ F r G t) (x,Φ t z) = Δ := hdf.fderiv
      rw [← heq]
      exact norm_fderiv_le_of_lipschitz ℝ hV'
    rw [he]
    exact (P.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
      (((Δ.opNorm_comp_le I)).trans (mul_le_mul_of_nonneg_right hΔ (norm_nonneg _))) (norm_nonneg _))
  have hDnorm (t : ℝ) (htt : t∈Icc t₀ t₁) (z : E×E) : ‖D t z‖ ≤ (N:ℝ)*Cst := by
    have hJ := norm_fderiv_le_of_lipschitz ℝ (x₀:=Φ t z) (hInvLip t htt)
    change ‖-((J t z).comp (H t z))‖ ≤ _
    simp only [norm_neg]
    exact ((J t z).opNorm_comp_le (H t z)).trans
      (mul_le_mul hJ (hHs t htt z) (norm_nonneg _) N.coe_nonneg)
  refine ⟨Φ,fun z => ⟨hΦinit z,hΦpath z⟩,fun t htt => ⟨hΦC t htt,hΦI t htt,?_⟩,
    fun t htt ψ hψ hψs h => ?_⟩
  · rw [show (Φ t : E×E→E×E)=fun z=>Y₁ (x,z) t from funext fun z=>
      (hΦY t htt z).trans (hY₁Eq (x,z) t htt)]
    exact hPush x t htt
  let m := fun s z => M s z h
  let d := fun s z => D s z h
  let R := fun s z => ψ z * inner ℝ (pairForce μ F r x (G s) (Φ s z) - meanForce μ F r x) h
  have hm (s : ℝ) (hs : s∈S) : Continuous (m s) :=
    (((hJc s (Ioo_subset_Icc_self hs)).clm_comp (hCc s (Ioo_subset_Icc_self hs))).neg).clm_apply continuous_const
  have hd' (s : ℝ) (hs : s∈S) : Continuous (d s) :=
    (((hJc s (Ioo_subset_Icc_self hs)).clm_comp (hHc s (Ioo_subset_Icc_self hs))).neg).clm_apply continuous_const
  have hmd (s : ℝ) (hs : s∈S) (z : E×E) : HasDerivAt (fun t => m t z) (d s z) s := by
    have hh : HasDerivAt (fun t => M t z) (D s z) s :=
      (hMdot z s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    exact (ContinuousLinearMap.apply ℝ (E×E) h).hasFDerivAt.comp_hasDerivAt s hh
  have hb (s : ℝ) (hs : s∈S) (z : E×E) : ‖d s z‖ ≤ ((N:ℝ)*Cst)*‖h‖ :=
    ((D s z).le_opNorm h).trans
      (mul_le_mul_of_nonneg_right (hDnorm s (Ioo_subset_Icc_self hs) z) (norm_nonneg _))
  have hEq (s : ℝ) (hs : s∈S) : (∫ z, R s z ∂Γ) = ∫ z, fderiv ℝ ψ z (m s z) ∂Γ := by
    have hs' : s ∈ Icc t₀ t₁ := Ioo_subset_Icc_self hs
    have he : Φ s = Φ₀ s hs' := by dsimp [Φ]; split <;> solve_by_elim
    simpa only [R,m,M,J,C,he] using hWeak₀ s hs' ψ hψ hψs h
  have hW := weak_adjoint_time_derivative Γ S isOpen_Ioo m d R ψ hψ hψs hm hd' hmd _ hb hEq t htt
  let c := ∫ z, ψ z*inner ℝ (meanForce μ F r x) h ∂Γ
  have hI₂ : Integrable (fun z => ψ z*inner ℝ (meanForce μ F r x) h) Γ :=
    (hψ.continuous.mul continuous_const).integrable_of_hasCompactSupport hψs.mul_right
  have hInt (s : ℝ) (hs : s ∈ Icc t₀ t₁) : Integrable
      (fun z => ψ z * inner ℝ (pairForce μ F r x (G s) (Φ s z)) h) Γ := by
    have hQ : Continuous (fun z => pairForce μ F r x (G s) (Φ s z)) := by
      apply continuous_iff_continuousAt.mpr
      intro z
      let q := fun w => (G s,Φ s w)
      have hq : Continuous q := continuous_const.prodMk (hΦC s hs).continuous
      have hh := ColdStartV13.ForceContinuity.pairForce_continuousAt μ hFL hr x (q z) (hg s hs)
      exact hh.comp hq.continuousAt
    exact (hψ.continuous.mul (hQ.inner continuous_const)).integrable_of_hasCompactSupport hψs.mul_right
  have hFc := hW.add (hasDerivAt_const t c)
  apply (hFc.congr_deriv (add_zero _)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds htt] with s hs
  have he : (∫ z, R s z ∂Γ) =
      (∫ z, ψ z*inner ℝ (pairForce μ F r x (G s) (Φ s z)) h ∂Γ)-c := by
    simp only [R,inner_sub_left,mul_sub,c,integral_sub (hInt s (Ioo_subset_Icc_self hs)) hI₂]
  change _ = (∫ z, R s z ∂Γ)+c
  rw [he,sub_add_cancel]

end Actual

end
end ColdStartV13.SignedAngularReferenceVariation

#print axioms ColdStartV13.SignedAngularReferenceVariation.reference_with_law

open Set MeasureTheory Filter
open scoped Topology
namespace ColdStartV13.SignedAngularCovariantAdjoint
noncomputable section
variable {W:Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W]

/-- The output field is Eulerian. Pull it back through a moving
observation chart using the exact inverse derivative at its image. -/
def pull (A:W≃ₜW) (V:W→W) (w:W):W:=fderiv ℝ A.symm (A w) (V (A w))

/-- The distributional material-force derivative can be read in *any*
smooth chart of the same observation law. This permits append-a-gain
arguments independently of which signed two-leg prefix constructed A. -/
theorem chart_transfer (Γ:Measure W) (A B:W≃ₜW)
    (hA:ContDiff ℝ 1 A) (hAi:ContDiff ℝ 1 A.symm)
    (hBi:ContDiff ℝ 1 B.symm)
    (hlaw:Measure.map A Γ=Measure.map B Γ)
    (F:W→ℝ) (V:W→W)
    (hF:∀ψ:W→ℝ,ContDiff ℝ 1 ψ→HasCompactSupport ψ→
      (∫w,ψ w*F (A w) ∂Γ)=∫w,fderiv ℝ ψ w (pull A V w) ∂Γ)
    (φ:W→ℝ) (hφ:ContDiff ℝ 1 φ) (hφs:HasCompactSupport φ) :
      (∫w,φ w*F (B w) ∂Γ)=∫w,fderiv ℝ φ w (pull B V w) ∂Γ:=by
  let T := A.trans B.symm
  have hT:ContDiff ℝ 1 T:=hBi.comp hA
  have hBP(w:W): B (T w)=A w:=B.apply_symm_apply _
  have hmp:MeasurePreserving T Γ Γ:=by
    refine ⟨T.continuous.measurable,?_⟩
    change Measure.map (B.symm ∘ A) Γ=Γ
    rw [←Measure.map_map B.symm.continuous.measurable A.continuous.measurable,hlaw,
      Measure.map_map B.symm.continuous.measurable B.continuous.measurable]
    rw [show (B.symm ∘ B)=id from funext B.symm_apply_apply,Measure.map_id]
  let ψ:=φ ∘ T
  have hψ:ContDiff ℝ 1 ψ:=hφ.comp hT
  have hψs:HasCompactSupport ψ:=by
    apply HasCompactSupport.intro (hφs.image T.symm.continuous)
    intro w hw
    apply image_eq_zero_of_notMem_tsupport
    intro h
    apply hw
    refine ⟨T w,?_,T.symm_apply_apply w⟩
    have hs:tsupport ψ ⊆ T ⁻¹' tsupport φ:= closure_minimal
      (fun y hy=>subset_closure (show T y ∈ Function.support φ from hy))
      (isClosed_closure.preimage T.continuous)
    exact hs h
  have h:=hF ψ hψ hψs
  have hinv (w:W):
      (fderiv ℝ A (A.symm (A w))).comp (fderiv ℝ A.symm (A w))=ContinuousLinearMap.id ℝ W := by
    have he := (((hA.differentiable one_ne_zero (A.symm (A w))).hasFDerivAt).comp
      (A w) ((hAi.differentiable one_ne_zero (A w)).hasFDerivAt)).fderiv
    rw [show ((A : W→W) ∘ A.symm)=id from funext A.apply_symm_apply,fderiv_id] at he
    exact he.symm
  have hDD (w:W): fderiv ℝ T w (pull A V w)=pull B V (T w):=by
    rw [show fderiv ℝ T w=(fderiv ℝ B.symm (A w)).comp (fderiv ℝ A w) from
      (((hBi.differentiable one_ne_zero (A w)).hasFDerivAt).comp w
        ((hA.differentiable one_ne_zero w).hasFDerivAt)).fderiv]
    have hh:=hinv w
    rw [A.symm_apply_apply] at hh
    simp only [pull,hBP,ContinuousLinearMap.comp_apply]
    exact congrArg (fderiv ℝ B.symm (A w)) (congrArg (fun L:W→L[ℝ]W=>L (V (A w))) hh)
  have hD (w:W):fderiv ℝ ψ w (pull A V w)=fderiv ℝ φ (T w) (pull B V (T w)):=by
    dsimp only [ψ]
    rw [(((hφ.differentiable one_ne_zero (T w)).hasFDerivAt).comp w
      ((hT.differentiable one_ne_zero w).hasFDerivAt)).fderiv,ContinuousLinearMap.comp_apply,hDD]
  have hE: (fun w=>ψ w*F (A w))=(fun w=>φ (T w)*F (B (T w))):=funext fun w=>by simp only [ψ,Function.comp_apply,hBP]
  rw [hE,show (fun w=>fderiv ℝ ψ w (pull A V w))=(fun w=>fderiv ℝ φ (T w) (pull B V (T w))) from funext hD,
    hmp.integral_comp T.toMeasurableEquiv.measurableEmbedding (fun w=>φ w*F (B w)),
    hmp.integral_comp T.toMeasurableEquiv.measurableEmbedding (fun w=>fderiv ℝ φ w (pull B V w))] at h
  exact h
end
end ColdStartV13.SignedAngularCovariantAdjoint
#print axioms ColdStartV13.SignedAngularCovariantAdjoint.chart_transfer

open Set Filter
open scoped Topology
namespace ColdStartV13.SignedAngularMaterialChain
noncomputable section
variable {G X W E:Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At a gain prefix the chart derivative splits exactly into the
Eulerian material derivative and the calibrated input correction.
The latter carries only the genuine spatial force Jacobian. -/
theorem material_chain (F:G×(X×W)→E) (g:ℝ→G) (Ψ:ℝ→X×W→X×W) (Q:ℝ→X×W→E)
    (s:ℝ) (p:X×W) (h:G) (vp v₀:W)
    (hg:HasDerivAt g h s) (hp:HasDerivAt (fun t=>Ψ t p) (0,vp) s)
    (hF:DifferentiableAt ℝ F (g s,Ψ s p))
    (hPD:DifferentiableAt ℝ (Ψ s) p)
    (hI:(fderiv ℝ (Ψ s) p).IsInvertible)
    (hQ:(fun t=>Q t p)=ᶠ[𝓝 s] (fun t=>F (g t,Ψ t p)))
    (hQsp:Q s=ᶠ[𝓝 p] (fun w=>F (g s,Ψ s w))) :
    let B := fderiv ℝ (Q s) p
    let J := (fderiv ℝ (Ψ s) p).inverse
    let Xmat := fderiv ℝ F (g s,Ψ s p) (h,(0,v₀))
    HasDerivAt (fun t=>Q t p) (Xmat+B (J (0,vp-v₀))) s := by
  intro B J Xmat
  let L:=fderiv ℝ F (g s,Ψ s p)
  have hb:B=L.comp ((ContinuousLinearMap.inr ℝ G (X×W)).comp (fderiv ℝ (Ψ s) p)):= by
    change fderiv ℝ (Q s) p=_
    rw [hQsp.fderiv_eq]
    exact (hF.hasFDerivAt.comp p ((hasFDerivAt_prodMk_right (g s) (Ψ s p)).comp p hPD.hasFDerivAt)).fderiv
  have hd:HasDerivAt (fun t=>F (g t,Ψ t p)) (L (h,(0,vp))) s :=
    hF.hasFDerivAt.comp_hasDerivAt s (hg.prodMk hp)
  apply (hd.congr_of_eventuallyEq hQ).congr_deriv
  rw [hb]
  change L (h,(0,vp)) = L (h,(0,v₀))+L (0,(fderiv ℝ (Ψ s) p) (J (0,vp-v₀)))
  rw [hI.self_apply_inverse,←map_add]
  exact congrArg L (by simp)

end
end ColdStartV13.SignedAngularMaterialChain
#print axioms ColdStartV13.SignedAngularMaterialChain.material_chain

open Set Filter
open scoped Topology
open ColdStartV13.GainPath
namespace ColdStartV13.SignedAngularPrescribedGain
noncomputable section
/-- Smooth from-zero path through an arbitrary signed gain with
exact, independently chosen tangent (including a zero gain or tangent). -/
theorem path_through (g h:Gain) (hg:g∈disk) :
    ∃ e:ℝ,0<e ∧ ∃ G:ℝ→Gain,ContDiff ℝ 1 G ∧
      (∀ s∈Icc (-e) e,G s∈disk) ∧ G (-e)=0 ∧ G 0=g ∧ deriv G 0=h := by
  let f:=fun s:ℝ=>g+s•h
  have hc:Continuous f:=continuous_const.add (continuous_id.smul continuous_const)
  have h₀:f 0=g:=by simp [f]
  have he : f ⁻¹' disk ∈ 𝓝 (0:ℝ) := hc.continuousAt (by rw [h₀]; exact disk_open.mem_nhds hg)
  obtain ⟨d,hd,hb⟩:=Metric.mem_nhds_iff.mp he
  let e:=d/2
  have he:0<e:=by dsimp [e]; linarith
  let k:=fun s:ℝ=>1-(s/e)^2
  let G:=fun s:ℝ=>k s • f s
  have hkc:ContDiff ℝ 1 k:=by dsimp only [k]; fun_prop
  have hfc:ContDiff ℝ 1 f:=contDiff_const.add (contDiff_id.smul contDiff_const)
  refine ⟨e,he,G,hkc.smul hfc,?_,?_,?_,?_⟩
  · intro s hs
    have hsa:|s|≤e:=abs_le.mpr hs
    have hs':s∈Metric.ball (0:ℝ) d:=by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero]
      exact hsa.trans_lt (by dsimp [e]; linarith)
    have hh:f s∈disk:=hb hs'
    have hkk:0≤k s ∧ k s≤1:=by
      have hq:|s/e|≤1:=by rw [abs_div,abs_of_pos he,div_le_iff₀ he,one_mul]; exact hsa
      have hq':(s/e)^2≤1:=by simpa only [sq_abs] using pow_le_one₀ (abs_nonneg _) hq (n:=2)
      dsimp [k]
      exact ⟨sub_nonneg.mpr hq',sub_le_self _ (sq_nonneg _)⟩
    change (G s).1^2+(G s).2^2<1
    change (f s).1^2+(f s).2^2<1 at hh
    have hks:(k s)^2 ≤ 1:=pow_le_one₀ hkk.1 hkk.2
    calc
      _ = (k s)^2 * ((f s).1^2+(f s).2^2) := by change (k s*(f s).1)^2+(k s*(f s).2)^2=_;ring
      _ ≤ 1*((f s).1^2+(f s).2^2) :=mul_le_mul_of_nonneg_right hks (by positivity)
      _ < 1 := by simpa only [one_mul] using hh
  · have h : (-e)/e = -1:=by rw [neg_div,div_self he.ne']
    simp [G,k,h]
  · simp [G,k,h₀]
  · have hdF:HasDerivAt f h 0:=by
      have hj (a b:ℝ):HasDerivAt (fun s:ℝ=>a+s*b) b 0 := by
        simpa only [id_eq,one_mul] using ((hasDerivAt_id (0:ℝ)).mul_const b).const_add a
      have hjp:= (hj g.1 h.1).prodMk (hj g.2 h.2)
      convert hjp using 1
    have hdK:HasDerivAt k 0 0:=by
      have h':=((hasDerivAt_id (0:ℝ)).div_const e).pow 2
      have hh:=h'.const_sub (1:ℝ)
      simpa only [k,Pi.pow_apply,id_eq,zero_div,Nat.reduceSub,pow_one,mul_zero,zero_mul,neg_zero,sub_zero] using hh
    have heq:k 0=1:=by simp [k]
    have hh : HasDerivAt G (k 0 • h + (0:ℝ) • f 0) 0:=hdK.smul hdF
    simpa only [heq,one_smul,zero_smul,add_zero] using hh.deriv
end
end ColdStartV13.SignedAngularPrescribedGain
#print axioms ColdStartV13.SignedAngularPrescribedGain.path_through

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology
open ColdStartV13.SignedAngularWeakJets
namespace ColdStartV13.SignedAngularMaterialIntegral
noncomputable section
variable {W T E:Type*} [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Compact-test differentiation along a smooth reference chart. The
derivative under the integral has the Eulerian material velocity,
not the derivative of the chart transition to the actual prefix. -/
theorem compact_material (Γ:Measure W) [IsFiniteMeasure Γ]
    {I:Set ℝ} (hI:IsOpen I) (A:ℝ×W→T) (U:T→E) (V:ℝ×W→T)
    (hA:ContinuousOn A (I ×ˢ univ))
    (hV:ContinuousOn V (I ×ˢ univ))
    (hU:∀q:ℝ×W,q.1∈I→ContDiffAt ℝ 1 U (A q))
    (hAD:∀u∈I,∀w,HasDerivAt (fun t=>A (t,w)) (V (u,w)) u)
    (ψ:W→ℝ) (hψ:Continuous ψ) (hψs:HasCompactSupport ψ) (v:E)
    (u:ℝ) (hu:u∈I) :
    HasDerivAt (fun s=>∫w,ψ w*inner ℝ (U (A (s,w))) v ∂Γ)
      (∫w,ψ w*inner ℝ (fderiv ℝ U (A (u,w)) (V (u,w))) v ∂Γ) u := by
  let F:=fun q:ℝ×W=>ψ q.2*inner ℝ (U (A q)) v
  let D:=fun q:ℝ×W=>ψ q.2*inner ℝ (fderiv ℝ U (A q) (V q)) v
  have hUC:ContinuousOn U (A '' (I ×ˢ univ)):=fun p ⟨q,hq,he⟩=>
    he ▸ (hU q hq.1).continuousAt.continuousWithinAt
  have hDC:ContinuousOn (fderiv ℝ U) (A '' (I ×ˢ univ)):=fun p ⟨q,hq,he⟩=>
    he ▸ ((hU q hq.1).fderiv_right (m:=0) (by norm_num)).continuousAt.continuousWithinAt
  have hF:ContinuousOn F (I ×ˢ univ):=
    (hψ.comp continuous_snd).continuousOn.mul ((hUC.comp hA (mapsTo_image _ _)).inner continuousOn_const)
  have hD:ContinuousOn D (I ×ˢ univ):=
    (hψ.comp continuous_snd).continuousOn.mul (((hDC.comp hA (mapsTo_image _ _)).clm_apply hV).inner continuousOn_const)
  apply integral_deriv_local hI Γ F D hF hD (tsupport ψ) hψs
  · intro t _ w hw; simp only [F,image_eq_zero_of_notMem_tsupport hw,zero_mul]
  · intro t _ w hw; simp only [D,image_eq_zero_of_notMem_tsupport hw,zero_mul]
  · intro t ht w
    let L:E→L[ℝ]ℝ:=innerSL ℝ v
    have h₁:=((hU (t,w) ht).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t (hAD t ht w)
    have h₂:=L.hasFDerivAt.comp_hasDerivAt t h₁
    simpa only [F,D,L,Function.comp_def,innerSL_apply_apply,real_inner_comm] using h₂.const_mul (ψ w)
  · exact hu
end
end ColdStartV13.SignedAngularMaterialIntegral
#print axioms ColdStartV13.SignedAngularMaterialIntegral.compact_material

