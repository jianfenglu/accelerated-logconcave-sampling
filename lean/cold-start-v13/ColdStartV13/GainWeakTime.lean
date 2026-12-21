import ColdStartV13.GainWeakDivergence
import ColdStartV13.GainCenterVariation

/-! Weak time differentiation of the Gaussian-adjoint gain identity. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter
open scoped NNReal Topology

namespace ColdStartV13.GainWeakTime

noncomputable section

section Generic

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W]
  [BorelSpace W] [FiniteDimensional ℝ W]

private local instance : NormedSpace ℝ ℝ := NormedField.toNormedSpace
private local instance : NormedAddCommGroup (W→L[ℝ]ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (W→L[ℝ]ℝ) := ContinuousLinearMap.toNormedSpace

omit [FiniteDimensional ℝ W] in
/-- A compactly supported C¹ test permits differentiation of its weak
adjoint identity once the velocity has a pointwise time derivative
bounded on the test support. -/
theorem weak_adjoint_time_derivative (Γ : Measure W) [IsFiniteMeasure Γ]
    (S : Set ℝ) (hS : IsOpen S) (M D : ℝ→W→W) (R : ℝ→W→ℝ)
    (ψ : W→ℝ) (hψ : ContDiff ℝ 1 ψ) (hψs : HasCompactSupport ψ)
    (hM : ∀ s ∈ S, Continuous (M s)) (hD : ∀ s ∈ S, Continuous (D s))
    (hMd : ∀ s ∈ S, ∀ z, HasDerivAt (fun t => M t z) (D s z) s)
    (K : ℝ) (hK : ∀ s ∈ S, ∀ z, ‖D s z‖ ≤ K)
    (hEq : ∀ s ∈ S, (∫ z, R s z ∂Γ) = ∫ z, fderiv ℝ ψ z (M s z) ∂Γ)
    (s : ℝ) (hs : s ∈ S) :
    HasDerivAt (fun t => ∫ z, R t z ∂Γ) (∫ z, fderiv ℝ ψ z (D s z) ∂Γ) s := by
  let f := fun t z => fderiv ℝ ψ z (M t z)
  let f' := fun t z => fderiv ℝ ψ z (D t z)
  have hψD : Continuous (fderiv ℝ ψ) := (contDiff_one_iff_fderiv.mp hψ).2
  have hψDs : HasCompactSupport (fderiv ℝ ψ) := HasCompactSupport.fderiv ℝ hψs
  obtain ⟨C,hC⟩ := hψD.norm.bddAbove_range_of_hasCompactSupport hψDs.norm
  have hC₀ : 0 ≤ C := (norm_nonneg (fderiv ℝ ψ (0:W))).trans (hC (mem_range_self _))
  have hfC (t : ℝ) (ht : t ∈ S) : Continuous (f t) := hψD.clm_apply (hM t ht)
  have hfM : ∀ᶠ t in 𝓝 s, AEStronglyMeasurable (f t) Γ := by
    filter_upwards [hS.mem_nhds hs] with t ht
    exact (hfC t ht).stronglyMeasurable.aestronglyMeasurable
  have hfS : HasCompactSupport (f s) := HasCompactSupport.intro hψs (fun z hz => by
    simp only [f,fderiv_of_notMem_tsupport ℝ hz,zero_apply])
  have hfI : Integrable (f s) Γ := (hfC s hs).integrable_of_hasCompactSupport hfS
  have hfM' : AEStronglyMeasurable (f' s) Γ :=
    (hψD.clm_apply (hD s hs)).stronglyMeasurable.aestronglyMeasurable
  have hfBound (z : W) (t : ℝ) (ht : t ∈ S) : ‖f' t z‖ ≤ C*K :=
    ((fderiv ℝ ψ z).le_opNorm (D t z)).trans
      (mul_le_mul (hC (mem_range_self z)) (hK t ht z) (norm_nonneg _) hC₀)
  have hfDer (z : W) (t : ℝ) (ht : t ∈ S) :
      HasDerivAt (fun u => f u z) (f' t z) t :=
    (fderiv ℝ ψ z).hasFDerivAt.comp_hasDerivAt t (hMd t ht z)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=Γ) (F:=f) (F':=f')
    (bound:=fun _ => C*K) (hS.mem_nhds hs) hfM hfI hfM'
    (Eventually.of_forall hfBound) (integrable_const _) (Eventually.of_forall hfDer)).2
  apply h.congr_of_eventuallyEq
  filter_upwards [hS.mem_nhds hs] with t ht
  exact hEq t ht

end Generic
section Reverse

open private ColdStartV13.GainGlobal.reverseTime
  ColdStartV13.GainGlobal.reverseTime_mem ColdStartV13.GainGlobal.reverse_trajectory
  ColdStartV13.GainGlobal.trajectories_gronwall
  from ColdStartV13.GainGlobal

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Backward Grönwall under a uniform forward spatial Lipschitz bound. -/
theorem trajectories_backward_dist {a b : ℝ} {f : ℝ → W → W} {K : ℝ≥0}
    (hab : a ≤ b) (hL : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    {α β : ℝ → W}
    (hα : ∀ t ∈ Icc a b, HasDerivWithinAt α (f t (α t)) (Icc a b) t)
    (hβ : ∀ t ∈ Icc a b, HasDerivWithinAt β (f t (β t)) (Icc a b) t) :
    dist (α a) (β a) ≤ dist (α b) (β b) * Real.exp (K*(b-a)) := by
  let rev := ColdStartV13.GainGlobal.reverseTime a b
  let F : ℝ→W→W := fun t z => -f (rev t) z
  have hLF (t : ℝ) (ht : t ∈ Icc a b) : LipschitzWith K (F t) := by
    intro p q
    change edist (-f (rev t) p) (-f (rev t) q) ≤ _
    rw [edist_neg_neg]
    exact hL _ (ColdStartV13.GainGlobal.reverseTime_mem ht) p q
  have ha' : rev a = b := by dsimp [rev,ColdStartV13.GainGlobal.reverseTime]; ring
  have hb' : rev b = a := by dsimp [rev,ColdStartV13.GainGlobal.reverseTime]; ring
  have hh := ColdStartV13.GainGlobal.trajectories_gronwall hLF
    (ColdStartV13.GainGlobal.reverse_trajectory f α hα)
    (ColdStartV13.GainGlobal.reverse_trajectory f β hβ) b (right_mem_Icc.mpr hab)
  change dist (α (rev b)) (β (rev b)) ≤
    dist (α (rev a)) (β (rev a)) * Real.exp (K*(b-a)) at hh
  rwa [ha',hb'] at hh

end Reverse

section Agreement

open private ColdStartV13.GainGlobal.trajectories_eq from ColdStartV13.GainGlobal

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Uniqueness of actual paths is enough to identify different verified
constructions of the same family on a compact interval. -/
theorem forward_paths_agree {a b : ℝ} {K : ℝ≥0} (f : ℝ→W→W)
    (hf : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    (Y Z : W→ℝ→W) (h₀ : ∀ z, Y z a = z ∧ Z z a = z)
    (hY : ∀ z t, t∈Icc a b → HasDerivWithinAt (Y z) (f t (Y z t)) (Icc a b) t)
    (hZ : ∀ z t, t∈Icc a b → HasDerivWithinAt (Z z) (f t (Z z t)) (Icc a b) t)
    (z : W) : EqOn (Y z) (Z z) (Icc a b) :=
  ColdStartV13.GainGlobal.trajectories_eq hf (hY z) (hZ z) ((h₀ z).1.trans (h₀ z).2.symm)

end Agreement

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
theorem v13_gain_weak_force_time_derivative {U : E → ℝ} {κ a r : ℝ}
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
  obtain ⟨_,Y₁,hY₁,hY₁C,_⟩ := v13_gain_from_zero_center_family hk ha hr hr1 hU hsc hLip x₀ hmode G hG ht hg hzero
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
  refine ⟨Φ,fun z => ⟨hΦinit z,hΦpath z⟩,fun t htt ψ hψ hψs h => ?_⟩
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
end ColdStartV13.GainWeakTime
