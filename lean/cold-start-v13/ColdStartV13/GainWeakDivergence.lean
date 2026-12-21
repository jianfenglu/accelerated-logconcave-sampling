import ColdStartV13.GainCenterWeak
import ColdStartV13.GainFlowInverseDerivative
import ColdStartV13.GainBackward

/-!
# First weak Gaussian-divergence identity of the gain variation

The compact test is pulled through the genuine C¹ inverse of the gain
endpoint map. This is the Gaussian adjoint identity for M = −J D_x Y,
against arbitrary compactly supported C¹ tests of the Gaussian input.
-/

open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter
open scoped NNReal Topology

namespace ColdStartV13.GainWeakDivergence

noncomputable section

section Generic

variable {X W : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [CompleteSpace W]
  [MeasurableSpace W] [BorelSpace W]

private local instance : NormedSpace ℝ ℝ := NormedField.toNormedSpace

omit [MeasurableSpace W] [BorelSpace W] in
/-- A differentiable bi-Lipschitz spatial equivalence with C¹ forward
map has a C¹ inverse. -/
theorem equiv_symm_contDiff (Φ : W ≃ W) (hΦ : ContDiff ℝ 1 Φ) {K : ℝ≥0}
    (hL : LipschitzWith K Φ.symm) : ContDiff ℝ 1 Φ.symm := by
  let e := fun _ : ℝ => Φ
  have hE : ContDiffOn ℝ 1 (fun p : ℝ×W => e p.1 p.2) (Set.univ ×ˢ Set.univ) :=
    (hΦ.comp contDiff_snd).contDiffOn
  have hJ (t : ℝ) (_ : t ∈ (Set.univ : Set ℝ)) (x : W) :
      ∃ J : W→L[ℝ]W, HasFDerivAt (e t) J x ∧ Function.Injective J := by
    have h := (hΦ.differentiable (by norm_num) x).hasFDerivAt
    exact ⟨_,h,(ColdStartV13.GainFlowInverseDerivative.derivative_bijective_of_lipschitz_symm Φ hL h).1⟩
  have hI := ColdStartV13.GainBackward.inverse_family_contDiffOn Set.univ isOpen_univ e hE hJ
  exact contDiffOn_univ.mp (hI.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (show MapsTo (fun y : W => ((0:ℝ),y)) Set.univ (Set.univ ×ˢ Set.univ) from fun _ _ => ⟨trivial,trivial⟩))

omit [FiniteDimensional ℝ W] [CompleteSpace W] in
/-- Transfer the compact weak center pairing to an arbitrary compact
test of the initial variable. M is the negative inverse-spatial
derivative times the external-center derivative. -/
theorem weak_divergence_of_center_pairing (Γ : Measure W) (Y : X×W→W) (x : X)
    (Φ : W ≃ W) (hΦ : ContDiff ℝ 1 Φ)
    (hΦ₀ : ∀ z, Φ z = Y (x,z)) (hΦI : ContDiff ℝ 1 Φ.symm)
    (hY : ContDiff ℝ 1 Y) (S : W→X) (hS : Continuous S)
    (hPair : ∀ h : X, ∀ φ : W→ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∫ z, fderiv ℝ (fun u => φ (Y (u,z))) x h ∂Γ) =
        ∫ z, φ z*inner ℝ (S z) h ∂Measure.map Φ Γ) :
    let M := fun z => -((fderiv ℝ Φ.symm (Φ z)).comp (fderiv ℝ (fun u => Y (u,z)) x))
    ∀ ψ : W→ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → ∀ h : X,
      (∫ z, ψ z*inner ℝ (-S (Φ z)) h ∂Γ) =
        ∫ z, fderiv ℝ ψ z (M z h) ∂Γ := by
  intro M ψ hψ hψs h
  let φ := ψ ∘ Φ.symm
  have hφ : ContDiff ℝ 1 φ := hψ.comp hΦI
  have hφs : HasCompactSupport φ := by
    apply HasCompactSupport.intro (hψs.image hΦ.continuous)
    intro z hz
    change ψ (Φ.symm z) = 0
    apply image_eq_zero_of_notMem_tsupport
    intro hz'
    exact hz ⟨Φ.symm z,hz',Φ.apply_symm_apply z⟩
  have hPair' := hPair h φ hφ hφs
  have hφS : Continuous (fun z => φ z*inner ℝ (S z) h) :=
    hφ.continuous.mul ((continuous_id.inner continuous_const).comp hS)
  rw [integral_map hΦ.continuous.measurable.aemeasurable hφS.stronglyMeasurable.aestronglyMeasurable] at hPair'
  have h₁ (z : W) : φ (Φ z) = ψ z := by simp [φ]
  simp only [h₁] at hPair'
  have h₂ (z : W) : fderiv ℝ ψ z (M z h) = -fderiv ℝ (fun u => φ (Y (u,z))) x h := by
    let U := fun u : X => Y (u,z)
    let C := fderiv ℝ U x
    let J := fderiv ℝ Φ.symm (Φ z)
    have hU : ContDiff ℝ 1 U := hY.comp (contDiff_id.prodMk contDiff_const)
    have hC : HasFDerivAt U C x := (hU.differentiable (by norm_num) x).hasFDerivAt
    have hJ : HasFDerivAt Φ.symm J (U x) := by
      rw [show U x = Φ z from (hΦ₀ z).symm]
      exact (hΦI.differentiable (by norm_num) _).hasFDerivAt
    have hZ : Φ.symm (U x) = z := by rw [show U x = Φ z from (hΦ₀ z).symm]; exact Φ.symm_apply_apply z
    have hψ' : HasFDerivAt ψ (fderiv ℝ ψ z) (Φ.symm (U x)) := by
      rw [hZ]
      exact (hψ.differentiable (by norm_num) _).hasFDerivAt
    have H := (hψ'.comp x (hJ.comp x hC)).fderiv
    change fderiv ℝ (fun u => φ (Y (u,z))) x = _ at H
    rw [H]
    change fderiv ℝ ψ z (-(J (C h))) = -(fderiv ℝ ψ z (J (C h)))
    exact map_neg _ _
  simp only [h₂,integral_neg,inner_neg_left,mul_neg]
  rw [hPair']

end Generic

section Actual

open ColdStartV13.GaussianObservation ColdStartV13.GaussianObservationTwo
open ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
open ColdStartV13.GainPath ColdStartV13.GainFlow ColdStartV13.GainGlobal
open ColdStartV13.GainFieldLipschitz ColdStartV13.CurvatureBridge ColdStartV13.GainCenterField
open ColdStartV13.GainCenterWeak ColdStartV13.ForceMixing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

set_option maxHeartbeats 800000 in
/-- The first Gaussian-divergence identity of v13 Eq. (variation), in
weak adjoint form against every compactly supported C¹ Gaussian-input
test. The inverse-spatial and external-center derivatives are those of
one and the same actual gain flow from zero. -/
theorem v13_gain_weak_gaussian_divergence {U : E → ℝ} {κ a r : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (G : ℝ→Gain) (hG : ContDiff ℝ 1 G)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hg : ∀ t ∈ Icc t₀ t₁, G t ∈ disk) (hzero : G t₀ = 0) :
    let F := scaledPotential U a
    let μ := gibbs F
    let Γ := (stdGaussian E).prod (stdGaussian E)
    ∃ Y : State E → ℝ → E×E,
      (∀ p, Y p t₀ = p.2 ∧ ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt (Y p)
        (actualVelocity μ F r p.1 G t (Y p t)) (Icc t₀ t₁) t) ∧
      ∀ t ∈ Icc t₀ t₁, ∀ x : E, ∃ Φ : (E×E) ≃ (E×E),
        (∀ z, Φ z = Y (x,z) t) ∧
        let M := fun z => -((fderiv ℝ Φ.symm (Φ z)).comp (fderiv ℝ (fun u => Y (u,z) t) x))
        ∀ ψ : E×E→ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → ∀ h : E,
          (∫ z, ψ z * inner ℝ (pairForce μ F r x (G t) (Φ z) - meanForce μ F r x) h ∂Γ) =
            ∫ z, fderiv ℝ ψ z (M z h) ∂Γ := by
  intro F μ Γ
  obtain ⟨Y,hY,hYC,hPush,hPair⟩ :=
    v13_gain_weak_center_pairing hk ha hr hr1 hU hsc hLip x₀ hmode G hG ht hg hzero
  have hk' : 0 < κ := zero_lt_one.trans_le hk
  have hZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr hk') hsc hU.continuous x₀ hmode)
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  let a₀ : ℝ≥0 := ⟨a,ha.le⟩
  have hFL : LipschitzWith a₀ (gradient F) :=
    lipschitz_scaled_gradient (hU.differentiable (by norm_num)) hLip a₀
  have hDg : Continuous (deriv G) := by
    have h := (contDiff_one_iff_fderiv.mp hG).2
    simpa only [fderiv_apply_one_eq_deriv] using h.clm_apply (continuous_const (y:=(1:ℝ)))
  have hne : (Icc t₀ t₁).Nonempty := ⟨t₀,left_mem_Icc.mpr ht.le⟩
  obtain ⟨td,_,hd⟩ := isCompact_Icc.exists_isMaxOn hne hDg.nnnorm.continuousOn
  let K : ℝ≥0 := 2*‖r‖₊^2*a₀*‖deriv G td‖₊
  have hL (x : E) (t : ℝ) (ht' : t ∈ Icc t₀ t₁) :
      LipschitzWith K (actualVelocity μ F r x G t) :=
    (v13_gainField_space_uniform hk ha hr hr1 hU hsc hLip x₀ hmode x (hg t ht')
      (deriv G t)).weaken (mul_le_mul_of_nonneg_left (hd ht') zero_le)
  refine ⟨Y,hY,fun t htt x => ?_⟩
  have hΦexist : ∃ Φ : (E×E) ≃ (E×E), ∃ L : ℝ≥0, LipschitzWith L Φ.symm ∧
      ∀ z, Φ z = Y (x,z) t := by
    by_cases he : t = t₀
    · subst t
      exact ⟨Equiv.refl _,1,LipschitzWith.id,fun z => ((hY (x,z)).1).symm⟩
    · have ht' : t₀ < t := lt_of_le_of_ne htt.1 (Ne.symm he)
      have hsub : Icc t₀ t ⊆ Icc t₀ t₁ := Icc_subset_Icc_right htt.2
      obtain ⟨L,Φ,_,hΦI,hpath⟩ := v13_gain_compact_flow hk ha hr hr1 hU hsc hLip x₀ hmode x G hG ht'
        (fun s hs => hg s (hsub hs))
      refine ⟨Φ,L,hΦI,fun z => ?_⟩
      obtain ⟨Z,hZ₀,hZt,hZh⟩ := hpath z
      have hEq : EqOn Z (Y (x,z)) (Icc t₀ t) :=
        ODE_solution_unique_of_mem_Icc_right (s:=fun _ => Set.univ)
          (fun s hs => (hL x s (hsub (Ico_subset_Icc_self hs))).lipschitzOnWith)
          (fun s hs => (hZh s hs).continuousWithinAt)
          (fun s hs => (hZh s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
          (fun _ _ => Set.mem_univ _)
          (fun s hs => (((hY (x,z)).2 s (hsub hs)).mono hsub).continuousWithinAt)
          (fun s hs => ((hY (x,z)).2 s (hsub (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin
            (Filter.mem_of_superset (Icc_mem_nhdsGE_of_mem hs) hsub))
          (fun _ _ => Set.mem_univ _) (hZ₀.trans (hY (x,z)).1.symm)
      exact hZt.symm.trans (hEq (right_mem_Icc.mpr htt.1))
  obtain ⟨Φ,L,hΦL,hΦ₀⟩ := hΦexist
  have hΦ : ContDiff ℝ 1 Φ := by
    rw [show (Φ : E×E→E×E) = fun z => Y (x,z) t from funext hΦ₀]
    exact (hYC t htt).comp (contDiff_const.prodMk contDiff_id)
  have hΦI := equiv_symm_contDiff Φ hΦ hΦL
  let S := fun z => meanForce μ F r x-pairForce μ F r x (G t) z
  have hS : Continuous S := by
    apply continuous_iff_continuousAt.mpr
    intro z
    let j : E×E → Gain×(E×E) := fun w => (G t,w)
    have hj : ContinuousAt j z := (continuous_const.prodMk continuous_id).continuousAt
    have hq : ContinuousAt (fun w : Gain×(E×E) => pairForce μ F r x w.1 w.2) (j z) :=
      ColdStartV13.ForceContinuity.pairForce_continuousAt μ hFL hr x (G t,z) (hg t htt)
    exact continuousAt_const.sub (hq.comp hj)
  have hm : Measure.map Φ Γ = (pairObservationJoint μ x r (G t).1 (G t).2).fst := by
    rw [show (Φ : E×E→E×E) = fun z => Y (x,z) t from funext hΦ₀]
    exact hPush x t htt
  refine ⟨Φ,hΦ₀,?_⟩
  have hP (h : E) (φ : E×E→ℝ) (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ) :
      (∫ z, fderiv ℝ (fun y => φ (Y (y,z) t)) x h ∂Γ) =
        ∫ z, φ z * inner ℝ (S z) h ∂Measure.map Φ Γ := by
    rw [hm]
    exact hPair t htt x h φ hφ hφs
  have h := weak_divergence_of_center_pairing Γ (fun p => Y p t) x Φ hΦ hΦ₀ hΦI (hYC t htt) S hS hP
  simpa only [S,neg_sub] using h

end Actual

end
end ColdStartV13.GainWeakDivergence
