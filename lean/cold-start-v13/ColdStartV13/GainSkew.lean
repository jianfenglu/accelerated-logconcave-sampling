import ColdStartV13.GainWeakDivergence
import ColdStartV13.GaussianGibbsIBP
import ColdStartV13.Reuse.Samplinglib.IsotropicGaussianDensity
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Gaussian stationarity of the skew completion of weak gain divergence. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Set
open scoped ENNReal NNReal

namespace ColdStartV13.GainSkew

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private theorem stdGaussian_quadratic_gibbs :
    Integrable (fun z : E => Real.exp (-((1/2)*‖z‖^2))) (volume : Measure E) ∧
      stdGaussian E = GaussianGibbsIBP.gibbs (fun z : E => (1/2)*‖z‖^2) := by
  let c := ((Real.sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ E
  let w : E → ℝ := fun z => Real.exp (-((1/2)*‖z‖^2))
  let Z := ∫ z, w z ∂(volume : Measure E)
  have hc : 0 < c := by dsimp [c]; positivity
  have hStd : stdGaussian E =
      (volume : Measure E).withDensity (fun z => ENNReal.ofReal (c*w z)) := by
    have he (z : E) : -‖z‖^2/2 = -((1/2)*‖z‖^2) := by ring
    simpa only [Real.sqrt_one, one_smul, Measure.map_id', mul_one, he, c, w] using
      (Reuse.Samplinglib.IsotropicGaussianDensity.map_sqrt_smul_stdGaussian_eq_withDensity
        (E := E) 1 zero_lt_one)
  have hlin : (∫⁻ z, ENNReal.ofReal (c*w z) ∂(volume : Measure E)) = 1 := by
    have hh := measure_univ (μ:=stdGaussian E)
    rwa [hStd,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hh
  have hmeas : Measurable (fun z => ENNReal.ofReal (c*w z)) := by dsimp [w]; fun_prop
  have hcw : Integrable (fun z => c*w z) (volume : Measure E) := by
    have hh := integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable (hlin ▸ ENNReal.one_ne_top)
    refine hh.congr (Filter.Eventually.of_forall fun z => ?_)
    exact ENNReal.toReal_ofReal (mul_nonneg hc.le (Real.exp_nonneg _))
  have hw : Integrable w (volume : Measure E) := by
    refine (hcw.const_mul c⁻¹).congr (Filter.Eventually.of_forall fun z => ?_)
    simp [hc.ne']
  rw [← ofReal_integral_eq_lintegral_ofReal hcw
    (ae_of_all _ fun z => mul_nonneg hc.le (Real.exp_nonneg _)),integral_const_mul] at hlin
  have hZ : 0 < Z := integral_exp_pos hw
  have hcZ : c*Z = 1 := by
    change ENNReal.ofReal (c*Z) = 1 at hlin
    simpa only [ENNReal.toReal_ofReal (mul_nonneg hc.le hZ.le),ENNReal.toReal_one] using
      congrArg ENNReal.toReal hlin
  have hc' : c = 1/Z := (eq_div_iff hZ.ne').mpr hcZ
  refine ⟨hw,?_⟩
  rw [hStd]
  unfold GaussianGibbsIBP.gibbs Measure.tilted
  congr 1
  funext z
  change ENNReal.ofReal (c*w z) = ENNReal.ofReal (w z/Z)
  rw [hc']
  congr 1
  ring

/-- Directional Gaussian integration by parts for a compactly
supported continuously differentiable real test. -/
theorem gaussian_stein_compact (f : E → ℝ) (hf : ContDiff ℝ 1 f)
    (hfs : HasCompactSupport f) (v : E) :
    (∫ z, (fderiv ℝ f z) v ∂stdGaussian E) =
      ∫ z, inner ℝ z v * f z ∂stdGaussian E := by
  let W : E → ℝ := fun z => (1/2)*‖z‖^2
  have hW (z : E) : HasFDerivAt W (innerSL ℝ z) z := by
    have hh := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (1/2:ℝ)
    convert hh using 1
    ext u
    simp only [smul_apply,smul_eq_mul]
    ring
  obtain ⟨hZ,hμ⟩ : Integrable (fun z => Real.exp (-W z)) (volume : Measure E) ∧
      stdGaussian E = GaussianGibbsIBP.gibbs W := stdGaussian_quadratic_gibbs
  have hs : MemLp (fun z : E => fderiv ℝ W z v) 2 (stdGaussian E) := by
    have hS : (fun z : E => fderiv ℝ W z v) = fun z => inner ℝ v z := by
      funext z
      rw [(hW z).fderiv,innerSL_apply_apply,real_inner_comm]
    rw [hS]
    exact (IsGaussian.memLp_two_id (μ:=stdGaussian E)).const_inner v
  have hfi : MemLp f 2 (stdGaussian E) := hf.continuous.memLp_of_hasCompactSupport hfs
  have hd : Integrable (fun z : E => fderiv ℝ f z v) (stdGaussian E) :=
    Continuous.integrable_of_hasCompactSupport
      ((hf.fderiv_right (m:=0) (by norm_num)).continuous.clm_apply continuous_const)
      (hfs.fderiv_apply ℝ v)
  rw [hμ] at hs hfi hd ⊢
  have hh := GaussianGibbsIBP.integral_fderiv_eq_integral_score_mul W f v
    (fun z => (hW z).differentiableAt) (hf.differentiable one_ne_zero) hZ hs hfi hd
  exact hh.trans (integral_congr_ae (ae_of_all _ fun z => by
    change fderiv ℝ W z v * f z = inner ℝ z v * f z
    rw [(hW z).fderiv,innerSL_apply_apply]))

section Product

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [MeasurableSpace W] [BorelSpace W]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W] in
private theorem slice_left_compact {R : Type*} [Zero R] {f : W×E→R}
    (hf : HasCompactSupport f) (g : E) : HasCompactSupport (fun w => f (w,g)) := by
  refine HasCompactSupport.intro (hf.image continuous_fst) (fun w hw => ?_)
  apply image_eq_zero_of_notMem_tsupport
  exact fun h => hw ⟨(w,g),h,rfl⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W] in
private theorem slice_right_compact {R : Type*} [Zero R] {f : W×E→R}
    (hf : HasCompactSupport f) (w : W) : HasCompactSupport (fun g => f (w,g)) := by
  refine HasCompactSupport.intro (hf.image continuous_snd) (fun g hg => ?_)
  apply image_eq_zero_of_notMem_tsupport
  exact fun h => hg ⟨(w,g),h,rfl⟩

/-- Skew completion of a weak Gaussian divergence, with the same sign
as v13 Eq. (skew). No derivative of M is required for stationarity
against compactly supported C² tests. -/
theorem weak_skew_stationary (μ : Measure W) [IsFiniteMeasure μ]
    (M : W → E →L[ℝ] W) (S : W → E) (hM : Continuous M) (hS : Continuous S)
    (hδ : ∀ ψ : W→ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → ∀ v : E,
      (∫ w, ψ w * inner ℝ (S w) v ∂μ) = ∫ w, fderiv ℝ ψ w (M w v) ∂μ)
    (δ : ℝ) (φ : W×E → ℝ) (hφ : ContDiff ℝ 2 φ) (hφs : HasCompactSupport φ) :
    (∫ p, fderiv ℝ φ p (δ • (M p.1 p.2,-S p.1)) ∂(μ.prod (stdGaussian E))) = 0 := by
  classical
  let ν := stdGaussian E
  let b := stdOrthonormalBasis ℝ E
  let α (i : Fin (Module.finrank ℝ E)) (p : W×E) :=
    inner ℝ (b i) p.2 * fderiv ℝ φ p (M p.1 (b i),0)
  let β (i : Fin (Module.finrank ℝ E)) (p : W×E) :=
    fderiv ℝ φ p (0,b i) * inner ℝ (S p.1) (b i)
  let χ (i : Fin (Module.finrank ℝ E)) (p : W×E) :=
    fderiv ℝ (fderiv ℝ φ) p (M p.1 (b i),0) (0,b i)
  have h₁ : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (m:=1) (by norm_num)
  have h₂ : Continuous (fderiv ℝ (fderiv ℝ φ)) :=
    (h₁.fderiv_right (m:=0) (by norm_num)).continuous
  have hs₁ := hφs.fderiv ℝ
  have hs₂ := hs₁.fderiv ℝ
  have hα (i : Fin (Module.finrank ℝ E)) : Integrable (α i) (μ.prod ν) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (continuous_const.inner continuous_snd).mul
        (h₁.continuous.clm_apply (((hM.comp continuous_fst).clm_apply continuous_const).prodMk continuous_const))
    · exact HasCompactSupport.intro hs₁ (fun p hp => by simp [α,image_eq_zero_of_notMem_tsupport hp])
  have hβ (i : Fin (Module.finrank ℝ E)) : Integrable (β i) (μ.prod ν) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (h₁.continuous.clm_apply continuous_const).mul
        ((hS.comp continuous_fst).inner continuous_const)
    · exact HasCompactSupport.intro hs₁ (fun p hp => by simp [β,image_eq_zero_of_notMem_tsupport hp])
  have hχ (i : Fin (Module.finrank ℝ E)) : Integrable (χ i) (μ.prod ν) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (h₂.clm_apply (((hM.comp continuous_fst).clm_apply continuous_const).prodMk
        continuous_const)).clm_apply continuous_const
    · exact HasCompactSupport.intro hs₂ (fun p hp => by simp [χ,image_eq_zero_of_notMem_tsupport hp])
  have hαχ (i : Fin (Module.finrank ℝ E)) (w : W) :
      (∫ g, α i (w,g) ∂ν) = ∫ g, χ i (w,g) ∂ν := by
    let f := fun g : E => fderiv ℝ φ (w,g) (M w (b i),0)
    let c := fun g : E => (w,g)
    let L := ContinuousLinearMap.apply ℝ ℝ (M w (b i),(0:E))
    have hc : ContDiff ℝ 1 c := contDiff_const.prodMk contDiff_id
    have hf : ContDiff ℝ 1 f := L.contDiff.comp (h₁.comp hc)
    have hfs : HasCompactSupport f := slice_right_compact (hφs.fderiv_apply ℝ (M w (b i),0)) w
    have hd (g : E) : fderiv ℝ f g (b i) = χ i (w,g) := by
      have Hc : HasFDerivAt c (ContinuousLinearMap.inr ℝ W E) g := hasFDerivAt_prodMk_right w g
      have H := L.hasFDerivAt.comp g
        (((h₁.differentiable one_ne_zero (w,g)).hasFDerivAt).comp g Hc)
      change HasFDerivAt f _ g at H
      rw [H.fderiv]
      exact hφ.contDiffAt.isSymmSndFDerivAt (by norm_num) _ _
    have h := gaussian_stein_compact f hf hfs (b i)
    calc
      _ = ∫ g, inner ℝ g (b i) * f g ∂ν := integral_congr_ae (ae_of_all _ fun g => by
        change inner ℝ (b i) g * f g = inner ℝ g (b i) * f g
        rw [real_inner_comm (b i) g])
      _ = ∫ g, fderiv ℝ f g (b i) ∂ν := h.symm
      _ = _ := integral_congr_ae (ae_of_all _ hd)
  have hβχ (i : Fin (Module.finrank ℝ E)) (g : E) :
      (∫ w, β i (w,g) ∂μ) = ∫ w, χ i (w,g) ∂μ := by
    let f := fun w : W => fderiv ℝ φ (w,g) (0,b i)
    let c := fun w : W => (w,g)
    let L := ContinuousLinearMap.apply ℝ ℝ ((0:W),b i)
    have hc : ContDiff ℝ 1 c := contDiff_id.prodMk contDiff_const
    have hf : ContDiff ℝ 1 f := L.contDiff.comp (h₁.comp hc)
    have hfs : HasCompactSupport f := slice_left_compact (hφs.fderiv_apply ℝ (0,b i)) g
    have hd (w : W) : fderiv ℝ f w (M w (b i)) = χ i (w,g) := by
      have Hc : HasFDerivAt c (ContinuousLinearMap.inl ℝ W E) w := hasFDerivAt_prodMk_left w g
      have H := L.hasFDerivAt.comp w
        (((h₁.differentiable one_ne_zero (w,g)).hasFDerivAt).comp w Hc)
      change HasFDerivAt f _ w at H
      rw [H.fderiv]
      rfl
    have h := hδ f hf hfs (b i)
    simp_rw [hd] at h
    exact h
  have H (i : Fin (Module.finrank ℝ E)) :
      (∫ p, α i p ∂(μ.prod ν)) = ∫ p, β i p ∂(μ.prod ν) := by
    calc
      _ = ∫ w, ∫ g, α i (w,g) ∂ν ∂μ := integral_prod _ (hα i)
      _ = ∫ w, ∫ g, χ i (w,g) ∂ν ∂μ := integral_congr_ae (ae_of_all _ (hαχ i))
      _ = ∫ p, χ i p ∂(μ.prod ν) := (integral_prod _ (hχ i)).symm
      _ = ∫ g, ∫ w, χ i (w,g) ∂μ ∂ν := integral_prod_symm _ (hχ i)
      _ = ∫ g, ∫ w, β i (w,g) ∂μ ∂ν := integral_congr_ae (ae_of_all _ fun g => (hβχ i g).symm)
      _ = _ := (integral_prod_symm _ (hβ i)).symm
  have hB (v : E) : (∑ i, inner ℝ (b i) v • b i) = v := by
    simpa only [OrthonormalBasis.repr_apply_apply] using b.sum_repr v
  have hDec (p : W×E) :
      (fderiv ℝ φ p) (δ • (M p.1 p.2,-S p.1)) =
        δ * ((∑ i, α i p) - ∑ i, β i p) := by
    let A := ContinuousLinearMap.inl ℝ W E
    let B := ContinuousLinearMap.inr ℝ W E
    have hp : (M p.1 p.2,-S p.1) = A (M p.1 p.2) - B (S p.1) := by
      ext <;> simp [A,B]
    rw [hp,map_smul,map_sub,smul_eq_mul]
    congr 1
    have hA : fderiv ℝ φ p (A (M p.1 p.2)) = ∑ i, α i p := by
      conv_lhs => rw [← hB p.2, map_sum, map_sum, map_sum]
      simp only [map_smul,smul_eq_mul,A,α,ContinuousLinearMap.inl_apply]
    have hBB : fderiv ℝ φ p (B (S p.1)) = ∑ i, β i p := by
      conv_lhs => rw [← hB (S p.1), map_sum, map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [map_smul,smul_eq_mul,B,β,ContinuousLinearMap.inr_apply]
      rw [mul_comm,real_inner_comm]
    rw [hA,hBB]
  simp_rw [hDec]
  rw [integral_const_mul,integral_sub
    (integrable_finsetSum _ fun i _ => hα i) (integrable_finsetSum _ fun i _ => hβ i),
    integral_finsetSum _ (fun i _ => hα i),integral_finsetSum _ (fun i _ => hβ i)]
  simp_rw [H,sub_self,mul_zero]

end Product

section Actual

open ColdStartV13.GaussianObservation ColdStartV13.GaussianObservationTwo
open ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
open ColdStartV13.GainPath ColdStartV13.GainFlow ColdStartV13.GainGlobal
open ColdStartV13.GainFieldLipschitz ColdStartV13.CurvatureBridge ColdStartV13.GainCenterField
open ColdStartV13.GainCenterWeak ColdStartV13.ForceMixing
open ColdStartV13.GainWeakDivergence

set_option maxHeartbeats 800000 in
/-- The actual two-row observation endpoint induces a skew field
which is distributionally Gaussian divergence-free. The noise row
is a fresh independent standard Gaussian. -/
theorem v13_gain_skew_weak_stationary {U : E → ℝ} {κ a r : ℝ}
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
      (∀ t ∈ Icc t₀ t₁, ContDiff ℝ 1 (fun p => Y p t)) ∧
      ∀ t ∈ Icc t₀ t₁, ∀ x : E, ∃ Φ : (E×E) ≃ (E×E),
        (∀ z, Φ z = Y (x,z) t) ∧
        ContDiff ℝ 1 Φ ∧ ContDiff ℝ 1 Φ.symm ∧
        let M := fun z => -((fderiv ℝ Φ.symm (Φ z)).comp (fderiv ℝ (fun u => Y (u,z) t) x))
        let S := fun z => pairForce μ F r x (G t) (Φ z) - meanForce μ F r x
        Continuous M ∧ Continuous S ∧ ∀ δ : ℝ, ∀ ψ : (E×E)×E→ℝ,
          ContDiff ℝ 2 ψ → HasCompactSupport ψ →
          (∫ p, fderiv ℝ ψ p (δ • (M p.1 p.2,-S p.1)) ∂(Γ.prod (stdGaussian E))) = 0 := by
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
  refine ⟨Y,hY,hYC,fun t htt x => ?_⟩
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
  have hP (h : E) (φ : E×E→ℝ) (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ) :
      (∫ z, fderiv ℝ (fun y => φ (Y (y,z) t)) x h ∂Γ) =
        ∫ z, φ z * inner ℝ (S z) h ∂Measure.map Φ Γ := by
    rw [hm]
    exact hPair t htt x h φ hφ hφs
  have h := weak_divergence_of_center_pairing Γ (fun p => Y p t) x Φ hΦ hΦ₀ hΦI (hYC t htt) S hS hP
  let M := fun z => -((fderiv ℝ Φ.symm (Φ z)).comp (fderiv ℝ (fun u => Y (u,z) t) x))
  have hM : Continuous M := by
    have hCy : Continuous (fun z : E×E =>
        fderiv ℝ (fun u => Y (u,z) t) x) := by
      have he (z : E×E) : fderiv ℝ (fun u => Y (u,z) t) x =
          (fderiv ℝ (fun p => Y p t) (x,z)).comp
            (ContinuousLinearMap.inl ℝ E (E×E)) := by
        have H : HasFDerivAt (fun p : State E => Y p t)
            (fderiv ℝ (fun p : State E => Y p t) (x,z)) (x,z) :=
          ((hYC t htt).differentiable one_ne_zero (x,z)).hasFDerivAt
        exact (H.comp x (hasFDerivAt_prodMk_left (𝕜:=ℝ) x z)).fderiv
      simp_rw [he]
      exact (((contDiff_one_iff_fderiv.mp (hYC t htt)).2.comp
        (continuous_const.prodMk continuous_id)).clm_comp continuous_const)
    exact (((contDiff_one_iff_fderiv.mp hΦI).2.comp hΦ.continuous).clm_comp hCy).neg
  let T := fun z => pairForce μ F r x (G t) (Φ z) - meanForce μ F r x
  have hT (z) : T z = -S (Φ z) := (neg_sub _ _).symm
  have hTc : Continuous T := by
    rw [show T = (fun z => -S (Φ z)) from funext hT]
    exact (hS.comp hΦ.continuous).neg
  refine ⟨Φ,hΦ₀,hΦ,hΦI,hM,hTc,?_⟩
  apply weak_skew_stationary Γ M T hM hTc
  intro ψ hψ hψs q
  calc
    _ = ∫ z, ψ z * inner ℝ (-S (Φ z)) q ∂Γ :=
      integral_congr_ae (ae_of_all _ fun z => congrArg (fun a => ψ z * inner ℝ a q) (hT z))
    _ = _ := h ψ hψ hψs q

end Actual
end
end ColdStartV13.GainSkew
