import ColdStartV13.GainBackward
import ColdStartV13.GainCenterWeak
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

/-! Extend distributional skew stationarity to compact C¹ tests. -/

open MeasureTheory Set Filter Metric
open scoped Convolution Topology ContDiff NNReal

namespace ColdStartV13.GainSkewC1

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

local notation "ω" => (Measure.addHaar : Measure V)
 
private theorem fderiv_compact_convolution (f k : V→ℝ) (hf : ContDiff ℝ 1 f)
    (hfs : HasCompactSupport f) (hk : ContDiff ℝ 1 k) (hks : HasCompactSupport k)
    (y : V) :
    fderiv ℝ (f ⋆[ContinuousLinearMap.mul ℝ ℝ, ω] k) y =
      ((fderiv ℝ f) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, ω] k) y := by
  rw [(hks.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    hf.continuous.locallyIntegrable hk y).fderiv]
  ext v
  let φ := fun x : V => k (y-x)
  have hφ : ContDiff ℝ 1 φ := hk.comp (contDiff_const.sub contDiff_id)
  have hφs : HasCompactSupport φ := by
    rw [show φ = k ∘ ((Homeomorph.neg V).trans (Homeomorph.addLeft y)) by
      funext x; change k (y-x) = k (y + -x); rw [sub_eq_add_neg]]
    exact hks.comp_homeomorph _
  have hφD (x : V) : fderiv ℝ φ x = -(fderiv ℝ k (y-x)) := by
    have hkd := hk.differentiable one_ne_zero (y-x)
    have hd := hkd.hasFDerivAt.comp x ((hasFDerivAt_const y x).sub (hasFDerivAt_id x))
    simpa only [φ,Function.comp_def,zero_sub,ContinuousLinearMap.comp_neg,ContinuousLinearMap.comp_id] using hd.fderiv
  have hDf := hf.continuous_fderiv one_ne_zero
  have hDk : Continuous (fun x : V => fderiv ℝ k (y-x)) :=
    (hk.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)
  have hiL : Integrable (fun x => f x • fderiv ℝ k (y-x)) ω :=
    (hf.continuous.smul hDk).integrable_of_hasCompactSupport hfs.smul_right
  have hiR : Integrable (fun x => k (y-x) • fderiv ℝ f x) ω :=
    (hφ.continuous.smul hDf).integrable_of_hasCompactSupport hφs.smul_right
  have h₁ : Integrable (fun x => fderiv ℝ f x v * φ x) ω :=
    ((hDf.clm_apply continuous_const).mul hφ.continuous).integrable_of_hasCompactSupport hφs.mul_left
  have h₂ : Integrable (fun x => f x * fderiv ℝ φ x v) ω :=
    Continuous.integrable_of_hasCompactSupport
      (hf.continuous.mul ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const))
      hfs.mul_right
  have h₃ : Integrable (fun x => f x * φ x) ω :=
    (hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hfs.mul_right
  have HH := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ:=ω) (v:=v) h₁ h₂ h₃ (fun x _ => hf.differentiable one_ne_zero x)
    (fun x _ => hφ.differentiable one_ne_zero x)
  change (∫ x, f x • fderiv ℝ k (y-x) ∂ω) v =
    (∫ x, k (y-x) • fderiv ℝ f x ∂ω) v
  rw [ContinuousLinearMap.integral_apply hiL,ContinuousLinearMap.integral_apply hiR]
  simp_rw [hφD, neg_apply, mul_neg, integral_neg] at HH
  simpa only [φ,smul_apply,smul_eq_mul,mul_comm,neg_inj] using HH

/-- If a continuous field has zero Gaussian/weighted divergence on
compact C² tests, the identity already holds on compact C¹ tests.
A single enlarged compact set supports every derivative approximation. -/
theorem weak_stationarity_C1 (μ : Measure V) [IsProbabilityMeasure μ]
    (F : V→V) (hF : Continuous F)
    (hstat : ∀ f : V→ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      (∫ z, fderiv ℝ f z (F z) ∂μ) = 0)
    (f : V→ℝ) (hf : ContDiff ℝ 1 f) (hfs : HasCompactSupport f) :
    (∫ z, fderiv ℝ f z (F z) ∂μ) = 0 := by
  let D := fderiv ℝ f
  have hDC : Continuous D := (contDiff_one_iff_fderiv.mp hf).2
  have hDS : HasCompactSupport D := hfs.fderiv ℝ
  have hDU : UniformContinuous D := by
    apply hDC.uniformContinuous_of_tendsto_cocompact
    have h := hDS
    rw [hasCompactSupport_iff_eventuallyEq,Filter.coclosedCompact_eq_cocompact] at h
    exact tendsto_const_nhds.congr' h.symm
  obtain ⟨R,hR⟩ := hfs.isBounded.subset_closedBall (0:V)
  let K := closedBall (0:V) (R+1)
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨B,hB⟩ : ∃ B : ℝ, ∀ z ∈ K, ‖F z‖ ≤ B := by
    obtain ⟨m,hm⟩ := (hK.image hF.norm).bddAbove
    exact ⟨m,fun z hz => hm ⟨z,hz,rfl⟩⟩
  apply sub_eq_zero.mp
  rw [sub_zero,← norm_eq_zero]
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  let b := max 1 B
  have hb : 0 < b := zero_lt_one.trans_le (le_max_left ..)
  have hεb : 0 < ε/b := div_pos hε hb
  obtain ⟨d,hD,diffD⟩ := Metric.uniformContinuous_iff.mp hDU (ε/b) hεb
  let r := min 1 d
  have hr : 0 < r := lt_min zero_lt_one hD
  let χ : ContDiffBump (0:V) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let k := χ.normed ω
  let g := f ⋆[(ContinuousLinearMap.mul ℝ ℝ), ω] k
  have hk : ContDiff ℝ ∞ k := χ.contDiff_normed (μ:=ω)
  have hks := χ.hasCompactSupport_normed (μ:=ω)
  have hg : ContDiff ℝ ∞ g := hks.contDiff_convolution_right _ hf.continuous.locallyIntegrable hk
  have hgS : HasCompactSupport g := HasCompactSupport.convolution (ContinuousLinearMap.mul ℝ ℝ) hfs hks
  have heqD : fderiv ℝ g = k ⋆[(ContinuousLinearMap.lsmul ℝ ℝ),ω] D := by
    funext y
    rw [fderiv_compact_convolution f k hf hfs (hk.of_le (by simp)) hks,
      convolution_flip]
  have hDclose (z : V) : ‖fderiv ℝ g z-D z‖ ≤ ε/b := by
    rw [heqD,← dist_eq_norm]
    exact χ.dist_normed_convolution_le hDC.stronglyMeasurable.aestronglyMeasurable
      (fun y hy => (diffD (lt_of_lt_of_le hy (min_le_right ..))).le)
  have hFint (u : V→ℝ) (hu : ContDiff ℝ 1 u) (hus : HasCompactSupport u) :
      Integrable (fun z => fderiv ℝ u z (F z)) μ :=
    (hu.continuous_fderiv one_ne_zero).clm_apply hF |>.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hus.fderiv ℝ) (fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]))
  have hDfs : tsupport D ⊆ K :=
    (tsupport_fderiv_subset ℝ).trans (hR.trans (closedBall_subset_closedBall (by linarith)))
  have hgS' : tsupport g ⊆ K := by
    apply closure_minimal _ isClosed_closedBall
    intro z hz
    obtain ⟨u,hu,w,hw,rfl⟩ :=
      support_convolution_subset_swap (ContinuousLinearMap.mul ℝ ℝ) hz
    have hu' : ‖u‖ ≤ 1 := by
      change u ∈ Function.support (χ.normed ω) at hu
      rw [χ.support_normed_eq] at hu
      exact (le_of_lt (by simpa using hu : ‖u‖ < r)).trans (min_le_left ..)
    have hw' : ‖w‖ ≤ R := by
      have hwR := hR (subset_closure hw)
      simpa [Metric.mem_closedBall] using hwR
    have hh := (norm_add_le u w).trans (add_le_add hu' hw')
    simpa [K,Metric.mem_closedBall,add_comm R 1] using hh
  have hgKS : tsupport (fderiv ℝ g) ⊆ K := (tsupport_fderiv_subset ℝ).trans hgS'
  rw [← sub_zero (∫ z, D z (F z) ∂μ),← hstat g (hg.of_le (by simp)) hgS,
    ← integral_sub (hFint f hf hfs) (hFint g (hg.of_le (by simp)) hgS)]
  rw [← mul_one ε, ← probReal_univ (μ:=μ)]
  apply norm_integral_le_of_norm_le_const
  refine ae_of_all _ fun z => ?_
  by_cases hz : z ∈ K
  · change ‖D z (F z)-(fderiv ℝ g z) (F z)‖ ≤ ε
    rw [← sub_apply,← norm_neg ((D z-fderiv ℝ g z) (F z)),← neg_apply,neg_sub]
    have hbound : ‖F z‖ ≤ b := (hB z hz).trans (le_max_right ..)
    calc
      _ ≤ ‖fderiv ℝ g z - D z‖*‖F z‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (ε/b)*b := mul_le_mul (hDclose z) hbound (norm_nonneg _) hεb.le
      _ = ε := div_mul_cancel₀ ε hb.ne'
  · change ‖D z (F z)-(fderiv ℝ g z) (F z)‖ ≤ ε
    rw [show D z = 0 from image_eq_zero_of_notMem_tsupport (fun h => hz (hDfs h)),
      show fderiv ℝ g z = 0 from image_eq_zero_of_notMem_tsupport (fun h => hz (hgKS h))]
    simpa using hε.le

set_option maxHeartbeats 800000 in
/-- For a genuine differentiable characteristic family, weak stationarity
implies preservation. This lemma does not assert existence or differentiability
of the skew characteristics. -/
theorem measure_preserving_of_stationary_characteristics
    (μ : Measure V) [IsProbabilityMeasure μ] (v : V → V)
    (hstat : ∀ φ : V→ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∫ z, fderiv ℝ φ z (v z) ∂μ) = 0)
    (S : Set ℝ) (hS : IsOpen S) (hSc : IsPreconnected S)
    (e : ℝ → V ≃ V)
    (hE : ContDiffOn ℝ 1 (fun p : ℝ×V => e p.1 p.2) (S ×ˢ Set.univ))
    (hI : ContDiffOn ℝ 1 (fun p : ℝ×V => (e p.1).symm p.2) (S ×ˢ Set.univ))
    (hpath : ∀ s ∈ S, ∀ y, HasDerivAt (fun t => e t y) (v (e s y)) s)
    (a b : ℝ) (ha : a ∈ S) (hb : b ∈ S) :
    Measure.map (fun z => e b ((e a).symm z)) μ = μ := by
  have hOne (t : ℝ) (ht : t ∈ S) : ContDiff ℝ 1 (e t : V→V) ∧ ContDiff ℝ 1 (e t).symm := by
    have H (g : ℝ×V→V) (hg : ContDiffOn ℝ 1 g (S ×ˢ Set.univ)) :
        ContDiff ℝ 1 (fun z => g (t,z)) := by
      apply contDiff_iff_contDiffAt.mpr
      intro z
      exact ((hg (t,z) ⟨ht,trivial⟩).contDiffAt ((hS.prod isOpen_univ).mem_nhds
        ⟨ht,trivial⟩)).comp z (contDiff_const.contDiffAt.prodMk contDiff_id.contDiffAt)
    exact ⟨H _ hE,H _ hI⟩
  let Φ := fun z => e b ((e a).symm z)
  have hΦ : Continuous Φ := (hOne b hb).1.continuous.comp (hOne a ha).2.continuous
  let : IsProbabilityMeasure (Measure.map Φ μ) := (Measure.isProbabilityMeasure_map_iff hΦ.measurable.aemeasurable).2 inferInstance
  apply GainSmoothMeasureExt.probability_ext_smooth_compact
  intro φ hφ hφs
  rw [integral_map hΦ.measurable.aemeasurable hφ.continuous.stronglyMeasurable.aestronglyMeasurable]
  let I := fun s => ∫ z, φ (e b ((e s).symm z)) ∂μ
  have hIt (t : ℝ) (ht : t ∈ S) : HasDerivAt I 0 t := by
    obtain ⟨T,hT,hTs,hTe⟩ := GainBackward.compact_backward_test_local S hS e b t hb ht hE hI φ hφ hφs
    obtain ⟨B,hB⟩ := hT.continuous.norm.bddAbove_range_of_hasCompactSupport hTs.norm
    have hTD : Continuous (fderiv ℝ T) := (contDiff_one_iff_fderiv.mp hT).2
    have hSD : HasCompactSupport (fderiv ℝ T) := HasCompactSupport.fderiv ℝ hTs
    have hCD : Continuous (fun p => ‖fderiv ℝ T p‖) := hTD.norm
    have hCSD : HasCompactSupport (fun p => ‖fderiv ℝ T p‖) := hSD.norm
    obtain ⟨C,hC⟩ := hCD.bddAbove_range_of_hasCompactSupport hCSD
    have hBB (p : ℝ×V) : ‖T p‖ ≤ B := hB (mem_range_self p)
    have hCC (p : ℝ×V) : ‖fderiv ℝ T p‖ ≤ C := hC (mem_range_self p)
    let L : ℝ≥0 := ⟨max 0 C,le_max_left ..⟩
    have hL : LipschitzWith L T := by
      apply lipschitzWith_of_nnnorm_fderiv_le (hT.differentiable one_ne_zero)
      exact fun p => (hCC p).trans (le_max_right ..)
    have h := (GainCenterWeak.integrate_slice_derivative μ T hT hL B hBB t).1.hasDerivAt
    have htD (z : V) :
        fderiv ℝ (fun s => T (s,z)) t 1 = fderiv ℝ T (t,z) ((1:ℝ),0) := by
      have hq : HasFDerivAt T (fderiv ℝ T (t,z)) (t,z) :=
        (hT.differentiable one_ne_zero _).hasFDerivAt
      have he := (hq.comp t (hasFDerivAt_prodMk_left (𝕜:=ℝ) t z)).fderiv
      exact congrArg (fun (D : ℝ→L[ℝ]ℝ) => D 1) he
    have hz (z : V) :
        fderiv ℝ T (t,z) ((1:ℝ),0) + fderiv ℝ (fun y => T (t,y)) z (v z) = 0 := by
      let y := (e t).symm z
      have hy : e t y = z := (e t).apply_symm_apply z
      have hTy : HasDerivAt (fun s => T (s,e s y))
          (fderiv ℝ T (t,z) ((1:ℝ),v z)) t := by
        have hp : HasDerivAt (fun s => (s,e s y)) ((1:ℝ),v z) t :=
          (hasDerivAt_id t).prodMk (by simpa only [hy] using hpath t ht y)
        let p := fun s : ℝ => (s,e s y)
        have hh : HasFDerivAt T (fderiv ℝ T (t,z)) (p t) := by
          change HasFDerivAt T (fderiv ℝ T (t,z)) (t,e t y)
          rw [hy]
          exact (hT.differentiable (by norm_num) _).hasFDerivAt
        exact hh.comp_hasDerivAt t hp
      have hT0 : HasDerivAt (fun s => T (s,e s y)) 0 t := by
        apply (hasDerivAt_const t (φ (e b y))).congr_of_eventuallyEq
        filter_upwards [hTe] with s hs
        rw [hs (e s y),(e s).symm_apply_apply]
      have hEq := hTy.unique hT0
      have hsp : HasFDerivAt (fun y => T (t,y))
          ((fderiv ℝ T (t,z)).comp (ContinuousLinearMap.inr ℝ ℝ V)) z :=
        (hT.differentiable (by norm_num) _).hasFDerivAt.comp z (hasFDerivAt_prodMk_right t z)
      rw [hsp.fderiv]
      change fderiv ℝ T (t,z) ((1:ℝ),0) + fderiv ℝ T (t,z) ((0:ℝ),v z) = 0
      rw [← map_add, show ((1:ℝ),(0:V)) + ((0:ℝ),v z) = (1,v z) by
        ext <;> simp]
      exact hEq
    have hφt : ContDiff ℝ 1 (fun z : V => T (t,z)) :=
      hT.comp (contDiff_const.prodMk contDiff_id)
    have hφts : HasCompactSupport (fun z : V => T (t,z)) := by
      refine HasCompactSupport.intro (hTs.image continuous_snd) (fun z hz => ?_)
      apply image_eq_zero_of_notMem_tsupport
      exact fun h => hz ⟨(t,z),h,rfl⟩
    have hv : (∫ z, (fderiv ℝ (fun y => T (t,y)) z) (v z) ∂μ) = 0 := hstat _ hφt hφts
    have hi :
        (∫ z, fderiv ℝ T (t,z) ((1:ℝ),0) ∂μ) = 0 := by
      have hn (z : V) :
          fderiv ℝ T (t,z) ((1:ℝ),0) = -fderiv ℝ (fun y => T (t,y)) z (v z) := by
        linarith [hz z]
      simp only [hn,integral_neg,hv,neg_zero]
    have h₀ : HasDerivAt (fun s => ∫ z, T (s,z) ∂μ) 0 t := h.congr_deriv (by
      rw [ContinuousLinearMap.integral_apply (GainCenterWeak.integrate_slice_derivative μ T hT hL B hBB t).2]
      simpa only [htD] using hi)
    apply h₀.congr_of_eventuallyEq
    filter_upwards [hTe] with s hs
    unfold I
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => (hs z).symm)
  have he := hS.is_const_of_deriv_eq_zero hSc
    (fun t ht => (hIt t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hIt t ht).deriv) ha hb
  simpa only [I,Equiv.apply_symm_apply] using he

end
end ColdStartV13.GainSkewC1
