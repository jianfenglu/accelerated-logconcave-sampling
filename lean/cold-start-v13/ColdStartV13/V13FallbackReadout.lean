import ColdStartV13.V13FallbackTransport
import ColdStartV13.V13ExactLMCSchedule

/-!
# Actual mapped large-κ fallback after geometric rounding
-/

namespace ColdStartV13.V13FallbackReadout

open Set InnerProductSpace Metric MeasureTheory
open ColdStartV13.ApproxLMCTransfer ColdStartV13.V13ExactLMCSchedule
open ColdStartV13.V13FallbackTransport ColdStartV13.GibbsCurvature
open scoped RealInnerProductSpace NNReal ENNReal ProbabilityTheory

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The rounded map's certified size gives the source smoothness
budget 4κ for each proximal objective. -/
theorem fallback_rounded_smoothness {U : E → ℝ} (hD : Differentiable ℝ U)
    (hG : LipschitzWith 1 (gradient U)) (T : E →L[ℝ] E)
    (hd : 1 ≤ Module.finrank ℝ E) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    {κ : ℝ≥0} (hκ : 1 ≤ κ)
    (hTn : ((Module.finrank ℝ E : ℝ)/δ)*‖T‖ ≤ Real.sqrt (2*(Module.finrank ℝ E : ℝ)*κ)) :
    let d : ℝ := Module.finrank ℝ E
    let R := fallbackR d δ
    let V := fun x => U (T x) + (δ/R^2)*‖x‖^2/2
    LipschitzWith (3*κ) (gradient V) := by
  intro d R V
  let r := d/δ
  let s := δ/R^2
  let H := U ∘ T
  have hd' : 1 ≤ d := by unfold d; exact_mod_cast hd
  have hd0 : 0 < d := zero_lt_one.trans_le hd'
  have hκ' : 1 ≤ (κ:ℝ) := by exact_mod_cast hκ
  have hκ0 : 0 < (κ:ℝ) := zero_lt_one.trans_le hκ'
  have hr : 0 < r := by unfold r; positivity
  have hr1 : d ≤ r := by
    unfold r
    exact (le_div_iff₀ hδ).2 (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hδ₁ hd0.le)
  have hr2 : d ≤ r^2 := by
    have h := mul_le_mul hr1 (hd'.trans hr1) (by norm_num : (0:ℝ) ≤ 1) hr.le
    rw [mul_one,← pow_two] at h
    exact h
  have hNorm2 : ‖T‖^2 ≤ 2*(κ:ℝ) := by
    have h := pow_le_pow_left₀ (mul_nonneg hr.le (norm_nonneg T)) hTn 2
    rw [mul_pow,Real.sq_sqrt (by positivity)] at h
    have h' := (mul_le_mul_of_nonneg_right hr2 (sq_nonneg ‖T‖)).trans h
    apply le_of_mul_le_mul_left _ hd0
    nlinarith only [h']
  have hR1 : 1 ≤ R := by
    have hs := Real.sqrt_le_sqrt hd'
    rw [Real.sqrt_one] at hs
    have hA := mul_le_mul (show (1:ℝ) ≤ 320 by norm_num) hd' zero_le_one (by norm_num)
    have hB := mul_le_mul hA hs zero_le_one (by positivity)
    have hC := mul_le_mul hB (hd'.trans hr1) zero_le_one (by positivity)
    simpa only [R,fallbackR,r,one_mul] using hC
  have hR : 0 < R := zero_lt_one.trans_le hR1
  have hs0 : 0 ≤ s := by unfold s; positivity
  have hs : s ≤ (κ:ℝ) := by
    have hR2 : 1 ≤ R^2 := one_le_pow₀ hR1
    have h : δ/R^2 ≤ 1 := (div_le_one (sq_pos_of_pos hR)).2 (hδ₁.trans hR2)
    exact h.trans hκ'
  have hHD : Differentiable ℝ H := hD.comp T.differentiable
  have hL := rounded_gradient_lip hD hG T
  have hV : gradient V = fun x => gradient H x+s • x := regularized_gradient hHD s
  rw [hV]
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm,dist_eq_norm,NNReal.coe_mul]
  have he : (gradient H x+s • x)-(gradient H y+s • y) =
      (gradient H x-gradient H y)+s • (x-y) := by module
  rw [he]
  have h := hL.dist_le_mul x y
  rw [dist_eq_norm,dist_eq_norm,NNReal.coe_pow,coe_nnnorm] at h
  have h1 := h.trans (mul_le_mul_of_nonneg_right hNorm2 (norm_nonneg _))
  have h2 : ‖s • (x-y)‖ ≤ (κ:ℝ)*‖x-y‖ := by
    rw [norm_smul,Real.norm_of_nonneg hs0]
    exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)
  exact (norm_add_le _ _).trans (by norm_num; nlinarith only [h1,h2])

/-- After V12.01 rounding, the actual scheduled gradient-only chain maps
back to the original Gibbs measure. No bound on the inverse condition of T
is used in the LMC schedule. The only remaining parameters here are the
explicit source numerical calibrations. -/
theorem fallback_mapped_readout [Nontrivial E] {U : E → ℝ} (hD : Differentiable ℝ U)
    {κ : ℝ≥0} (hκ : 1 ≤ κ) (hU : StrongConvexOn univ (κ:ℝ)⁻¹ U)
    (hG : LipschitzWith 1 (gradient U)) (h0 : U 0 = 0) (hn : ∀ x, 0 ≤ U x)
    (hd : 1 ≤ Module.finrank ℝ E)
    (T : E →L[ℝ] E) (hT : LinearMap.det (T : E →ₗ[ℝ] E) ≠ 0) (z : E)
    {δ C' cstep u K : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1/6) (hC : 0 < C') (hc : 0 < cstep) (hc' : cstep ≤ 1/6)
    (hu : 2 ≤ u) (hdu : (Module.finrank ℝ E : ℝ) ≤ u) (hK : 0 < K) (hδu : δ⁻¹ ≤ K*u)
    (hlarge : 24*(1+102400*K^3+8)*K^2 ≤ C'^4)
    (c j : ℕ) (hpower : (C'*(1+102400*K^3)+1)*K ≤ (2:ℝ)^c) :
    let d : ℝ := Module.finrank ℝ E
    let R := fallbackR d δ
    let h := fallbackH cstep d δ
    let N := fallbackN C' d δ h u
    let ell := (u^(c+11))⁻¹
    let H := fun x => U (T x)
    let V : E → ℝ := fun x => H x + (δ/R^2)*‖x‖^2/2
    (∀ x, ‖x-z‖ ≤ d/δ → H x ≤ d) →
    (∀ x, H x ≤ d → ‖x‖ ≤ R) →
    (d/δ)*‖T‖ ≤ Real.sqrt (2*d*κ) →
    2*(4*(κ:ℝ))^2/ell ≤ (2:ℝ)^j →
    TVTransfer.eventTV ((lmcLaw (proximalSearchDrift V ell j) h N).map T) (gibbs U) ≤ (45/2)*δ := by
  intro d R h N ell H V hInner hOuter hTn hj
  let T' := (T : E →ₗ[ℝ] E).equivOfDetNeZero hT |>.toContinuousLinearEquiv
  let m := (κ:ℝ)⁻¹/(‖T'.symm.toContinuousLinearMap‖+1)^2
  have hκ0 : 0 < (κ:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hκ)
  have hm : 0 < m := by unfold m; positivity
  have hHC : StrongConvexOn univ m H := rounded_strongConvex (inv_pos.mpr hκ0) hU T'
  have hHD : Differentiable ℝ H := hD.comp T.differentiable
  have hH0 : H 0 = 0 := by unfold H; rw [map_zero,h0]
  have hHn (x : E) : 0 ≤ H x := hn _
  have hVL : LipschitzWith (3*κ) (gradient V) :=
    fallback_rounded_smoothness hD hG T hd hδ (hδ₁.trans (by norm_num)) hκ hTn
  have hL : 1 ≤ 4*(κ:ℝ) := by
    have hκ' : 1 ≤ (κ:ℝ) := by exact_mod_cast hκ
    linarith
  have hLL : ((3*κ:ℝ≥0):ℝ)+1 ≤ 4*(κ:ℝ) := by
    have hκ' : 1 ≤ (κ:ℝ) := by exact_mod_cast hκ
    push_cast
    linarith
  have htv := scheduled_approximate_lmc_readout T T.continuous.measurable hHC hm hHD hH0 hHn hd z
    hδ hδ₁ hC hc hc' hu hdu hK hδu hlarge hL hLL c j hpower hInner hOuter hVL hj
  have hUI := gibbs_integrable_of_mode (inv_pos.mpr hκ0) hU hD.continuous 0 (fun x => h0.symm ▸ hn x)
  have hmap : (gibbs H).map T = gibbs U := gibbs_linear_pushforward U hD.continuous hUI T hT
  rwa [hmap] at htv

end
end ColdStartV13.V13FallbackReadout
