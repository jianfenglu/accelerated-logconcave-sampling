import ColdStartV13.V13ExactMoreauLMC

/-!
# Actual exact and implemented Moreau LMC schedule

The rounded H and its inner and outer ball certificates are inputs.
This theorem supplies the exact-LMC premise of the separately verified
finite approximate-gradient search readout. It does not prove rounding
produces these certificates or account for the full computation model.
-/

namespace ColdStartV13.V13ExactLMCSchedule

open MeasureTheory ProbabilityTheory Set InformationTheory ConvexAnalysis
open ColdStartV13.ApproxLMCTransfer ColdStartV13.ExactLMCMixing
open ColdStartV13.GibbsCurvature ColdStartV13.V13ExactMoreauLMC
open scoped ENNReal NNReal ProbabilityTheory

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [Nontrivial E]

/-- Polynomial condition number bound for the same rounded target. -/
theorem fallbackChi_bound {d δ u K : ℝ} (hd : 0 ≤ d) (hdu : d ≤ u)
    (hδ : 0 < δ) (hu : 1 ≤ u) (_hK : 0 ≤ K) (hδu : δ⁻¹ ≤ K*u) :
    fallbackChi d δ ≤ (1+102400*K^3)*u^8 := by
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have hu8 : 1 ≤ u^8 := one_le_pow₀ hu
  have hEq : fallbackChi d δ=1+102400*d^5*(δ⁻¹)^3 := by
    unfold fallbackChi fallbackR
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hd]
    field_simp [hδ.ne']
    ring
  rw [hEq]
  have hA := pow_le_pow_left₀ hd hdu 5
  have hB := pow_le_pow_left₀ (inv_nonneg.mpr hδ.le) hδu 3
  have hc := mul_le_mul hA hB (by positivity : 0 ≤ (δ⁻¹)^3) (by positivity : 0 ≤ u^5)
  rw [show u^5*(K*u)^3 = K^3*u^8 by ring] at hc
  nlinarith only [hc,hu8]

/-- The specific manuscript time and step count attain exact-chain δ TV
for the rounded Moreau target, with explicit absolute-rate conditions. -/
theorem exact_scheduled_moreau_lmc {H : E → ℝ} {m : ℝ} (hH : StrongConvexOn univ m H)
    (hm : 0 < m) (hHD : Differentiable ℝ H) (hH₀ : H 0 = 0) (hn : ∀ x, 0 ≤ H x)
    (hd : 1 ≤ Module.finrank ℝ E)
    {δ C' cstep u K : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1/6) (hc : 0 < cstep)
    (hc' : cstep ≤ 1/6) (hC : 0 < C') (hu : 1 ≤ u) (hdu : (Module.finrank ℝ E : ℝ) ≤ u)
    (hK : 0 < K) (hδu : δ⁻¹ ≤ K*u)
    (hlarge : 24*(1+102400*K^3+8)*K^2 ≤ C'^4) :
    let d : ℝ := Module.finrank ℝ E
    let R := fallbackR d δ
    let h := fallbackH cstep d δ
    let N := fallbackN C' d δ h u
    let V : E → ℝ := fun x => H x + (δ/R^2)*‖x‖^2/2
    let W := fun y => (moreauEnvelope 1 (fun x => (V x : EReal)) y).toReal
    TVTransfer.eventTV (lmcLaw (gradient W) h N) (gibbs W) ≤ δ := by
  intro d R h N V W
  let s := δ/R^2
  let χ := fallbackChi d δ
  have hd1 : 1 ≤ d := by unfold d; exact_mod_cast hd
  have hd0 : 0 < d := zero_lt_one.trans_le hd1
  have hR : 0 < R := by unfold R fallbackR; positivity
  have hs : 0 < s := by unfold s; positivity
  have hχ : 1 ≤ χ := by
    unfold χ fallbackChi
    exact le_add_of_nonneg_right (by positivity)
  have hχE : 1+1/s = χ := by
    unfold s χ fallbackChi R
    field_simp [hδ.ne',hR.ne']
  have hh : 0 < h := by
    change 0 < cstep*δ^2/(d*χ)
    exact div_pos (by positivity) (mul_pos hd0 (zero_lt_one.trans_le hχ))
  have hh' : h ≤ 1/4 := by
    change cstep*δ^2/(d*χ) ≤ 1/4
    apply (div_le_iff₀ (mul_pos hd0 (zero_lt_one.trans_le hχ))).2
    have h1 := mul_le_mul hc' (pow_le_pow_left₀ hδ.le hδ₁ 2) (sq_nonneg δ)
      (by norm_num : (0:ℝ) ≤ 1/6)
    have h2 := mul_le_mul hd1 hχ (by norm_num : (0:ℝ) ≤ 1) hd0.le
    nlinarith only [h1,h2]
  have hstr : StrongConvexOn univ s V := by
    rw [strongConvexOn_iff_convex, show (fun x => V x-s/2*‖x‖^2) = H from by
      funext x; dsimp only [V,s]; ring]
    exact strongConvexOn_zero.mp (hH.mono hm.le)
  have hVD : Differentiable ℝ V := by
    have hqD : Differentiable ℝ (fun x : E => δ/R^2*‖x‖^2*(2:ℝ)⁻¹) :=
      (((differentiable_id : Differentiable ℝ (id : E → E)).norm_sq ℝ).const_mul (δ/R^2)).mul_const _
    convert hHD.add hqD using 1
    funext x
    simp only [V,Pi.add_apply,div_eq_mul_inv]
  have hVn (x : E) : 0 ≤ V x :=
    add_nonneg (hn x) (div_nonneg (mul_nonneg hs.le (sq_nonneg _)) (by norm_num))
  have hV₀ : V 0 = 0 := by simp [V,hH₀]
  have hN : C'*χ*u/h ≤ N := Nat.le_ceil _
  have hχB := fallbackChi_bound hd0.le hdu hδ hu hK.le hδu
  have hwarm := warm_schedule_decay hd0.le hdu hu hχ
    (le_add_of_nonneg_right (by positivity) : (1:ℝ) ≤ 1+102400*K^3) hχB hδ hK hδu hC hlarge hh hN
  have hbias := exact_schedule_bias hc' hd0 hδ
  apply exact_moreau_lmc_tv hs hstr hVD hV₀ hVn hh hh' hδ.le N
  · rw [hχE,one_div]
    exact hwarm
  · rw [hχE,one_div]
    exact hbias

/-- The scheduled gradient-only implementation through the same
ellipsoid-search oracle and readout maps. Its TV bound is unconditional
on a separate exact-LMC premise. -/
theorem scheduled_approximate_lmc_readout {F : Type*} [MeasurableSpace F] (f : E → F) (hf : Measurable f)
    {H : E → ℝ} {m : ℝ} (hH : StrongConvexOn univ m H) (hm : 0 < m)
    (hHD : Differentiable ℝ H) (hH₀ : H 0 = 0) (hn : ∀ x, 0 ≤ H x) (hd : 1 ≤ Module.finrank ℝ E)
    (z : E)
    {δ C' cstep u K L : ℝ} {L₀ : ℝ≥0}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1/6) (hC : 0 < C') (hc : 0 < cstep) (hc' : cstep ≤ 1/6)
    (hu : 2 ≤ u) (hdu : (Module.finrank ℝ E : ℝ) ≤ u) (hK : 0 < K) (hδu : δ⁻¹ ≤ K*u)
    (hlarge : 24*(1+102400*K^3+8)*K^2 ≤ C'^4) (hL : 1 ≤ L) (hLL : (L₀:ℝ)+1 ≤ L)
    (c j : ℕ) (hpower : (C'*(1+102400*K^3)+1)*K ≤ (2:ℝ)^c) :
    let d : ℝ := Module.finrank ℝ E
    let R := fallbackR d δ
    let h := fallbackH cstep d δ
    let N := fallbackN C' d δ h u
    let ell := (u^(c+11))⁻¹
    let V : E → ℝ := fun x => H x + (δ/R^2)*‖x‖^2/2
    (∀ x, ‖x-z‖ ≤ d/δ → H x ≤ d) →
    (∀ x, H x ≤ d → ‖x‖ ≤ R) →
    LipschitzWith L₀ (gradient V) →
    2*L^2/ell ≤ (2:ℝ)^j →
    TVTransfer.eventTV ((lmcLaw (proximalSearchDrift V ell j) h N).map f) ((gibbs H).map f) ≤ (45/2)*δ := by
  intro d R h N ell V hin hout hLip hj
  have hOne : 1 ≤ u := (by norm_num : (1:ℝ) ≤ 2).trans hu
  have hMix := exact_scheduled_moreau_lmc hH hm hHD hH₀ hn hd hδ hδ₁ hc hc' hC hOne hdu hK hδu hlarge
  exact v13_scheduled_search_readout f hf hH hm hHD hH₀ hn hd z hδ hδ₁ hC.le hc
    (hc'.trans (by norm_num)) hu hdu hK hδu hL hLL c j hpower hin hout hLip hj hMix

end
end ColdStartV13.V13ExactLMCSchedule
