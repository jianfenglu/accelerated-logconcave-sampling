import ColdStartV13.GibbsPoincare
import ColdStartV13.MoreauFallback

/-!
# Lower-curvature-only Gibbs Poincare

Moreau-regularize just the convex residual after extracting the mode-centered
strongly convex quadratic. Then symmetric mollification produces actual
smooth Gibbs approximants with the same lower curvature, without requiring
any upper curvature for the target.
-/

namespace ColdStartV13.GibbsPoincareLowerOnly

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace ConvexAnalysis
open ColdStartV13.CurvatureBridge ColdStartV13.GibbsCurvature ColdStartV13.GibbsPoincare
open ColdStartV13.MoreauFallback

open scoped Topology ProbabilityTheory ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]

def modeQuadratic (m c : ℝ) (y : E) (x : E) : ℝ := c + (m/2)*‖x-y‖^2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] in
theorem modeQuadratic_le {W : E → ℝ} {m : ℝ} (hW : StrongConvexOn (univ : Set E) m W)
    (x₀ : E) (hmode : ∀ x, W x₀ ≤ W x) (x : E) :
    modeQuadratic m (W x₀) x₀ x ≤ W x := by
  let t := fun n : ℕ => 1/((n:ℝ)+1)
  have ht0 (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have ht1 (n : ℕ) : t n ≤ 1 := by
    unfold t
    rw [div_le_iff₀ (by positivity)]
    simp
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hn (n : ℕ) : (1-t n)*(m/2)*‖x-x₀‖^2 ≤ W x-W x₀ := by
    have huv := hW.2 (Set.mem_univ x) (Set.mem_univ x₀) (ht0 n).le
      (sub_nonneg.mpr (ht1 n)) (show t n+(1-t n)=1 by ring)
    have hm0 := hmode (t n • x + (1-t n) • x₀)
    have hh : (t n)*((1-t n)*(m/2)*‖x-x₀‖^2) ≤ (t n)*(W x-W x₀) := by
      change W (t n • x + (1-t n) • x₀) ≤ t n*W x+(1-t n)*W x₀ -
        t n*(1-t n)*(m/2*‖x-x₀‖^2) at huv
      linear_combination huv + hm0
    exact (mul_le_mul_iff_right₀ (ht0 n)).mp hh
  have hl : Tendsto (fun n => (1-t n)*(m/2)*‖x-x₀‖^2) atTop (𝓝 ((m/2)*‖x-x₀‖^2)) := by
    simpa using ((ht.const_sub (1:ℝ)).mul_const (m/2)).mul_const (‖x-x₀‖^2)
  exact le_of_tendsto_of_tendsto hl tendsto_const_nhds (Filter.Eventually.of_forall hn) |>
    (show (m/2)*‖x-x₀‖^2 ≤ W x-W x₀ → _ from fun h => by unfold modeQuadratic; linarith)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] in
private theorem shifted_quadratic_affine (m c : ℝ) (x₀ : E) :
    (fun x => modeQuadratic m c x₀ x - (m/2)*‖x‖^2) =
      (fun x => (c + (m/2)*‖x₀‖^2) + ((-m) • innerSL ℝ x₀) x) := by
  funext x
  simp only [modeQuadratic, norm_sub_sq_real, smul_apply, smul_eq_mul,
    innerSL_apply_apply]
  rw [real_inner_comm x x₀]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] in
private theorem convex_residual {W : E → ℝ} {m c : ℝ}
    (hW : StrongConvexOn (univ : Set E) m W) (x₀ : E) :
    ConvexOn ℝ univ (fun x => W x - modeQuadratic m c x₀ x) := by
  have hw := strongConvexOn_iff_convex.mp hW
  let L : E →L[ℝ] ℝ := m • innerSL ℝ x₀
  have hA := (L.toLinearMap.convexOn (s:=(univ : Set E)) convex_univ).add_const
    (-(c + (m/2)*‖x₀‖^2))
  have he : (fun x => W x - modeQuadratic m c x₀ x) =
      (fun x => W x - (m/2)*‖x‖^2) + (fun x => L x - (c + (m/2)*‖x₀‖^2)) := by
    funext x
    have hh := congrFun (shifted_quadratic_affine m c x₀) x
    simp only [Pi.add_apply, L, smul_apply, smul_eq_mul] at hh ⊢
    linarith only [hh]
  rw [he]
  have hA' : ConvexOn ℝ univ (fun x => L x - (c + (m/2)*‖x₀‖^2)) := by
    simpa only [sub_eq_add_neg] using! hA
  exact hw.add hA' 

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] in
private theorem strongConvex_add_modeQuadratic {F : E → ℝ} {m c : ℝ}
    (hF : ConvexOn ℝ (univ : Set E) F) (x₀ : E) :
    StrongConvexOn (univ : Set E) m (fun x => F x + modeQuadratic m c x₀ x) := by
  apply strongConvexOn_iff_convex.mpr
  let L : E →L[ℝ] ℝ := (-m) • innerSL ℝ x₀
  have hA := (L.toLinearMap.convexOn (s:=(univ : Set E)) convex_univ).add_const
    (c + (m/2)*‖x₀‖^2)
  have he : (fun x => F x + modeQuadratic m c x₀ x - (m/2)*‖x‖^2) =
      F + (fun x => L x + (c + (m/2)*‖x₀‖^2)) := by
    funext x
    have hh := congrFun (shifted_quadratic_affine m c x₀) x
    simp only [Pi.add_apply, L, smul_apply, smul_eq_mul] at hh ⊢
    linarith only [hh]
  rw [he]
  exact hF.add hA

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] in
private theorem modeQuadratic_hasFDerivAt (m c : ℝ) (x₀ x : E) :
    HasFDerivAt (modeQuadratic m c x₀) (m • innerSL ℝ (x-x₀)) x := by
  convert ((((hasFDerivAt_id x).sub_const x₀).norm_sq).const_mul (m/2)).const_add c using 1
  · rfl
  · ext a
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, id_eq]
    ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem residual_moreau_approx {F : E → ℝ}
    (hF : ConvexOn ℝ (univ : Set E) F) (hc : Continuous F) (hn : ∀ x, 0 ≤ F x) :
    ∃ u : ℕ → E → ℝ, (∀ n, ConvexOn ℝ univ (u n)) ∧
      (∀ n, Differentiable ℝ (u n)) ∧
      (∀ n x y, ‖fderiv ℝ (u n) x - fderiv ℝ (u n) y‖ ≤ ((n:ℝ)+1)*‖x-y‖) ∧
      (∀ n x, 0 ≤ u n x) ∧ (∀ x, Tendsto (fun n => u n x) atTop (𝓝 (F x))) := by
  let c := fun n : ℕ => (n:ℝ)+1
  have hc0 (n : ℕ) : 0 < c n := by unfold c; positivity
  let Fscaled := fun n x => (c n)⁻¹ * F x
  let f := fun n x => (Fscaled n x : EReal)
  let p := fun n => prox (f n)
  let G := fun n x => (moreauEnvelope 1 (f n) x).toReal
  let u := fun n x => c n * G n x
  have hsc (n : ℕ) : ConvexOn ℝ univ (Fscaled n) := hF.smul (by positivity)
  have hcont (n : ℕ) : Continuous (Fscaled n) := continuous_const.mul hc
  have hcv (n : ℕ) : ConvexFun (f n) := convexFun_coe_iff.mpr (hsc n)
  have hl (n : ℕ) : LowerSemicontinuous (f n) :=
    (continuous_coe_real_ereal.comp (hcont n)).lowerSemicontinuous
  have hp (n : ℕ) : IsProper (f n) :=
    ⟨fun z ↦ EReal.bot_lt_coe _, ⟨0, EReal.coe_lt_top _⟩⟩
  have hd (n : ℕ) : Differentiable ℝ (G n) := fun x =>
    (unit_gradient (f n) (hcv n) (hl n) (hp n) x).hasFDerivAt.differentiableAt
  have he (n : ℕ) (x : E) :
      u n x = F (p n x) + c n*(‖p n x-x‖^2/2) := by
    have h : G n x = Fscaled n (p n x) + ‖p n x-x‖^2/2 := by
      simpa [G, f, p] using
        (hcv n).toReal_moreauEnvelope (hl n) (hp n) (by norm_num : (0 : ℝ) < 1) x
    unfold u Fscaled at *
    rw [h, mul_add, ← mul_assoc, mul_inv_cancel₀ (hc0 n).ne', one_mul]
  have hsub (n : ℕ) (x : E) : u n x ≤ F x := by
    have hm := unit_prox_minimizes (Fscaled n) (hsc n) (hcont n) x x
    have hb := mul_le_mul_of_nonneg_left hm (hc0 n).le
    simp only [sub_self, norm_zero, zero_pow (by norm_num : (2:ℕ) ≠ 0), zero_div, add_zero] at hb
    unfold Fscaled at hb
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ (hc0 n).ne', one_mul] at hb
    have hR : c n * ((c n)⁻¹ * F x) = F x := by
      rw [← mul_assoc, mul_inv_cancel₀ (hc0 n).ne', one_mul]
    rw [hR] at hb
    exact he n x ▸ hb
  refine ⟨u, ?_, fun n => (hd n).const_mul (c n), ?_,
    (fun n x => (he n x).symm ▸ (by positivity [hn (p n x)])), ?_⟩
  · exact fun n =>
      ((hcv n).convexOn_moreauEnvelope (hl n) (hp n) (by norm_num : (0 : ℝ) < 1)).smul (hc0 n).le
  · intro n x y
    have hL := unit_gradient_lipschitz (f n) (hcv n) (hl n) (hp n)
    have hG := hL.dist_le_mul x y
    change dist (gradient (G n) x) (gradient (G n) y) ≤ _ at hG
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul] at hG
    change ‖fderiv ℝ (fun z => c n * G n z) x - fderiv ℝ (fun z => c n * G n z) y‖ ≤ _
    rw [fderiv_const_mul (hd n x), fderiv_const_mul (hd n y), ← smul_sub, norm_smul,
      Real.norm_of_nonneg (hc0 n).le, ← toDual_gradient, ← toDual_gradient, ← map_sub,
      LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_left hG (hc0 n).le
  · intro x
    have hpos (n : ℕ) : 0 ≤ ‖p n x-x‖^2 := sq_nonneg _
    have hcontrol (n : ℕ) : ‖p n x-x‖^2 ≤ 2*F x / c n := by
      apply (le_div_iff₀ (hc0 n)).mpr
      have hsub' := hsub n x
      rw [he] at hsub'
      nlinarith only [hn (p n x), hsub']
    have hct : Tendsto (fun n => 2*F x / c n) atTop (𝓝 0) := by
      simpa only [c, mul_zero, div_eq_mul_inv, one_mul, one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (2*F x)
    have hnorm2 : Tendsto (fun n => ‖p n x-x‖^2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hct hpos hcontrol
    have hnorm : Tendsto (fun n => ‖p n x-x‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto (0:ℝ)).comp hnorm2
    have hp0 : Tendsto (fun n => p n x) atTop (𝓝 x) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr hnorm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      ((hc.tendsto x).comp hp0) tendsto_const_nhds (fun n => ?_) (fun n => hsub n x)
    rw [he]
    exact le_add_of_nonneg_right (by positivity)

/-- Genuine C² approximations with exact lower Hessian bound at every n, and
a common Gaussian lower bound on the potential, for arbitrary continuous
strongly convex W. Upper curvature is local to the approximants. -/
theorem smoothApprox_modeQuadratic {W : E → ℝ} {m : ℝ} (hm : 0 < m)
    (hW : Continuous W) (hconv : StrongConvexOn (univ : Set E) m W)
    (x₀ : E) (hmode : ∀ x, W x₀ ≤ W x) :
    ∃ (u : ℕ → E → ℝ) (M : ℕ → ℝ), (∀ n, ContDiff ℝ 2 (u n)) ∧
      (∀ n, HessianBounds (u n) m (M n)) ∧ (∀ n, m ≤ M n) ∧
      (∀ n x, modeQuadratic m (W x₀) x₀ x ≤ u n x) ∧
      (∀ x, Tendsto (fun n => u n x) atTop (𝓝 (W x))) := by
  let B := modeQuadratic m (W x₀) x₀
  let F := fun x => W x-B x
  have hBd : Differentiable ℝ B := fun x =>
    (modeQuadratic_hasFDerivAt m (W x₀) x₀ x).differentiableAt
  obtain ⟨A, hAc, hAd, hAgrad, hA0, hAconv⟩ := residual_moreau_approx
    (convex_residual hconv x₀) (hW.sub hBd.continuous)
    (fun x => sub_nonneg.mpr (modeQuadratic_le hconv x₀ hmode x))
  let V := fun n x => A n x + B x
  let M := fun n : ℕ => m+((n:ℝ)+1)
  have hM (n : ℕ) : m ≤ M n := by unfold M; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hMn (n : ℕ) : 0 ≤ M n := hm.le.trans (hM n)
  have hD (n : ℕ) (x : E) :
      fderiv ℝ (V n) x = fderiv ℝ (A n) x + m • innerSL ℝ (x-x₀) :=
    ((hAd n x).hasFDerivAt.add (modeQuadratic_hasFDerivAt m (W x₀) x₀ x)).fderiv
  have hBdiff (x y : E) :
      ‖m • innerSL ℝ (x-x₀) - m • innerSL ℝ (y-x₀)‖ = m*‖x-y‖ := by
    rw [← smul_sub, ← map_sub, sub_sub_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg hm.le, innerSL_apply_norm]
  have hgrad (n : ℕ) (x y : E) : ‖fderiv ℝ (V n) x - fderiv ℝ (V n) y‖ ≤ M n*‖x-y‖ := by
    rw [hD, hD, add_sub_add_comm]
    refine (norm_add_le _ _).trans ?_
    rw [hBdiff]
    linarith only [hAgrad n x y, show M n*‖x-y‖ = (m+((n:ℝ)+1))*‖x-y‖ from rfl]
  have hd (n : ℕ) : Differentiable ℝ (V n) := (hAd n).add hBd
  have hb (n : ℕ) : Bounds (V n) m (M n) :=
    bounds_of_strongConvex_lipschitz (strongConvex_add_modeQuadratic (hAc n) x₀) (hd n) (hgrad n)
  let t := fun n : ℕ => ((n:ℝ)+1)⁻¹
  let r := fun n : ℕ => t n / (M n+1)
  have hr (n : ℕ) : 0 < r n := by unfold r t; positivity [hMn n]
  have ht1 (n : ℕ) : t n ≤ 1 := by unfold t; exact inv_le_one_of_one_le₀ (by simp)
  have hr1 (n : ℕ) : r n ≤ t n :=
    div_le_self (by unfold t; positivity) (by linarith [hMn n])
  have hrM (n : ℕ) : M n*r n ≤ 1 := by
    have hh : r n * (M n+1) = t n := div_mul_cancel₀ _ (by positivity [hMn n])
    nlinarith only [hh, hr n, ht1 n]
  have herr (n : ℕ) : M n*(r n)^2/2 ≤ t n := by
    nlinarith only [mul_le_mul_of_nonneg_right (hrM n) (hr n).le, hr1 n,
      mul_nonneg (hMn n) (sq_nonneg (r n))]
  let b := fun n : ℕ => (⟨r n/2, r n, half_pos (hr n), half_lt_self (hr n)⟩ : ContDiffBump (0 : E))
  let u := fun n => mollify (volume : Measure E) ((b n).normed volume) (V n)
  have hu := fun n => (hb n).bump (volume : Measure E) (hd n).continuous hm.le (hMn n) (b n)
  refine ⟨u, M, (fun n => (hu n).1), (fun n => (hu n).2.1), hM, ?_, ?_⟩
  · intro n x
    exact (le_add_of_nonneg_left (hA0 n x)).trans ((hu n).2.2 x).1
  · intro x
    have hv : Tendsto (fun n => V n x) atTop (𝓝 (W x)) := by
      simpa only [V, F, B, sub_add_cancel] using (hAconv x).add_const (B x)
    have ht : Tendsto t atTop (𝓝 0) := by
      simpa only [t, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
    have hv' : Tendsto (fun n => V n x + t n) atTop (𝓝 (W x)) := by
      simpa only [add_zero] using hv.add ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hv hv'
      (fun n => ((hu n).2.2 x).1)
      (fun n => (((hu n).2.2 x).2).trans (add_le_add_right (herr n) _))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem gradient_compact {f : E → ℝ} (hc : HasCompactSupport f) :
    HasCompactSupport (gradient f) := by
  refine HasCompactSupport.of_support_subset_isCompact hc.isCompact ?_
  intro x hx
  by_contra hn
  exact hx (by simp [gradient, fderiv_of_notMem_tsupport ℝ hn])

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem gradient_cont {f : E → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (gradient f) :=
  (toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

/-- The lower-curvature-only Poincare theorem on compactly supported C¹ tests. -/
theorem gibbs_poincare_of_strongConvex_compact {W f : E → ℝ} {m : ℝ}
    (hm : 0 < m) (hW : Continuous W) (hconv : StrongConvexOn (univ : Set E) m W)
    (x₀ : E) (hmode : ∀ x, W x₀ ≤ W x) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    m * variance f (gibbs W) ≤ ∫ x, ‖gradient f x‖^2 ∂(gibbs W) := by
  let B := modeQuadratic m (W x₀) x₀
  have hBc : Continuous B := (show Differentiable ℝ B from fun x =>
    (modeQuadratic_hasFDerivAt m (W x₀) x₀ x).differentiableAt).continuous
  have hBconv : StrongConvexOn (univ : Set E) m B := by
    simpa only [zero_add] using
      strongConvex_add_modeQuadratic (F:=fun _ : E => 0) (c:=W x₀) (m:=m)
        (convexOn_const _ convex_univ) x₀
  have hBI := gibbs_integrable_of_mode hm hBconv hBc x₀ (fun x => by
    unfold B modeQuadratic
    rw [sub_self, norm_zero, zero_pow (by norm_num : (2:ℕ)≠0), mul_zero, add_zero]
    exact le_add_of_nonneg_right (by positivity))
  let : IsProbabilityMeasure (gibbs B) := gibbs_probability hBI
  obtain ⟨u, M, hu, hH, hM, hBu, ht⟩ := smoothApprox_modeQuadratic hm hW hconv x₀ hmode
  exact gibbs_poincare_of_smoothApprox hW hf hBI (modeQuadratic_le hconv x₀ hmode)
    hBu hu hm hM hH ht (hf.continuous.memLp_of_hasCompactSupport hfc)
    ((gradient_cont hf).memLp_of_hasCompactSupport (gradient_compact hfc))

/-- Extend a Poincare estimate on compact C¹ tests to the full C¹/L² test
domain via the existing smooth radial cutoffs and weighted dominated convergence.
No regularity is imposed on the probability measure for this step. -/
theorem poincare_of_compact_tests (μ : Measure E) [IsProbabilityMeasure μ] (m : ℝ)
    (hcompact : ∀ g : E → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
      m * variance g μ ≤ ∫ x, ‖gradient g x‖^2 ∂μ)
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hF : MemLp f 2 μ) (hDF : MemLp (gradient f) 2 μ) :
    m * variance f μ ≤ ∫ x, ‖gradient f x‖^2 ∂μ := by
  let r := fun n : ℕ => (n:ℝ)+1
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  have hr1 (n : ℕ) : 1 ≤ r n := by unfold r; simp
  let χ := fun n : ℕ => (AutoSamplingTheory.TechnicalLemmas.Analysis.Calculus.Cutoff.radialSmoothCutoff
    (r n) : E → ℝ)
  let g := fun n x => χ n x * f x
  have hc (n : ℕ) : ContDiff ℝ 1 (χ n) :=
    (AutoSamplingTheory.TechnicalLemmas.Analysis.Calculus.Cutoff.radialSmoothCutoff_contDiff
      (hr n)).of_le (by simp)
  have hχK (n : ℕ) : HasCompactSupport (χ n) :=
    AutoSamplingTheory.TechnicalLemmas.Analysis.Calculus.Cutoff.radialSmoothCutoff_hasCompactSupport (hr n)
  have hg (n : ℕ) : ContDiff ℝ 1 (g n) := (hc n).mul hf
  have hgK (n : ℕ) : HasCompactSupport (g n) := (hχK n).mul_right
  have hχ (n : ℕ) (x : E) : ‖χ n x‖ ≤ 1 := by
    have ht := AutoSamplingTheory.TechnicalLemmas.Analysis.Calculus.Cutoff.radialSmoothCutoff_mem_Icc (r n) x
    exact (Real.norm_of_nonneg ht.1).trans_le ht.2
  have hrt : Tendsto r atTop atTop := tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop
  have hχt (x : E) : Tendsto (fun n => χ n x) atTop (𝓝 1) :=
    (AutoSamplingTheory.TechnicalLemmas.Analysis.Calculus.Cutoff.radialSmoothCutoff_tendsto_one x).comp hrt
  obtain ⟨C, hC, hCb⟩ :=
    AutoSamplingTheory.TechnicalLemmas.Analysis.Calculus.Cutoff.radialSmoothCutoff_fderiv_bound (E:=E)
  have hgb (n : ℕ) (x : E) : ‖gradient (χ n) x‖ ≤ C/r n := by
    simpa only [gradient, LinearIsometryEquiv.norm_map] using hCb (r n) (hr n) x
  have hgBt (x : E) : Tendsto (fun n => gradient (χ n) x) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun n => norm_nonneg _) (fun n => hgb n x)
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hrt).const_mul C
  have hpro (n : ℕ) (x : E) :
      gradient (g n) x = χ n x • gradient f x + f x • gradient (χ n) x := by
    rw [gradient, fderiv_fun_mul ((hc n).differentiable_one x) (hf.differentiable_one x)]
    simp only [map_add, map_smul, gradient]
  have hgpoint (x : E) : Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
    simpa only [g, one_mul] using (hχt x).mul_const (f x)
  have hGpoint (x : E) : Tendsto (fun n => gradient (g n) x) atTop (𝓝 (gradient f x)) := by
    simpa only [hpro, one_smul, smul_zero, add_zero] using
      (((hχt x).smul tendsto_const_nhds).add ((hgBt x).const_smul (f x)))
  have hgdom (n : ℕ) (x : E) : ‖g n x‖ ≤ ‖f x‖ := by
    unfold g
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hχ n x) (norm_nonneg _)).trans_eq (one_mul _)
  have hGdom (n : ℕ) (x : E) :
      ‖gradient (g n) x‖ ≤ ‖gradient f x‖ + C*‖f x‖ := by
    rw [hpro]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have hB := (hgb n x).trans (div_le_self hC.le (hr1 n))
    have h₁ := mul_le_mul_of_nonneg_right (hχ n x) (norm_nonneg (gradient f x))
    have h₂ := mul_le_mul_of_nonneg_left hB (norm_nonneg (f x))
    linarith only [h₁, h₂, show ‖f x‖*C = C*‖f x‖ from mul_comm ..]
  have hf2 : Integrable (fun x => ‖f x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  have hg2 : Integrable (fun x => ‖gradient f x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm hDF.aestronglyMeasurable).mp hDF
  have hmean : Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
      (fun n => (hg n).continuous.aestronglyMeasurable) (hF.integrable (by norm_num)).norm
      (fun n => Filter.Eventually.of_forall (hgdom n)) (Filter.Eventually.of_forall hgpoint)
  have hsq : Tendsto (fun n => ∫ x, (g n x)^2 ∂μ) atTop (𝓝 (∫ x, (f x)^2 ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖^2)
      (fun n => ((hg n).continuous.pow 2).aestronglyMeasurable) hf2
    · exact fun n => Filter.Eventually.of_forall fun x => by
        rw [Pi.pow_apply, norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hgdom n x) 2
    · exact Filter.Eventually.of_forall fun x => (hgpoint x).pow 2
  have henergy : Tendsto (fun n => ∫ x, ‖gradient (g n) x‖^2 ∂μ) atTop
      (𝓝 (∫ x, ‖gradient f x‖^2 ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => 2*‖gradient f x‖^2 + (2*C^2)*‖f x‖^2)
      (fun n => ((gradient_cont (hg n)).norm.pow 2).aestronglyMeasurable)
      ((hg2.const_mul 2).add (hf2.const_mul _))
    · refine fun n => Filter.Eventually.of_forall fun x => ?_
      rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
      have h := pow_le_pow_left₀ (norm_nonneg _) (hGdom n x) 2
      nlinarith only [h, sq_nonneg (‖gradient f x‖ - C*‖f x‖)]
    · exact Filter.Eventually.of_forall fun x => ((hGpoint x).norm).pow 2
  have hv : Tendsto (fun n => variance (g n) μ) atTop (𝓝 (variance f μ)) := by
    have hgn (n : ℕ) : MemLp (g n) 2 μ :=
      (hg n).continuous.memLp_of_hasCompactSupport (hgK n)
    simp_rw [variance_eq_sub (hgn _), variance_eq_sub hF]
    exact hsq.sub (hmean.pow 2)
  exact le_of_tendsto_of_tendsto (hv.const_mul m) henergy
    (Filter.Eventually.of_forall fun n => hcompact (g n) (hg n) (hgK n))

/-- V13 Eq. (three), Poincare part: the actual Gibbs probability of any
continuous m-strongly convex potential with an arbitrary specified mode,
for every C¹ real test with scalar and gradient L². No bounded upper
Hessian, Lipschitz-gradient, or C² premise on the target is required. -/
theorem gibbs_poincare_of_strongConvex {W f : E → ℝ} {m : ℝ}
    (hm : 0 < m) (hW : Continuous W) (hconv : StrongConvexOn (univ : Set E) m W)
    (x₀ : E) (hmode : ∀ x, W x₀ ≤ W x) (hf : ContDiff ℝ 1 f)
    (hF : MemLp f 2 (gibbs W)) (hDF : MemLp (gradient f) 2 (gibbs W)) :
    variance f (gibbs W) ≤ m⁻¹ * ∫ x, ‖gradient f x‖^2 ∂(gibbs W) := by
  let : IsProbabilityMeasure (gibbs W) :=
    gibbs_probability (gibbs_integrable_of_mode hm hconv hW x₀ hmode)
  have hp := poincare_of_compact_tests (gibbs W) m
    (fun _ hg hgc => gibbs_poincare_of_strongConvex_compact hm hW hconv x₀ hmode hg hgc) hf hF hDF
  rwa [← div_eq_inv_mul, le_div_iff₀ hm, mul_comm]

end

end ColdStartV13.GibbsPoincareLowerOnly
