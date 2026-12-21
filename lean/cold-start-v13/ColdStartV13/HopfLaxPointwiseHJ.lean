import ColdStartV13.HopfLaxGeometry
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Pointwise Hamilton–Jacobi at spatial differentiability points

A minimizer provides the spatial derivative through the contact
condition. The resulting uniqueness gives continuity of minimizing points
in the time parameter, hence the exact temporal derivative.
-/
namespace ColdStartV13.HopfLaxPointwiseHJ
open Set Filter Topology MeasureTheory
open ColdStartV13.TransportFromLSI ColdStartV13.HopfLaxGeometry
open scoped BoundedContinuousFunction ENNReal NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E]

section Contact
variable [InnerProductSpace ℝ E]

theorem hasFDerivAt_hopfKernel_pos (f : E →ᵇ ℝ) {t : ℝ} (ht : 0 < t) (x y : E) :
    HasFDerivAt (fun z => hopfKernel f t z y) (t⁻¹ • innerSL ℝ (x-y)) x := by
  have h := ((((hasFDerivAt_id x).sub_const y).norm_sq).const_mul ((2*t)⁻¹)).add_const (f y)
  convert h using 1
  · ext z
    simp only [hopfKernel,halfQuadraticCost]
    field_simp
    simp [add_comm]
  · ext z
    simp [ContinuousLinearMap.comp_id]
    field_simp

theorem fderiv_eq_of_minimizer (f : E →ᵇ ℝ) {t : ℝ} (ht : 0 < t) {x y : E}
    (hd : DifferentiableAt ℝ (hopfLaxAt f t) x) (hy : hopfKernel f t x y = hopfLaxAt f t x) :
    fderiv ℝ (hopfLaxAt f t) x = t⁻¹ • innerSL ℝ (x-y) := by
  have hmin : IsMinOn (fun z => hopfKernel f t z y-hopfLaxAt f t z) Set.univ x := by
    refine isMinOn_iff.mpr fun z _ => ?_
    rw [hy, sub_self, sub_nonneg]
    exact hopfLaxAt_le_kernel f ht z y
  have hzero := (hmin.isLocalMin (by simp)).fderiv_eq_zero
  change fderiv ℝ ((fun z => hopfKernel f t z y) - hopfLaxAt f t) x = 0 at hzero
  rw [((hasFDerivAt_hopfKernel_pos f ht x y).sub hd.hasFDerivAt).fderiv, sub_eq_zero] at hzero
  exact hzero.symm

theorem minimizer_unique_of_differentiable (f : E →ᵇ ℝ) {t : ℝ} (ht : 0 < t) {x y z : E}
    (hd : DifferentiableAt ℝ (hopfLaxAt f t) x)
    (hy : hopfKernel f t x y = hopfLaxAt f t x) (hz : hopfKernel f t x z = hopfLaxAt f t x) :
    y = z := by
  have hh := (fderiv_eq_of_minimizer f ht hd hy).symm.trans (fderiv_eq_of_minimizer f ht hd hz)
  have ha := congrArg (fun v : E →L[ℝ] ℝ => t • v) hh
  simp only [smul_smul, mul_inv_cancel₀ ht.ne', one_smul, innerSL_inj, sub_right_inj] at ha
  exact ha

end Contact

private theorem argmin_dist_bound (f : E →ᵇ ℝ) {t B : ℝ} (ht : 0 < t) (htB : t ≤ B)
    (x y : E) (hy : hopfKernel f t x y = hopfLaxAt f t x) :
    y ∈ Metric.closedBall x (Real.sqrt (4*B*‖f‖)) := by
  have hs := hopfKernel_dist_sq_le f ht x y (hy.le.trans (hopfLaxAt_le_self f ht x))
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
  apply nonneg_le_nonneg_of_sq_le_sq (Real.sqrt_nonneg _)
  rw [← pow_two, ← pow_two, Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) (ht.le.trans htB)) (norm_nonneg _))]
  exact hs.trans (by gcongr)

private theorem cost_bdd_on_ball (f : E →ᵇ ℝ) {B : ℝ} (hB : 0 ≤ B) {x y : E}
    (hy : y ∈ Metric.closedBall x (Real.sqrt (4*B*‖f‖))) :
    halfQuadraticCost x y ≤ 2*B*‖f‖ := by
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hy
  have hh := pow_le_pow_left₀ (norm_nonneg _) hy 2
  rw [Real.sq_sqrt (by positivity)] at hh
  unfold halfQuadraticCost
  nlinarith only [hh]

private theorem stable_unique_minimizer [ProperSpace E]
    (f : E →ᵇ ℝ) {t : ℝ} (ht : 0 < t) {x y₀ : E}
    (hy₀ : hopfKernel f t x y₀ = hopfLaxAt f t x)
    (huniq : ∀ y, hopfKernel f t x y = hopfLaxAt f t x → y = y₀)
    (Y : ℝ → E) (hY : ∀ s, 0 < s → hopfKernel f s x (Y s) = hopfLaxAt f s x) :
    Tendsto Y (𝓝 t) (𝓝 y₀) := by
  let B := 2*t
  let R := Real.sqrt (4*B*‖f‖)
  let D := 2*B*‖f‖
  have hB : 0 < B := by dsimp [B]; positivity
  have htB : t < B := by dsimp [B]; linarith only [ht]
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hnear : ∀ᶠ s in 𝓝 t, s ∈ Ioo (t/2) B := Ioo_mem_nhds (by linarith only [ht]) htB
  have hy0R : y₀ ∈ Metric.closedBall x R := argmin_dist_bound f ht htB.le x y₀ hy₀
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K := Metric.closedBall x R \ Metric.ball y₀ ε
  have hK : IsCompact K := (isCompact_closedBall x R).diff Metric.isOpen_ball
  by_cases hkn : K.Nonempty
  · have hc : Continuous (hopfKernel f t x) := f.continuous.add (by unfold halfQuadraticCost; fun_prop)
    obtain ⟨z,hz,hzmin⟩ := hK.exists_isMinOn hkn hc.continuousOn
    let δ := hopfKernel f t x z - hopfKernel f t x y₀
    have hδ : 0 < δ := by
      have hle : hopfKernel f t x y₀ ≤ hopfKernel f t x z := hy₀.le.trans (hopfLaxAt_le_kernel f ht x z)
      apply sub_pos.mpr
      refine lt_of_le_of_ne hle fun he => ?_
      have h : z = y₀ := huniq z (he.symm.trans hy₀)
      exact hz.2 (h ▸ Metric.mem_ball_self hε)
    have hcoef : ∀ᶠ s in 𝓝 t, |1/t-1/s| *(2*D) < δ := by
      have H : ContinuousAt (fun s : ℝ => |1/t-1/s| *(2*D)) t :=
        ((continuousAt_const.sub (continuousAt_const.div continuousAt_id ht.ne')).abs).mul continuousAt_const
      exact H (Iio_mem_nhds (show |1/t-1/t| *(2*D) < δ by simpa using hδ))
    filter_upwards [hnear,hcoef] with s hs hc
    have hs0 : 0 < s := (half_pos ht).trans hs.1
    have hysR : Y s ∈ Metric.closedBall x R := argmin_dist_bound f hs0 hs.2.le _ _ (hY s hs0)
    by_contra! hdist
    have hmem : Y s ∈ K := ⟨hysR, fun h => (not_lt_of_ge hdist) h⟩
    have hmin := isMinOn_iff.mp hzmin (Y s) hmem
    have hopt : hopfKernel f s x (Y s) ≤ hopfKernel f s x y₀ :=
      (hY s hs0).le.trans (hopfLaxAt_le_kernel f hs0 x y₀)
    have H (y : E) (hy : y ∈ Metric.closedBall x R) :
        |hopfKernel f t x y - hopfKernel f s x y| ≤ D*|1/t-1/s| := by
      have hh : hopfKernel f t x y - hopfKernel f s x y =
          halfQuadraticCost x y * (1/t-1/s) := by
        dsimp [hopfKernel, div_eq_mul_inv]
        ring
      rw [hh, abs_mul, abs_of_nonneg (by unfold halfQuadraticCost; positivity)]
      exact mul_le_mul_of_nonneg_right (cost_bdd_on_ball f hB.le hy) (abs_nonneg _)
    have h1 := (le_abs_self _).trans (H (Y s) hysR)
    have h2 := (neg_le_abs _).trans (H y₀ hy0R)
    dsimp only [δ] at hc
    linarith only [h1,h2,hopt,hmin,hc, show |1/t-1/s| *(2*D) = 2*(D*|1/t-1/s|) by ring]
  · filter_upwards [hnear] with s hs
    have hs0 : 0 < s := (half_pos ht).trans hs.1
    have hysR : Y s ∈ Metric.closedBall x R := argmin_dist_bound f hs0 hs.2.le _ _ (hY s hs0)
    by_contra! hdist
    exact hkn ⟨Y s,hysR,fun h => (not_lt_of_ge hdist) h⟩

section HJ
variable [InnerProductSpace ℝ E] [ProperSpace E]

/-- At each positive time, spatial differentiability implies the strong
pointwise time derivative with the exact quadratic Hamiltonian. -/
theorem hasDerivAt_hopfLax_eq (f : E →ᵇ ℝ) {t : ℝ} (ht : 0 < t)
    (x : E) (hd : DifferentiableAt ℝ (hopfLaxAt f t) x) :
    HasDerivAt (fun s => hopfLaxAt f s x) (-(‖fderiv ℝ (hopfLaxAt f t) x‖^2)/2) t := by
  classical
  obtain ⟨y₀,hy₀⟩ := hopfKernel_minimum f ht x
  let Y (s : ℝ) := if hs : 0 < s then Classical.choose (hopfKernel_minimum f hs x) else x
  have hY (s : ℝ) (hs : 0 < s) : hopfKernel f s x (Y s) = hopfLaxAt f s x := by
    simpa only [Y, dite_eq_left hs] using Classical.choose_spec (hopfKernel_minimum f hs x)
  have hT := stable_unique_minimizer f ht hy₀
    (fun _ hz => minimizer_unique_of_differentiable f ht hd hz hy₀) Y hY
  let C := halfQuadraticCost x
  have hC : Continuous C := by unfold C halfQuadraticCost; fun_prop
  have htgt : -(‖fderiv ℝ (hopfLaxAt f t) x‖^2)/2 = -(C y₀)/(t*t) := by
    rw [fderiv_eq_of_minimizer f ht hd hy₀, norm_smul, innerSL_apply_norm,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ht.le)]
    dsimp only [C,halfQuadraticCost]
    field_simp
  rw [htgt,hasDerivAt_iff_tendsto_slope]
  have hU : Tendsto (fun s => -(C y₀)/(s*t)) (𝓝[≠] t) (𝓝 (-(C y₀)/(t*t))) :=
    tendsto_const_nhds.div ((continuousAt_id.mul continuousAt_const).continuousWithinAt)
      (mul_ne_zero ht.ne' ht.ne')
  have hV : Tendsto (fun s => -(C (Y s))/(s*t)) (𝓝[≠] t) (𝓝 (-(C y₀)/(t*t))) :=
    (((hC.continuousAt.tendsto.comp hT).neg).div
      (continuousAt_id.mul continuousAt_const).tendsto (mul_ne_zero ht.ne' ht.ne')).mono_left nhdsWithin_le_nhds
  have hmin := hU.min hV
  have hmax := hU.max hV
  rw [min_self] at hmin
  rw [max_self] at hmax
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax ?_ ?_
  all_goals
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht), self_mem_nhdsWithin (s := ({t}ᶜ : Set ℝ))]
      with s hs hsnt
    have hs0 : 0 < s := hs
    have hst : s ≠ t := hsnt
    have ha : hopfLaxAt f s x-hopfLaxAt f t x ≤ C y₀/s-C y₀/t := by
      have hb := hopfLaxAt_le_kernel f hs0 x y₀
      dsimp [hopfKernel] at hb hy₀
      dsimp [C]
      linarith only [hb,hy₀]
    have hb : C (Y s)/s-C (Y s)/t ≤ hopfLaxAt f s x-hopfLaxAt f t x := by
      have hb := hopfLaxAt_le_kernel f ht x (Y s)
      have hc := hY s hs0
      dsimp [hopfKernel] at hb hc
      dsimp [C]
      linarith only [hb,hc]
    have hr (y : E) : (C y/s-C y/t)/(s-t) = -(C y)/(s*t) := by field_simp; ring
    rw [slope_def_field]
    rcases lt_or_gt_of_ne hst with hlt | hgt
    · have h1 : (C y₀/s-C y₀/t)/(s-t) ≤ (hopfLaxAt f s x-hopfLaxAt f t x)/(s-t) :=
        div_le_div_of_nonpos_of_le (sub_nonpos.mpr hlt.le) ha
      have h2 : (hopfLaxAt f s x-hopfLaxAt f t x)/(s-t) ≤ (C (Y s)/s-C (Y s)/t)/(s-t) :=
        div_le_div_of_nonpos_of_le (sub_nonpos.mpr hlt.le) hb
      rw [hr] at h1 h2
      first | exact (min_le_left _ _).trans h1 | exact h2.trans (le_max_right _ _)
    · have h1 := div_le_div_of_nonneg_right hb (sub_nonneg.mpr hgt.le)
      have h2 := div_le_div_of_nonneg_right ha (sub_nonneg.mpr hgt.le)
      rw [hr] at h1 h2
      first | exact (min_le_right _ _).trans h1 | exact h2.trans (le_max_left _ _)

/-- For a law absolutely continuous with respect to Haar measure,
the exact HJ identity holds almost everywhere in space at every positive time. -/
theorem ae_hasDerivAt_hopfLax_eq [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] (q mHaar : Measure E) [mHaar.IsAddHaarMeasure]
    (hq : q ≪ mHaar) (f : E →ᵇ ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x ∂q, HasDerivAt (fun s => hopfLaxAt f s x)
      (-(‖fderiv ℝ (hopfLaxAt f t) x‖^2)/2) t := by
  obtain ⟨L,hL⟩ := hopfLax_spatial_lipschitz f ht
  filter_upwards [hq.ae_le (hL.ae_differentiableAt (μ := mHaar))] with x hx
  exact hasDerivAt_hopfLax_eq f ht x hx

end HJ
end
end ColdStartV13.HopfLaxPointwiseHJ
