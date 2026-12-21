import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Bounded Lipschitz tests: mollification with a.e. derivative convergence

For a smooth normalized compact bump, the derivative can be moved to
either factor: toward the bounded Lipschitz function by Rademacher and
dominated differentiation, or toward the bump by smooth convolution.
The first representation gives a.e. convergence of gradients by pinned
Mathlib's Lebesgue differentiation theorem; the second gives a global
Lipschitz bound on each individual smooth gradient.
-/
namespace ColdStartV13.BoundedLipschitzMollify
open ContinuousLinearMap MeasureTheory Filter Set
open scoped Convolution Topology NNReal BoundedContinuousFunction
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def smoothTest (μ : Measure E) (b : ContDiffBump (0:E)) (f : E → ℝ) : E → ℝ :=
  b.normed μ ⋆[lsmul ℝ ℝ, μ] f

variable {μ : Measure E} [μ.IsAddHaarMeasure]

omit [BorelSpace E] in
private theorem locallyIntegrable_bounded {F : Type*} [NormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F]
    (f : E → F) (hf : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x, ‖f x‖ ≤ M)
    [SecondCountableTopology F] :
    LocallyIntegrable f μ :=
  (locallyIntegrable_const M).mono hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs,abs_of_nonneg hM] using hb x)

theorem smoothTest_contDiff (b : ContDiffBump (0:E)) (f : E →ᵇ ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothTest μ b f) :=
  b.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) b.contDiff_normed
    (locallyIntegrable_bounded f f.continuous.measurable (norm_nonneg _) f.norm_coe_le_norm)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem integrable_kernel_bounded {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F]
    {u : E → ℝ} (hu : Integrable u μ) (f : E → F) (hf : Measurable f)
    (M : ℝ) (hb : ∀ x, ‖f x‖ ≤ M) :
    Integrable (fun y => u y • f y) (μ : Measure E) := by
  refine (hu.norm.mul_const M).mono' (hu.aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hb y) (norm_nonneg _)

theorem smoothTest_norm_le (b : ContDiffBump (0:E)) (f : E →ᵇ ℝ) (x : E) :
    ‖smoothTest μ b f x‖ ≤ ‖f‖ := by
  change ‖∫ y, b.normed μ y • f (x-y) ∂μ‖ ≤ _
  refine (norm_integral_le_of_norm_le (b.integrable_normed.mul_const ‖f‖)
    (Filter.Eventually.of_forall fun y => ?_)).trans_eq ?_
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (b.nonneg_normed y)]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm (x-y)) (b.nonneg_normed y)
  · rw [integral_mul_const,b.integral_normed,one_mul]

theorem smoothTest_lipschitz (b : ContDiffBump (0:E)) (f : E →ᵇ ℝ) {K : ℝ≥0}
    (hf : LipschitzWith K f) : LipschitzWith K (smoothTest μ b f) := by
  refine LipschitzWith.of_dist_le_mul fun x z => ?_
  rw [dist_eq_norm,dist_eq_norm]
  have HI (x : E) : Integrable (fun y => b.normed μ y • f (x-y)) μ :=
    integrable_kernel_bounded b.integrable_normed _ (f.continuous.measurable.comp (measurable_const.sub measurable_id))
      ‖f‖ (fun y => f.norm_coe_le_norm (x-y))
  change ‖(∫ y, b.normed μ y • f (x-y) ∂μ)-(∫ y, b.normed μ y • f (z-y) ∂μ)‖ ≤ _
  rw [← integral_sub (HI x) (HI z)]
  refine (norm_integral_le_of_norm_le (b.integrable_normed.mul_const ((K:ℝ)*‖x-z‖))
    (Filter.Eventually.of_forall fun y => ?_)).trans_eq ?_
  · rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (b.nonneg_normed y)]
    apply mul_le_mul_of_nonneg_left _ (b.nonneg_normed y)
    have hh := hf.dist_le_mul (x-y) (z-y)
    rw [dist_eq_norm,dist_eq_norm,sub_sub_sub_cancel_right] at hh
    exact hh
  · rw [integral_mul_const,b.integral_normed,one_mul]

/-- The Fréchet derivative is the normalized bump convolution of the original
a.e. Fréchet derivative. -/
theorem fderiv_smoothTest_eq (b : ContDiffBump (0:E)) (f : E →ᵇ ℝ) {K : ℝ≥0}
    (hf : LipschitzWith K f) (x : E) :
    fderiv ℝ (smoothTest μ b f) x =
      (b.normed μ ⋆[lsmul ℝ ℝ, μ] fderiv ℝ f) x := by
  let G (z y : E) := b.normed μ y • f (z-y)
  let D (y : E) := b.normed μ y • fderiv ℝ f (x-y)
  have hDm : Measurable D := b.continuous_normed.measurable.smul
    ((measurable_fderiv ℝ f).comp (measurable_const.sub measurable_id))
  have hX : Integrable (G x) μ := integrable_kernel_bounded b.integrable_normed _
    (f.continuous.measurable.comp (measurable_const.sub measurable_id)) ‖f‖
    (fun y => f.norm_coe_le_norm (x-y))
  have hLip (y : E) : LipschitzWith (‖b.normed μ y‖₊*K) (fun z => G z y) :=
    (lipschitzWith_smul (b.normed μ y)).comp
      (LipschitzWith.of_dist_le_mul fun x z => by
        have hh := hf.dist_le_mul (x-y) (z-y)
        simpa only [dist_eq_norm, sub_sub_sub_cancel_right] using hh)
  have hs : (univ : Set E) ∈ 𝓝 x := univ_mem
  have hbd : Integrable (fun y => ‖b.normed μ y‖ * (K:ℝ)) μ :=
    b.integrable_normed.norm.mul_const _
  have hD : ∀ᵐ y ∂(μ : Measure E), HasFDerivAt (fun z => G z y) (D y) x := by
    have hA := (quasiMeasurePreserving_sub_left_of_right_invariant (μ : Measure E) x).ae
      (hf.ae_differentiableAt (μ := (μ : Measure E)))
    filter_upwards [hA] with y hy
    have hZ : HasFDerivAt (fun z => f (z-y)) (fderiv ℝ f (x-y)) x := by
      simpa only [Function.comp_apply,ContinuousLinearMap.comp_id,id_eq] using!
        hy.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)
    convert! hZ.const_mul (b.normed μ y) using 1
  have hLift : ∀ᵐ y ∂μ, LipschitzOnWith (Real.nnabs (‖b.normed μ y‖*(K:ℝ)))
      (fun z => G z y) (Set.univ : Set E) := Filter.Eventually.of_forall fun y => by
    have he : Real.nnabs (‖b.normed μ y‖ * (K:ℝ)) = ‖b.normed μ y‖₊*K := by
      apply Subtype.ext
      simp [Real.coe_nnabs]
    rw [he]
    exact (hLip y).lipschitzOnWith
  obtain ⟨-,h⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip (F := G) (F' := D) hs
    (Filter.Eventually.of_forall fun z =>
      (b.continuous_normed.measurable.smul (f.continuous.measurable.comp
        (measurable_const.sub measurable_id))).aestronglyMeasurable)
    hX hDm.aestronglyMeasurable hLift hbd hD
  exact h.fderiv

private theorem fderiv_smoothTest_other (b : ContDiffBump (0:E)) (f : E →ᵇ ℝ) (x : E) :
    fderiv ℝ (smoothTest μ b f) x = ∫ y, f (x-y) • fderiv ℝ (b.normed μ) y ∂μ := by
  have hS := (b.hasCompactSupport_normed (μ := μ)).hasFDerivAt_convolution_left (lsmul ℝ ℝ)
    (b.contDiff_normed (μ := μ) (n := 1))
    (locallyIntegrable_bounded (μ := μ) f f.continuous.measurable (norm_nonneg _) f.norm_coe_le_norm) x
  change fderiv ℝ (b.normed μ ⋆[lsmul ℝ ℝ, μ] f) x = _
  rw [hS.fderiv]
  change (∫ y, ((lsmul ℝ ℝ).precompL E) (fderiv ℝ (b.normed μ) y) (f (x-y)) ∂μ) = _
  congr 1
  funext y
  ext z
  simp [lsmul_apply,smul_eq_mul,mul_comm]

theorem fderiv_smoothTest_lipschitz (b : ContDiffBump (0:E)) (f : E →ᵇ ℝ) {K : ℝ≥0}
    (hf : LipschitzWith K f) : ∃ A : ℝ≥0, LipschitzWith A (fderiv ℝ (smoothTest μ b f)) := by
  let B := fderiv ℝ (b.normed (μ : Measure E))
  have hBc : Continuous B := b.contDiff_normed.continuous_fderiv (n := 1) one_ne_zero
  have hBi : Integrable B μ := hBc.integrable_of_hasCompactSupport (b.hasCompactSupport_normed.fderiv ℝ)
  let A : ℝ := (K:ℝ) * ∫ y, ‖B y‖ ∂μ
  have hA : 0 ≤ A := mul_nonneg K.coe_nonneg (integral_nonneg fun _ => norm_nonneg _)
  refine ⟨⟨A,hA⟩, LipschitzWith.of_dist_le_mul fun x z => ?_⟩
  have HI (x : E) : Integrable (fun y => f (x-y) • B y) μ := by
    refine (hBi.norm.const_mul ‖f‖).mono'
      ((f.continuous.measurable.comp (measurable_const.sub measurable_id)).smul hBc.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm (x-y)) (norm_nonneg _)
  rw [dist_eq_norm,dist_eq_norm,fderiv_smoothTest_other,fderiv_smoothTest_other]
  change ‖(∫ y, f (x-y) • B y ∂μ)-(∫ y, f (z-y) • B y ∂μ)‖ ≤ A*‖x-z‖
  rw [← integral_sub (HI x) (HI z)]
  refine (norm_integral_le_of_norm_le (hBi.norm.const_mul ((K:ℝ)*‖x-z‖))
    (Filter.Eventually.of_forall fun y => ?_)).trans_eq ?_
  · rw [← sub_smul,norm_smul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hh := hf.dist_le_mul (x-y) (z-y)
    rwa [dist_eq_norm,dist_eq_norm,sub_sub_sub_cancel_right] at hh
  · rw [integral_const_mul]
    dsimp [A]
    ring

/-- Smooth bounded tests approximating the original test and its derivative,
with uniform bounds and globally Lipschitz approximating derivatives. -/
theorem exists_smooth_approximation (f : E →ᵇ ℝ) {K : ℝ≥0} (hf : LipschitzWith K f) :
    ∃ g : ℕ → E → ℝ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (g n)) ∧
      (∀ n x, ‖g n x‖ ≤ ‖f‖) ∧ (∀ n, LipschitzWith K (g n)) ∧
      (∀ n, ∃ A : ℝ≥0, LipschitzWith A (fderiv ℝ (g n))) ∧
      (∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) ∧
      ∀ᵐ x ∂(μ : Measure E), Tendsto (fun n => fderiv ℝ (g n) x) atTop (𝓝 (fderiv ℝ f x)) := by
  let r (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hp (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let b (n : ℕ) : ContDiffBump (0:E) := ⟨r n/2, r n, half_pos (hp n), half_lt_self (hp n)⟩
  have hr : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let g (n : ℕ) := smoothTest μ (b n) f
  refine ⟨g,fun n => smoothTest_contDiff (b n) f,fun n => smoothTest_norm_le (b n) f,
    fun n => smoothTest_lipschitz (b n) f hf,fun n => fderiv_smoothTest_lipschitz (b n) f hf,?_,?_⟩
  · intro x
    exact ContDiffBump.convolution_tendsto_right_of_continuous (μ := μ) hr f.continuous x
  · have hD : LocallyIntegrable (fderiv ℝ f) (μ : Measure E) :=
      locallyIntegrable_bounded _ (measurable_fderiv ℝ f) K.coe_nonneg
        (fun x => norm_fderiv_le_of_lipschitz ℝ hf)
    filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hr
      (K := 2) (Filter.Eventually.of_forall fun n => by dsimp [b]; linarith) hD] with x hx
    simpa only [g,fderiv_smoothTest_eq _ _ hf] using hx

end
end ColdStartV13.BoundedLipschitzMollify
