import ColdStartV13.GaussianObservationTwo
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
open MeasureTheory Real Set Metric
open scoped ENNReal
namespace ColdStartV13.VisitFreshPullback
noncomputable section
section ChangeOfVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The fixed-center manuscript log Jacobian, with source density p and output
reference density q relative to the same Haar measure. -/
def chartLog (p q : E → ℝ) (Θ : E ≃ᵐ E) (D : E → E →L[ℝ] E) (a : E) : ℝ :=
  log (p a / (q (Θ a) * (D a).det))

theorem pullback_eq_withDensity (v : Measure E) [v.IsAddHaarMeasure]
    (p q : E → ℝ) (Θ : E ≃ᵐ E) (D : E → E →L[ℝ] E)
    (hΘ : ∀ x, HasFDerivAt Θ (D x) x)
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x) (hD : ∀ x, 0 < (D x).det)
    (hpm : Measurable p) (hj : Measurable (chartLog p q Θ D)) :
    (v.withDensity (fun x => ENNReal.ofReal (q x))).map Θ.symm =
      (v.withDensity (fun x => ENNReal.ofReal (p x))).withDensity
        (fun x => ENNReal.ofReal (exp (-chartLog p q Θ D x))) := by
  ext s hs
  rw [Θ.symm.map_apply, ← Θ.image_eq_preimage_symm,
    withDensity_apply _ (Θ.measurableSet_image.mpr hs), withDensity_apply _ hs,
    setLIntegral_withDensity_eq_setLIntegral_mul v hpm.ennreal_ofReal (show Measurable (fun x => ENNReal.ofReal (exp (-chartLog p q Θ D x))) from hj.neg.exp.ennreal_ofReal) hs,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul v hs
      (fun x _ => (hΘ x).hasFDerivWithinAt) Θ.injective.injOn]
  apply lintegral_congr
  intro x
  have hp' := hp x
  have hq' := hq (Θ x)
  have hD' := hD x
  simp only [Pi.mul_apply, chartLog, abs_of_pos hD', exp_neg,
    exp_log (div_pos hp' (mul_pos hq' hD'))]
  rw [← ENNReal.ofReal_mul hD'.le, ← ENNReal.ofReal_mul hp'.le]
  congr 1
  field_simp

theorem pullback_log_expectation (v : Measure E) [v.IsAddHaarMeasure]
    (p q : E → ℝ) (Θ : E ≃ᵐ E) (D : E → E →L[ℝ] E)
    (hΘ : ∀ x, HasFDerivAt Θ (D x) x)
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x) (hD : ∀ x, 0 < (D x).det)
    (hpm : Measurable p) (hj : Measurable (chartLog p q Θ D)) (f : E → ℝ) :
    (∫ x, f x * exp (-chartLog p q Θ D x) ∂v.withDensity (fun x => ENNReal.ofReal (p x))) =
    ∫ x, f x ∂(v.withDensity (fun x => ENNReal.ofReal (q x))).map Θ.symm := by
  rw [pullback_eq_withDensity v p q Θ D hΘ hp hq hD hpm hj,
    integral_withDensity_eq_integral_toReal_smul (show Measurable (fun x => ENNReal.ofReal (exp (-chartLog p q Θ D x))) from hj.neg.exp.ennreal_ofReal)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) f]
  apply integral_congr_ae
  filter_upwards with x
  simp [ENNReal.toReal_ofReal (exp_pos _).le, mul_comm]

end ChangeOfVariables
/-- Combining a positive reference on volume with a positive smooth weight. -/
theorem native_weighted_pullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (v : Measure E) [v.IsAddHaarMeasure] (γ ν : Measure E) (p w : E → ℝ)
    (hγ : γ = v.withDensity (fun x => ENNReal.ofReal (p x)))
    (hν : ν = γ.withDensity (fun x => ENNReal.ofReal (w x)))
    (hp : ∀ x, 0 < p x) (hw : ∀ x, 0 < w x) (hpm : Measurable p) (hwm : Measurable w)
    (Θ : E ≃ᵐ E) (D : E → E →L[ℝ] E) (hΘ : ∀ x, HasFDerivAt Θ (D x) x)
    (hD : ∀ x, 0 < (D x).det) (hDm : Measurable (fun x => (D x).det)) :
    ν.map Θ.symm = γ.withDensity (fun x => ENNReal.ofReal
      (exp (-chartLog p (fun y => p y*w y) Θ D x))) := by
  have hn : ν = v.withDensity (fun y => ENNReal.ofReal (p y*w y)) := by
    rw [hν,hγ, ← withDensity_mul v hpm.ennreal_ofReal hwm.ennreal_ofReal]
    congr 1
    funext y
    exact (ENNReal.ofReal_mul (hp y).le).symm
  have hm : Measurable (chartLog p (fun y => p y*w y) Θ D) := by
    exact (hpm.div (((hpm.mul hwm).comp Θ.measurable).mul hDm)).log
  rw [hn,hγ]
  exact pullback_eq_withDensity v p _ Θ D hΘ hp (fun x => mul_pos (hp x) (hw x)) hD hpm hm
section Observation
open ProbabilityTheory GaussianPosterior GaussianObservation GaussianObservationTwo
open private measurable_normalizer pos_normalizer from ColdStartV13.GaussianObservation
open private measurable_backProjection from ColdStartV13.GaussianObservationTwo
open Reuse.Samplinglib.IsotropicGaussianDensity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def gaussianPDF' (z : E) : ℝ := prefactor E 1 * weight 1 0 z

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem gaussianPDF'_pos (z : E) : 0 < gaussianPDF' z := by
  unfold gaussianPDF' prefactor weight
  positivity

omit [FiniteDimensional ℝ E] in
private theorem gaussianPDF'_meas : Measurable (gaussianPDF' (E := E)) := by
  unfold gaussianPDF' weight
  fun_prop

private theorem std_eq_vol : stdGaussian E = (volume : Measure E).withDensity
    (fun z => ENNReal.ofReal (gaussianPDF' z)) := by
  have h := map_sqrt_smul_stdGaussian_eq_withDensity (E := E) 1 zero_lt_one
  have he : (fun z : E => (1:ℝ) • z) = id := by funext z; simp
  rw [Real.sqrt_one, he, Measure.map_id] at h
  simpa only [gaussianPDF',prefactor,weight,one_pow,mul_one,sub_zero] using h

def forceWeight (μ : Measure E) (x : E) (r g s : ℝ) (z : E) : ℝ :=
  (prefactor E (r*s)*normalizer μ (r*s) (shiftedCenter x r g z)) /
    (prefactor E r * normalizer μ r x)

omit [FiniteDimensional ℝ E] in
private theorem forceWeight_pos (μ : Measure E) [IsProbabilityMeasure μ] (x : E)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (g : ℝ) (z : E) :
    0 < forceWeight μ x r g s z := by
  have h₁ := pos_normalizer μ (r*s) (shiftedCenter x r g z)
  have h₂ := pos_normalizer μ r x
  unfold forceWeight prefactor
  positivity

private theorem forceWeight_meas (μ : Measure E) [IsProbabilityMeasure μ] (x : E)
    (r g s : ℝ) : Measurable (forceWeight μ x r g s) := by
  have hm := measurable_normalizer μ (r*s)
  unfold forceWeight shiftedCenter
  fun_prop

theorem scalar_observation_pullback (μ : Measure E) [IsProbabilityMeasure μ] (x : E)
    {r s : ℝ} (g : ℝ) (hr : 0 < r) (hs : 0 < s) (hvar : s^2+g^2=1)
    (Θ : E ≃ᵐ E) (D : E → E →L[ℝ] E) (hΘ : ∀ z, HasFDerivAt Θ (D z) z)
    (hD : ∀ z, 0 < (D z).det) (hDm : Measurable (fun z => (D z).det)) :
    ((linearObservationJoint μ x r g s).fst).map Θ.symm = (stdGaussian E).withDensity
      (fun z => ENNReal.ofReal (exp (-chartLog gaussianPDF'
        (fun y => gaussianPDF' y*forceWeight μ x r g s y) Θ D z))) :=
  native_weighted_pullback (volume : Measure E) (stdGaussian E) (linearObservationJoint μ x r g s).fst gaussianPDF' (forceWeight μ x r g s) std_eq_vol
    (linearObservation_marginal μ x g hr hs hvar) gaussianPDF'_pos (forceWeight_pos μ x hr hs g)
    gaussianPDF'_meas (forceWeight_meas μ x r g s) Θ D hΘ hD hDm
def gaussianPairPDF (z : E×E) : ℝ := gaussianPDF' z.1* gaussianPDF' z.2

def pairForceWeight (μ : Measure E) (x : E) (r g₁ g₂ : ℝ) (z : E×E) : ℝ :=
  forceWeight μ x r (gainNorm g₁ g₂) (noiseScale g₁ g₂) (backProjection g₁ g₂ z)

theorem pair_observation_pullback (μ : Measure E) [IsProbabilityMeasure μ] (x : E)
    {r g₁ g₂ : ℝ} (hr : 0 < r) (hg : g₁^2 + g₂^2 < 1)
    (Θ : (E×E) ≃ᵐ (E×E)) (D : (E×E) → (E×E) →L[ℝ] (E×E))
    (hΘ : ∀ z, HasFDerivAt Θ (D z) z) (hD : ∀ z, 0 < (D z).det)
    (hDm : Measurable (fun z => (D z).det)) :
    ((pairObservationJoint μ x r g₁ g₂).fst).map Θ.symm =
      ((stdGaussian E).prod (stdGaussian E)).withDensity
      (fun z => ENNReal.ofReal (exp (-chartLog gaussianPairPDF
        (fun y => gaussianPairPDF y*pairForceWeight μ x r g₁ g₂ y) Θ D z))) := by
  let v : Measure E := volume
  have hγ : (stdGaussian E).prod (stdGaussian E) = (v.prod v).withDensity
      (fun z => ENNReal.ofReal (gaussianPairPDF z)) := by
    rw [std_eq_vol,prod_withDensity (μ := v) (ν := v) gaussianPDF'_meas.ennreal_ofReal
      gaussianPDF'_meas.ennreal_ofReal]
    congr 1
    funext z
    exact (ENNReal.ofReal_mul (gaussianPDF'_pos z.1).le).symm
  have hs : 0 < noiseScale g₁ g₂ := by
    unfold noiseScale gainNorm
    rw [Real.sq_sqrt (by positivity)]
    exact Real.sqrt_pos.mpr (sub_pos.mpr hg)
  have hpm : Measurable (gaussianPairPDF (E := E)) :=
    (gaussianPDF'_meas.comp measurable_fst).mul (gaussianPDF'_meas.comp measurable_snd)
  have hwm : Measurable (pairForceWeight μ x r g₁ g₂) :=
    (forceWeight_meas μ x r (gainNorm g₁ g₂) (noiseScale g₁ g₂)).comp (measurable_backProjection g₁ g₂)
  exact native_weighted_pullback (v.prod v) ((stdGaussian E).prod (stdGaussian E)) (pairObservationJoint μ x r g₁ g₂).fst gaussianPairPDF (pairForceWeight μ x r g₁ g₂) hγ (pairObservation_marginal μ x hr hg)
    (fun z => mul_pos (gaussianPDF'_pos z.1) (gaussianPDF'_pos z.2))
    (fun z => forceWeight_pos μ x hr hs _ _) hpm hwm Θ D hΘ hD hDm
end Observation
section Gradient
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem logDiff_le_of_grad_linear (j : E → ℝ) (hd : Differentiable ℝ j)
    {C : ℝ} (hC : 0 ≤ C) (hgrad : ∀ z, ‖fderiv ℝ j z‖ ≤ C * (1+‖z‖)) (x y : E) :
    |j x - j y| ≤ (C*(1+‖x‖+‖y‖))*‖x-y‖ := by
  let r : ℝ := ‖x‖+‖y‖
  have hx : x ∈ closedBall (0 : E) r := mem_closedBall_zero_iff.mpr (by dsimp [r]; linarith [norm_nonneg y])
  have hy : y ∈ closedBall (0 : E) r := mem_closedBall_zero_iff.mpr (by dsimp [r]; linarith [norm_nonneg x])
  have hb : ∀ z ∈ closedBall (0 : E) r, ‖fderiv ℝ j z‖ ≤ C*(1+‖x‖+‖y‖) := by
    intro z hz
    have h := mem_closedBall_zero_iff.mp hz
    dsimp [r] at h
    exact (hgrad z).trans (mul_le_mul_of_nonneg_left (by linarith) hC)
  simpa only [Real.norm_eq_abs] using
    (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_fderiv_le (fun z _ => hd z) hb hy hx
end Gradient
section Coupling
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {κ : Measure Ω} [IsFiniteMeasure κ]

omit [MeasurableSpace E] [BorelSpace E] in
theorem integrable_log_of_L2 (j : E → ℝ) (hd : Differentiable ℝ j) {C : ℝ}
    (hC : 0 ≤ C) (hgrad : ∀ z, ‖fderiv ℝ j z‖ ≤ C * (1+‖z‖))
    (X : Ω → E) (hX : MemLp X 2 κ) : Integrable (fun a => j (X a)) κ := by
  have hw : MemLp (fun a => 1+‖X a‖) 2 κ := (memLp_const (μ := κ) (p := (2:ℝ≥0∞)) (1:ℝ)).add hX.norm
  have hg := (integrable_const (μ := κ) |j 0|).add ((hw.const_mul C).integrable_mul hX.norm)
  apply hg.mono' (hd.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable)
  filter_upwards with a
  change ‖j (X a)‖ ≤ |j 0|+(C*(1+‖X a‖))*‖X a‖
  have h := logDiff_le_of_grad_linear j hd hC hgrad (X a) 0
  simp only [norm_zero, add_zero, sub_zero] at h
  calc ‖j (X a)‖ = ‖(j (X a)-j 0)+j 0‖ := by rw [sub_add_cancel]
       _ ≤ ‖j (X a)-j 0‖ + ‖j 0‖ := norm_add_le _ _
       _ ≤ _ := by simpa [Real.norm_eq_abs, add_comm] using add_le_add_right h |j 0|

/-- Any coupling, not an assumed optimal transport plan; exactly the
second-moment cost charged in the fresh-input step. -/
theorem expectation_gap_le (j : E → ℝ) (hd : Differentiable ℝ j) {C : ℝ}
    (hC : 0 ≤ C) (hgrad : ∀ z, ‖fderiv ℝ j z‖ ≤ C * (1+‖z‖))
    (X Y : Ω → E) (hX : MemLp X 2 κ) (hY : MemLp Y 2 κ) :
    |(∫ x, j x ∂κ.map X) - ∫ y, j y ∂κ.map Y| ≤
      C * sqrt (∫ a, (1+‖X a‖+‖Y a‖)^2 ∂κ) *
        sqrt (∫ a, ‖X a-Y a‖^2 ∂κ) := by
  let w := fun a => 1+‖X a‖+‖Y a‖
  let d := fun a => ‖X a-Y a‖
  have hw : MemLp w 2 κ := ((memLp_const (μ := κ) (p := (2:ℝ≥0∞)) (1:ℝ)).add hX.norm).add hY.norm
  have hw' : MemLp w (ENNReal.ofReal (2:ℝ)) κ := by simpa using hw
  have hd' : MemLp d 2 κ := (hX.sub hY).norm
  have hd'' : MemLp d (ENNReal.ofReal (2:ℝ)) κ := by simpa using hd'
  have hiX := integrable_log_of_L2 j hd hC hgrad X hX
  have hiY := integrable_log_of_L2 j hd hC hgrad Y hY
  rw [integral_map hX.aestronglyMeasurable.aemeasurable hd.continuous.aestronglyMeasurable,
    integral_map hY.aestronglyMeasurable.aemeasurable hd.continuous.aestronglyMeasurable,
    ← integral_sub hiX hiY]
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := w) (g := d) (Filter.Eventually.of_forall (fun a => by dsimp [w]; positivity))
    (Filter.Eventually.of_forall (fun a => norm_nonneg _)) hw' hd''
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hCS
  calc
    _ ≤ ∫ a, |j (X a)-j (Y a)| ∂κ := abs_integral_le_integral_abs
    _ ≤ ∫ a, C*(w a*d a) ∂κ := by
      apply integral_mono (hiX.sub hiY).abs ((hw.integrable_mul hd').const_mul C)
      intro a
      change |j (X a)-j (Y a)| ≤ C*(w a*d a)
      simpa only [w,d,mul_assoc] using logDiff_le_of_grad_linear j hd hC hgrad (X a) (Y a)
    _ ≤ _ := by rw [integral_const_mul,mul_assoc]; exact mul_le_mul_of_nonneg_left hCS hC
end Coupling
end
end ColdStartV13.VisitFreshPullback
