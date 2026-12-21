import ColdStartV13.VisitFreshPullback
import Mathlib.MeasureTheory.Function.L2Space
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
namespace ColdStartV13.VisitFreshGaussianShift
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open VisitFreshPullback GaussianPosterior
open private std_eq_vol gaussianPDF'_meas gaussianPDF'_pos from ColdStartV13.VisitFreshPullback
def shiftRatio (h z : E) : ℝ := exp (inner ℝ z h - ‖h‖^2/2)
omit [FiniteDimensional ℝ E] in
private theorem shiftRatio_meas (h : E) : Measurable (shiftRatio h) := by
  unfold shiftRatio
  fun_prop
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem pdf_sub (h z : E) :
    gaussianPDF' (z-h) = gaussianPDF' z * shiftRatio h z := by
  unfold gaussianPDF' weight shiftRatio
  simp only [sub_zero,one_pow,mul_one]
  rw [mul_assoc, ←exp_add, norm_sub_sq_real]
  congr 2
  ring
/-- Cameron-Martin formula on the actual standard input, with no density premise. -/
theorem gaussian_map_shift (h : E) :
    (stdGaussian E).map (fun z => z+h) = (stdGaussian E).withDensity
      (fun z => ENNReal.ofReal (shiftRatio h z)) := by
  let e : E ≃ᵐ E := MeasurableEquiv.addRight h
  have hv : (volume : Measure E).map e = volume :=
    Measure.IsAddRightInvariant.map_add_right_eq_self _
  rw [std_eq_vol]
  change ((volume : Measure E).withDensity _).map e = _
  rw [Reuse.Samplinglib.RadonNikodym.measurableEquiv_map_withDensity e _
       gaussianPDF'_meas.ennreal_ofReal, hv,
      ← withDensity_mul (volume : Measure E) gaussianPDF'_meas.ennreal_ofReal
        (shiftRatio_meas h).ennreal_ofReal]
  congr 1
  funext z
  change ENNReal.ofReal (gaussianPDF' (z + -h)) = _
  rw [←sub_eq_add_neg,pdf_sub,ENNReal.ofReal_mul (gaussianPDF'_pos z).le]
  rfl
theorem integral_shiftRatio (h : E) :
    (∫ z, shiftRatio h z ∂stdGaussian E) = 1 := by
  have hi : (∫ _ : E, (1:ℝ) ∂(stdGaussian E).map (fun z => z+h)) = 1 := by
    let : IsProbabilityMeasure ((stdGaussian E).map (fun z => z+h)) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
    simp
  rw [gaussian_map_shift, integral_withDensity_eq_integral_toReal_smul
    (shiftRatio_meas h).ennreal_ofReal (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))] at hi
  simpa only [ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul,mul_one,shiftRatio] using hi
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem ratio_square (h z : E) :
    (shiftRatio h z)^2 = exp (‖h‖^2) * shiftRatio ((2:ℝ) • h) z := by
  unfold shiftRatio
  rw [sq,←exp_add,←exp_add,real_inner_smul_right,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  ring
theorem integral_shiftRatio_sq (h : E) :
    (∫ z, (shiftRatio h z)^2 ∂stdGaussian E) = exp (‖h‖^2) := by
  simp_rw [ratio_square]
  rw [integral_const_mul,integral_shiftRatio,mul_one]
/-- A translated squared error is controlled by the original fourth moment.
The factor is sharp for Cauchy–Schwarz and at most exp(1/2) on the unit ball. -/
theorem translated_second_moment (h : E) (j : E → ℝ) (hm : Measurable j)
    (h4 : Integrable (fun z => j z ^ 4) (stdGaussian E)) :
    Integrable (fun z => (j (z+h))^2) (stdGaussian E) ∧
    (∫ z, (j (z+h))^2 ∂stdGaussian E) ≤
       sqrt (∫ z, (j z)^4 ∂stdGaussian E) * sqrt (exp (‖h‖^2)) := by
  have hj : MemLp (fun z => j z ^ 2) 2 (stdGaussian E) :=
    (memLp_two_iff_integrable_sq (hm.pow_const 2).aestronglyMeasurable).2 (by
      simpa only [←pow_mul] using h4)
  have hr : MemLp (shiftRatio h) 2 (stdGaussian E) :=
    (memLp_two_iff_integrable_sq (shiftRatio_meas h).aestronglyMeasurable).2
      (.of_integral_ne_zero (by rw [integral_shiftRatio_sq]; exact (exp_pos _).ne'))
  have hfin : ∀ᵐ z ∂stdGaussian E, ENNReal.ofReal (shiftRatio h z) < ∞ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have hpos (z : E) : 0 ≤ shiftRatio h z := exp_nonneg _
  have heq : (∫ z, (j (z+h))^2 ∂stdGaussian E) = ∫ z, j z^2 * shiftRatio h z ∂stdGaussian E := by
    rw [←integral_map (φ := (fun z : E => z+h)) (f := (fun z : E => j z ^ 2))
        (by fun_prop) (hm.pow_const 2).aestronglyMeasurable, gaussian_map_shift,
        integral_withDensity_eq_integral_toReal_smul (shiftRatio_meas h).ennreal_ofReal hfin]
    simp only [ENNReal.toReal_ofReal (hpos _),smul_eq_mul,mul_comm]
  constructor
  · apply (integrable_map_measure (g := (fun z : E => j z ^ 2)) (hm.pow_const 2).aestronglyMeasurable
      (f := (fun z : E => z+h)) (by fun_prop)).1
    rw [gaussian_map_shift,integrable_withDensity_iff_integrable_smul' (shiftRatio_meas h).ennreal_ofReal hfin]
    simp only [ENNReal.toReal_ofReal (hpos _),smul_eq_mul]
    exact hr.integrable_mul hj
  · rw [heq,←integral_shiftRatio_sq h]
    have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (μ := stdGaussian E) (f := fun z => j z^2) (g := shiftRatio h)
      (Filter.Eventually.of_forall (fun z => sq_nonneg _))
      (Filter.Eventually.of_forall hpos) (by simpa using hj) (by simpa using hr)
    simpa only [Real.rpow_two,←Real.sqrt_eq_rpow,←pow_mul] using hCS
/-- A finite-difference estimate on exactly the ball between the two samples.
The Hessian does not need a global uniform bound. This is the version needed
for linearly growing chart Hessians on fresh Gaussian input. -/
theorem first_taylor_ball {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : F → ℝ) (hj : Differentiable ℝ j) (hj' : Differentiable ℝ (fderiv ℝ j))
    (a z : F) {M : ℝ}
    (hM : ∀ y ∈ Metric.closedBall a ‖z‖, ‖fderiv ℝ (fderiv ℝ j) y‖ ≤ M) :
    |j (a+z)-j a - fderiv ℝ j a z| ≤ M*‖z‖^2 := by
  let D := fderiv ℝ j a
  let φ := fun y => j y - D y
  let B := Metric.closedBall a ‖z‖
  have ha : a ∈ B := Metric.mem_closedBall_self (norm_nonneg _)
  have hz : a+z ∈ B := by simp [B,Metric.mem_closedBall,dist_eq_norm]
  have hc : Convex ℝ B := convex_closedBall _ _
  have hcap (y : F) (hy : y ∈ B) : ‖fderiv ℝ j y - D‖ ≤ M*‖z‖ := by
    have h := hc.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hj' x) hM ha hy
    have hM0 : 0 ≤ M := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ j) a)) (hM a ha)
    exact h.trans (mul_le_mul_of_nonneg_left (by simpa only [B,Metric.mem_closedBall,dist_eq_norm] using hy) hM0)
  have hφ (y : F) : HasFDerivAt φ (fderiv ℝ j y-D) y :=
    (hj y).hasFDerivAt.sub D.hasFDerivAt
  have h := hc.norm_image_sub_le_of_norm_fderiv_le (fun y _ => (hφ y).differentiableAt)
    (fun y hy => by rw [(hφ y).fderiv]; exact hcap y hy) ha hz
  simp only [φ,D,map_add,add_sub_cancel_left,Real.norm_eq_abs] at h
  convert h using 1
  · congr 1
    ring
  · ring
/-- The precise L1-to-L4 interpolation used here only needs a seventh moment.
It simultaneously proves the fourth moment is integrable. -/
theorem fourth_from_first_seventh {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (j : Ω → ℝ) (hm : Measurable j) (h1 : Integrable j μ)
    (h7 : Integrable (fun z => |j z|^7) μ) :
    Integrable (fun z => j z^4) μ ∧
    (∫ z, j z^4 ∂μ) ≤ sqrt (∫ z, |j z| ∂μ)*sqrt (∫ z, |j z|^7 ∂μ) := by
  let u := fun z => sqrt |j z|
  let v := fun z => u z*|j z|^3
  have hu (z : Ω) : (u z)^2 = |j z| := Real.sq_sqrt (abs_nonneg _)
  have hv (z : Ω) : (v z)^2 = |j z|^7 := by
    dsimp only [v]
    rw [mul_pow,hu]
    ring
  have huv (z : Ω) : u z*v z = j z^4 := by
    change u z*(u z*|j z|^3) = _
    rw [←mul_assoc,←sq,hu, ←pow_succ',←abs_pow,abs_of_nonneg (by positivity : 0 ≤ j z ^ 4)]
  have hmabs : Measurable (fun z => |j z|) := by fun_prop
  have hu2 : MemLp u 2 μ := (memLp_two_iff_integrable_sq hmabs.sqrt.aestronglyMeasurable).2
    (by change Integrable (fun z => u z^2) μ; simpa only [hu] using h1.abs)
  have hv2 : MemLp v 2 μ := (memLp_two_iff_integrable_sq (hmabs.sqrt.mul (hmabs.pow_const 3)).aestronglyMeasurable).2
    (by change Integrable (fun z => v z^2) μ; simpa only [hv] using h7)
  constructor
  · have hi : Integrable (fun z => u z*v z) μ := hu2.integrable_mul hv2
    simpa only [huv] using hi
  · have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (μ := μ) (f := u) (g := v) (Filter.Eventually.of_forall (fun z => sqrt_nonneg _))
      (Filter.Eventually.of_forall (fun z => mul_nonneg (sqrt_nonneg _) (pow_nonneg (abs_nonneg _) _)))
      (by simpa using hu2) (by simpa using hv2)
    simpa only [Real.rpow_two,←Real.sqrt_eq_rpow,huv,hu,hv] using hCS
section Pair
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
local notation "Γ" => (Measure.prod (stdGaussian E) (stdGaussian F))
local notation "P" => (E×F)
def pairRatio (h z : P) : ℝ := shiftRatio h.1 z.1 * shiftRatio h.2 z.2
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem pairMeas (h : P) : Measurable (pairRatio h) :=
  ((shiftRatio_meas h.1).comp measurable_fst).mul ((shiftRatio_meas h.2).comp measurable_snd)
theorem pair_gaussian_map_shift (h : P) :
    (Γ).map (fun z : P => z+h) = (Γ).withDensity (fun z => ENNReal.ofReal (pairRatio h z)) := by
  change (Γ).map (Prod.map (fun z : E => z+h.1) (fun z : F => z+h.2)) = _
  rw [←Measure.map_prod_map (stdGaussian E) (stdGaussian F) (by fun_prop) (by fun_prop),
      gaussian_map_shift,gaussian_map_shift,prod_withDensity (shiftRatio_meas h.1).ennreal_ofReal (shiftRatio_meas h.2).ennreal_ofReal]
  congr 1; funext z
  exact (ENNReal.ofReal_mul (exp_nonneg _)).symm
theorem pair_integral_ratio_sq (h : P) :
    (∫ z, (pairRatio h z)^2 ∂Γ) = exp (‖h.1‖^2 + ‖h.2‖^2) := by
  simp only [pairRatio,mul_pow]
  rw [integral_prod_mul (fun z => (shiftRatio h.1 z)^2) (fun z => (shiftRatio h.2 z)^2),
      integral_shiftRatio_sq,integral_shiftRatio_sq,exp_add]
/-- A translated squared error is controlled by the original fourth moment.
The factor is sharp for Cauchy–Schwarz and at most exp(1/2) on the unit ball. -/
theorem pair_translated_second_moment (h : P) (j : P → ℝ) (hm : Measurable j)
    (h4 : Integrable (fun z => j z ^ 4) Γ) :
    Integrable (fun z => (j (z+h))^2) Γ ∧
    (∫ z, (j (z+h))^2 ∂Γ) ≤
       sqrt (∫ z, (j z)^4 ∂Γ) * sqrt (exp (‖h.1‖^2+‖h.2‖^2)) := by
  have hj : MemLp (fun z => j z ^ 2) 2 Γ :=
    (memLp_two_iff_integrable_sq (hm.pow_const 2).aestronglyMeasurable).2 (by
      simpa only [←pow_mul] using h4)
  have hr : MemLp (pairRatio h) 2 Γ :=
    (memLp_two_iff_integrable_sq (pairMeas h).aestronglyMeasurable).2
      (.of_integral_ne_zero (by rw [pair_integral_ratio_sq]; exact (exp_pos _).ne'))
  have hfin : ∀ᵐ z ∂Γ, ENNReal.ofReal (pairRatio h z) < ∞ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have hpos (z : P) : 0 ≤ pairRatio h z := mul_nonneg (exp_nonneg _) (exp_nonneg _)
  have heq : (∫ z, (j (z+h))^2 ∂Γ) = ∫ z, j z^2 * pairRatio h z ∂Γ := by
    rw [←integral_map (φ := (fun z : P => z+h)) (f := (fun z : P => j z ^ 2))
        (by fun_prop) (hm.pow_const 2).aestronglyMeasurable, pair_gaussian_map_shift,
        integral_withDensity_eq_integral_toReal_smul (pairMeas h).ennreal_ofReal hfin]
    simp only [ENNReal.toReal_ofReal (hpos _),smul_eq_mul,mul_comm]
  constructor
  · apply (integrable_map_measure (g := (fun z : P => j z ^ 2)) (hm.pow_const 2).aestronglyMeasurable
      (f := (fun z : P => z+h)) (by fun_prop)).1
    rw [pair_gaussian_map_shift,integrable_withDensity_iff_integrable_smul' (pairMeas h).ennreal_ofReal hfin]
    simp only [ENNReal.toReal_ofReal (hpos _),smul_eq_mul]
    exact hr.integrable_mul hj
  · rw [heq,←pair_integral_ratio_sq h]
    have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (μ := Γ) (f := fun z => j z^2) (g := pairRatio h)
      (Filter.Eventually.of_forall (fun z => sq_nonneg _))
      (Filter.Eventually.of_forall hpos) (by simpa using hj) (by simpa using hr)
    simpa only [Real.rpow_two,←Real.sqrt_eq_rpow,←pow_mul] using hCS
end Pair
/-- The Gaussian fresh Taylor step in energy form, simultaneously valid
for joint center and tape directions. Values at the displaced centers/tapes
are the two endpoint inputs; only an actual Hessian bound along their
connecting ball is needed. -/
theorem finite_difference_energy {Ω G : Type*} [MeasurableSpace Ω] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (μ : Measure Ω) (j : G→ℝ) (hj : Differentiable ℝ j) (h₂ : Differentiable ℝ (fderiv ℝ j))
    (Y : Ω→G) (hY : Measurable Y) (v : G) (hv : ‖v‖≤1) {t : ℝ} (ht : 0<t)
    (M : Ω→ℝ) (hM : ∀ a y, y ∈ Metric.closedBall (Y a) ‖t • v‖ → ‖fderiv ℝ (fderiv ℝ j) y‖ ≤ M a)
    (hm : Integrable (fun z => (M z)^2) μ)
    (h₁ : Integrable (fun z => (j (Y z))^2) μ) (h₃ : Integrable (fun z => (j (Y z+t • v))^2) μ) :
    t^2*(∫ z, (fderiv ℝ j (Y z) v)^2 ∂μ) ≤
      3*((∫ z, (j (Y z))^2 ∂μ)+(∫ z, (j (Y z+t • v))^2 ∂μ)+ t^4*(∫ z, (M z)^2 ∂μ)) := by
  let d := fun a => fderiv ℝ j (Y a) v
  let A := fun a => j (Y a+t • v)
  let B := fun a => j (Y a)
  have hp (a : Ω) : 0 ≤ M a := (norm_nonneg (fderiv ℝ (fderiv ℝ j) (Y a))).trans
    (hM a (Y a) (Metric.mem_closedBall_self (norm_nonneg _)))
  have htv : ‖t • v‖ ≤ t := by
    rw [norm_smul,Real.norm_of_nonneg ht.le]
    simpa using mul_le_mul_of_nonneg_left hv ht.le
  have hmain (a : Ω) : t^2*(d a)^2 ≤ 3*((B a)^2+(A a)^2+t^4*(M a)^2) := by
    have h := first_taylor_ball j hj h₂ (Y a) (t • v) (hM a)
    rw [map_smul,smul_eq_mul] at h
    change |A a-B a-t*d a| ≤ _ at h
    have hm' : |A a-B a-t*d a| ≤ M a*t^2 := h.trans
      (mul_le_mul_of_nonneg_left (by nlinarith only [htv,ht.le,norm_nonneg (t • v),sq_nonneg (‖t • v‖-t)]) (hp a))
    have hu : (A a-B a-t*d a)^2 ≤ (M a*t^2)^2 := by
      rw [←sq_abs (A a-B a-t*d a)]
      exact pow_le_pow_left₀ (abs_nonneg _) hm' 2
    nlinarith only [hu,sq_nonneg (A a+B a),sq_nonneg (2*A a-B a-t*d a),sq_nonneg (A a-2*B a-t*d a)]
  have hmaj : Integrable (fun a => 3*((B a)^2+(A a)^2+t^4*(M a)^2)) μ :=
    ((h₁.add h₃).add (hm.const_mul (t^4))).const_mul (3:ℝ)
  have hdm : Measurable d := ((h₂.continuous.clm_apply continuous_const).measurable.comp hY)
  have hdi : Integrable (fun a => t^2*(d a)^2) μ :=
    hmaj.mono' (measurable_const.mul (hdm.pow_const 2)).aestronglyMeasurable (by
      filter_upwards with a; rw [Real.norm_of_nonneg (by positivity : 0 ≤ t^2*(d a)^2)]; exact hmain a)
  have h := integral_mono hdi hmaj hmain
  have hba : Integrable (fun z => B z^2+A z^2) μ := h₁.add h₃
  have htm : Integrable (fun z => t^4*(M z)^2) μ := hm.const_mul _
  rw [integral_const_mul,integral_const_mul,integral_add hba htm,
    integral_add (show Integrable (fun z => B z^2) μ from h₁) (show Integrable (fun z => A z^2) μ from h₃),integral_const_mul] at h
  exact h
private local instance : NormedAddCommGroup ((E×E)→L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ ((E×E)→L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
/-- At fixed x compare j(x,A) to j(x+t vₓ,A+t vₐ). Both small value inputs
are genuine *unshifted* Gaussian moments at the two centers; no translated
error or derivative-smallness assumption occurs. -/
theorem scalar_joint_energy (j : E×E → ℝ) (hj : Differentiable ℝ j)
    (h₂ : Differentiable ℝ (fderiv ℝ j)) (C : ℝ) (hC : 0 ≤ C)
    (hH : ∀ y, ‖fderiv ℝ (fderiv ℝ j) y‖ ≤ C*(1+‖y.2‖)) (x : E) (v : E×E)
    (hv : ‖v‖ ≤ 1) {t : ℝ} (ht : 0<t) (ht1 : t ≤ 1)
    (h4 : ∀ y : E, Integrable (fun a : E => (j (y,a))^4) (stdGaussian E)) :
    let x' := x+t • v.1
    let h := t • v.2
    t^2*(∫ a, (fderiv ℝ j (x,a) v)^2 ∂stdGaussian E) ≤
      3*(sqrt (∫ a, (j (x,a))^4 ∂stdGaussian E) +
      sqrt (∫ a, (j (x',a))^4 ∂stdGaussian E)*sqrt (exp (‖h‖^2)) +
      t^4 * ∫ a, (C*(2+‖a‖))^2 ∂stdGaussian E) := by
  intro x' h
  let γ := stdGaussian E
  have hm (x : E) : Measurable (fun a : E => j (x,a)) :=
    hj.continuous.measurable.comp (measurable_const.prodMk measurable_id)
  have hz := translated_second_moment (0:E) (fun a => j (x,a)) (hm x) (h4 x)
  simp only [add_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),exp_zero,sqrt_one,mul_one] at hz
  have hw := translated_second_moment h (fun a => j (x',a)) (hm x') (h4 x')
  let Y := fun a : E => (x,a)
  let M := fun a : E => C*(2+‖a‖)
  have htv : ‖t • v‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg ht.le]
    exact (mul_le_mul_of_nonneg_left hv ht.le).trans (by rwa [mul_one])
  have hcap (a : E) (y : E×E) (hy : y ∈ Metric.closedBall (Y a) ‖t • v‖) :
      ‖fderiv ℝ (fderiv ℝ j) y‖ ≤ M a := by
    have hy' : ‖y-Y a‖ ≤ ‖t • v‖ := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hy
    have hs : ‖y.2-a‖ ≤ 1 := (norm_snd_le (y-Y a)).trans (hy'.trans htv)
    have hya := (norm_le_norm_add_norm_sub' y.2 a).trans (add_le_add le_rfl hs)
    exact (hH y).trans (mul_le_mul_of_nonneg_left (by linarith) hC)
  have h2rad : MemLp (fun a : E => ‖a‖) 2 γ := (IsGaussian.memLp_id γ 2 (by norm_num)).norm
  have hM : MemLp M 2 γ := ((memLp_const (μ:=γ) (p:=(2:ℝ≥0∞)) (2:ℝ)).add h2rad).const_mul C
  have hMi := (memLp_two_iff_integrable_sq hM.aestronglyMeasurable).1 hM
  have h₃ : Integrable (fun a => j (Y a+t • v)^2) γ := hw.1
  have h₁ : Integrable (fun a => j (Y a)^2) γ := hz.1
  have he := finite_difference_energy γ j hj h₂ Y (measurable_const.prodMk measurable_id) v hv ht M hcap hMi h₁ h₃
  exact he.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hz.2 hw.2) le_rfl) (by norm_num))
private local instance : NormedAddCommGroup ((E×(E×E))→L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ ((E×(E×E))→L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
/-- At fixed x compare j(x,A) to j(x+t vₓ,A+t vₐ). Both small value inputs
are genuine *unshifted* Gaussian moments at the two centers; no translated
error or derivative-smallness assumption occurs. -/
theorem pair_joint_energy (j : E×(E×E) → ℝ) (hj : Differentiable ℝ j)
    (h₂ : Differentiable ℝ (fderiv ℝ j)) (C : ℝ) (hC : 0 ≤ C)
    (hH : ∀ y, ‖fderiv ℝ (fderiv ℝ j) y‖ ≤ C*(1+‖y.2‖)) (x : E) (v : E×(E×E))
    (hv : ‖v‖ ≤ 1) {t : ℝ} (ht : 0<t) (ht1 : t ≤ 1)
    (h4 : ∀ y : E, Integrable (fun a : E×E => (j (y,a))^4) ((stdGaussian E).prod (stdGaussian E))) :
    let x' := x+t • v.1
    let h := t • v.2
    t^2*(∫ a, (fderiv ℝ j (x,a) v)^2 ∂(stdGaussian E).prod (stdGaussian E)) ≤
      3*(sqrt (∫ a, (j (x,a))^4 ∂(stdGaussian E).prod (stdGaussian E)) +
      sqrt (∫ a, (j (x',a))^4 ∂(stdGaussian E).prod (stdGaussian E))*sqrt (exp (‖h.1‖^2+‖h.2‖^2)) +
      t^4 * ∫ a, (C*(2+‖a‖))^2 ∂(stdGaussian E).prod (stdGaussian E)) := by
  intro x' h
  let γ := (stdGaussian E).prod (stdGaussian E)
  have hm (x : E) : Measurable (fun a : E×E => j (x,a)) :=
    hj.continuous.measurable.comp (measurable_const.prodMk measurable_id)
  have hz := pair_translated_second_moment (0:E×E) (fun a => j (x,a)) (hm x) (h4 x)
  simp only [Prod.fst_zero,Prod.snd_zero,add_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),exp_zero,sqrt_one,mul_one] at hz
  have hw := pair_translated_second_moment h (fun a => j (x',a)) (hm x') (h4 x')
  let Y := fun a : E×E => (x,a)
  let M := fun a : E×E => C*(2+‖a‖)
  have htv : ‖t • v‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg ht.le]
    exact (mul_le_mul_of_nonneg_left hv ht.le).trans (by rwa [mul_one])
  have hcap (a : E×E) (y : E×(E×E)) (hy : y ∈ Metric.closedBall (Y a) ‖t • v‖) :
      ‖fderiv ℝ (fderiv ℝ j) y‖ ≤ M a := by
    have hy' : ‖y-Y a‖ ≤ ‖t • v‖ := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hy
    have hs : ‖y.2-a‖ ≤ 1 := (norm_snd_le (y-Y a)).trans (hy'.trans htv)
    have hya := (norm_le_norm_add_norm_sub' y.2 a).trans (add_le_add le_rfl hs)
    exact (hH y).trans (mul_le_mul_of_nonneg_left (by linarith) hC)
  have h2rad : MemLp (fun a : E×E => ‖a‖) 2 γ := (IsGaussian.memLp_id γ 2 (by norm_num)).norm
  have hM : MemLp M 2 γ := ((memLp_const (μ:=γ) (p:=(2:ℝ≥0∞)) (2:ℝ)).add h2rad).const_mul C
  have hMi := (memLp_two_iff_integrable_sq hM.aestronglyMeasurable).1 hM
  have h₃ : Integrable (fun a => j (Y a+t • v)^2) γ := hw.1
  have h₁ : Integrable (fun a => j (Y a)^2) γ := hz.1
  have he := finite_difference_energy γ j hj h₂ Y (measurable_const.prodMk measurable_id) v hv ht M hcap hMi h₁ h₃
  exact he.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hz.2 hw.2) le_rfl) (by norm_num))
#print axioms gaussian_map_shift
#print axioms integral_shiftRatio
#print axioms integral_shiftRatio_sq
#print axioms translated_second_moment
#print axioms first_taylor_ball
#print axioms fourth_from_first_seventh
#print axioms pair_gaussian_map_shift
#print axioms pair_integral_ratio_sq
#print axioms pair_translated_second_moment
#print axioms finite_difference_energy
#print axioms scalar_joint_energy
#print axioms pair_joint_energy
end
end ColdStartV13.VisitFreshGaussianShift

