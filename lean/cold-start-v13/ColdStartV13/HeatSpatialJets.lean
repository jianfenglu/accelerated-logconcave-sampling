import ColdStartV13.HeatMixedJets
import ColdStartV13.PosteriorMixedJets

/-!
# Smoothness of Gaussian observations and their polynomial moments

The Gaussian window dominates both the kernel and its full Frechet
derivative times any prior-position observable of polynomial growth.
The derivative remains in a polynomial-moment algebra, giving all
orders of actual spatial regularity with no moment conditions on the
prior.
-/

namespace ColdStartV13.HeatSpatialJets

open MeasureTheory ProbabilityTheory InnerProductSpace Filter
open ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.PosteriorMixedJets
open scoped Topology ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def spatialMoment (p : Measure E) (u : ℝ) (B : Observable E) (y : E) : ℝ :=
  ∫ x, weight u y x*B x ∂p

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem polynomial_gaussian_bound (B : Observable E) {u : ℝ}
    (hu : 0 < u) (R : ℝ) (hR : 0 ≤ R) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : E, ‖y‖ ≤ R →
      weight u y x* |B x| *(1+‖x-y‖)^n ≤ C := by
  let K := B.bound*(1+R)^B.exponent
  let N := B.exponent+n
  let C := K*(N.factorial : ℝ)*Real.exp (1+u/2)
  have hK : 0 ≤ K := mul_nonneg B.nonneg (by positivity)
  refine ⟨C,by positivity,fun x y hy => ?_⟩
  let r := ‖x-y‖
  have ht : ‖x‖ ≤ r+R := by
    have h := norm_add_le (x-y) y
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add_right hy _)
  have hx : 1+‖x‖ ≤ (1+R)*(1+r) := by
    nlinarith only [ht,mul_nonneg hR (norm_nonneg (x-y))]
  have hB : |B x| ≤ K*(1+r)^B.exponent := (B.growth x).trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx _) B.nonneg).trans_eq
      (by unfold K; rw [mul_pow]; ring))
  have hn : (1+r)^N ≤ (N.factorial : ℝ)*Real.exp (1+r) := by
    have h := Real.pow_div_factorial_le_exp (1+r) (by dsimp [r]; positivity) N
    have hf : 0 < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
    exact ((div_le_iff₀ hf).mp h).trans_eq (mul_comm _ _)
  have he : -r^2/(2*u)+(1+r) ≤ 1+u/2 := by
    apply le_of_sub_nonneg
    rw [show 1+u/2-(-r^2/(2*u)+(1+r)) = (r-u)^2/(2*u) by field_simp; ring]
    positivity
  calc
    _ ≤ weight u y x*(K*(1+r)^B.exponent)*(1+r)^n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (Real.exp_pos _).le) (by positivity)
    _ = K*(1+r)^N*Real.exp (-r^2/(2*u)) := by
      unfold weight N r
      rw [pow_add]
      ring
    _ ≤ K*((N.factorial : ℝ)*Real.exp (1+r))*Real.exp (-r^2/(2*u)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hK) (Real.exp_pos _).le
    _ = K*(N.factorial : ℝ)*Real.exp (-r^2/(2*u)+(1+r)) := by simp only [Real.exp_add]; ring
    _ ≤ C := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem spatialMoment_integrable (p : Measure E) [IsProbabilityMeasure p]
    {u : ℝ} (hu : 0 < u) (B : Observable E) (y : E) :
    Integrable (fun x => weight u y x*B x) p := by
  obtain ⟨C,_,hC⟩ := polynomial_gaussian_bound B hu ‖y‖ (norm_nonneg _) 0
  have hW : Continuous (weight u y) := by unfold weight; fun_prop
  refine Integrable.of_bound (hW.measurable.mul B.measurable).aestronglyMeasurable C
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ weight u y x from (Real.exp_pos _).le),Real.norm_eq_abs]
  simpa only [pow_zero,mul_one] using hC x y (le_refl _)

def spatialKernelDerivative (u : ℝ) (B : Observable E) (y x : E) : E →L[ℝ] ℝ :=
  (weight u y x*B x/u) • innerSL ℝ (x-y)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem weight_observable_fderiv (u : ℝ) (B : Observable E) (y x : E) :
    HasFDerivAt (fun z => weight u z x*B x) (spatialKernelDerivative u B y x) y := by
  have hL : HasFDerivAt (fun z : E => x-z) (-ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).const_sub x
  have hn := hL.norm_sq
  have hf := (((hn.neg.mul_const ((2*u)⁻¹)).exp).mul_const (B x))
  convert hf using 1
  · funext z; unfold weight; rw [div_eq_mul_inv]; rfl
  · ext z
    simp only [spatialKernelDerivative, ContinuousLinearMap.comp_apply,
      neg_apply, ContinuousLinearMap.id_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
      inner_neg_right, Pi.neg_apply, weight]
    by_cases hu : u = 0
    · simp [hu]
    · rw [div_eq_mul_inv (-‖x-y‖^2) (2*u)]
      field_simp
      ring

private theorem measurable_spatialKernelDerivative (u : ℝ) (B : Observable E) (y : E) :
    Measurable (spatialKernelDerivative u B y) := by
  have hm := B.measurable
  have hc : Continuous (fun x => innerSL ℝ (x-y)) := by fun_prop
  have hW : Continuous (weight u y) := by unfold weight; fun_prop
  unfold spatialKernelDerivative
  fun_prop

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem spatialKernelDerivative_bound {u : ℝ} (hu : 0 < u) (B : Observable E)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : E, ‖y‖ ≤ R → ‖spatialKernelDerivative u B y x‖ ≤ C := by
  obtain ⟨C,hC,hbound⟩ := polynomial_gaussian_bound B hu R hR 1
  refine ⟨C/u,by positivity,fun x y hy => ?_⟩
  rw [spatialKernelDerivative,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos hu,abs_mul,
    abs_of_nonneg (show 0 ≤ weight u y x from (Real.exp_pos _).le),innerSL_apply_norm]
  calc
    _ ≤ (weight u y x*|B x|/u)*(1+‖x-y‖) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by
        have hW : 0 ≤ weight u y x := (Real.exp_pos _).le
        positivity)
    _ = (weight u y x* |B x| *(1+‖x-y‖)^1)/u := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (hbound x y hy) hu.le

theorem spatialMoment_hasFDerivAt (p : Measure E) [IsProbabilityMeasure p] {u : ℝ}
    (hu : 0 < u) (B : Observable E) (y : E) :
    HasFDerivAt (spatialMoment p u B) (∫ x, spatialKernelDerivative u B y x ∂p) y := by
  obtain ⟨C,_,hC⟩ := spatialKernelDerivative_bound hu B (R:=‖y‖+1) (by positivity)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => C)
    (Metric.ball_mem_nhds y (by norm_num : 0 < (1:ℝ))) ?_
    (spatialMoment_integrable p hu B y)
    (measurable_spatialKernelDerivative u B y).aestronglyMeasurable ?_ (integrable_const C) ?_
  · exact Eventually.of_forall fun z => (spatialMoment_integrable p hu B z).aestronglyMeasurable
  · refine Eventually.of_forall fun x z hz => hC x z ?_
    have hh := norm_add_le (z-y) y
    rw [sub_add_cancel] at hh
    have hd : ‖z-y‖ < 1 := by simpa only [Metric.mem_ball,dist_eq_norm] using hz
    linarith only [hh,hd]
  · exact Eventually.of_forall fun x z _ => weight_observable_fderiv u B z x

private theorem spatialKernelDerivative_integrable (p : Measure E) [IsProbabilityMeasure p]
    {u : ℝ} (hu : 0 < u) (B : Observable E) (y : E) :
    Integrable (spatialKernelDerivative u B y) p := by
  obtain ⟨C,_,hC⟩ := spatialKernelDerivative_bound hu B (R:=‖y‖) (norm_nonneg _)
  exact Integrable.of_bound (measurable_spatialKernelDerivative u B y).aestronglyMeasurable C
    (Eventually.of_forall fun x => hC x y (le_refl _))

theorem spatialMoment_fderiv_apply (p : Measure E) [IsProbabilityMeasure p] {u : ℝ}
    (hu : 0 < u) (B : Observable E) (y e : E) :
    fderiv ℝ (spatialMoment p u B) y e =
      (spatialMoment p u (B.mul (dirObservable 1 e)) y -
        inner ℝ y e*spatialMoment p u B y)/u := by
  rw [(spatialMoment_hasFDerivAt p hu B y).fderiv,
    ContinuousLinearMap.integral_apply (spatialKernelDerivative_integrable p hu B y)]
  unfold spatialMoment
  rw [← integral_const_mul,← integral_sub (spatialMoment_integrable p hu (B.mul (dirObservable 1 e)) y)
    ((spatialMoment_integrable p hu B y).const_mul _),← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change (weight u y x*B x/u)*inner ℝ (x-y) e =
    (weight u y x*(B x*(inner ℝ x e/(1:ℝ)^2)) - inner ℝ y e*(weight u y x*B x))/u
  rw [inner_sub_left]
  ring

theorem spatialMoment_contDiff_nat (p : Measure E) [IsProbabilityMeasure p] {u : ℝ}
    (hu : 0 < u) (n : ℕ) (B : Observable E) :
    ContDiff ℝ (n:WithTop ℕ∞) (spatialMoment p u B) := by
  induction n generalizing B with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    have hd : Differentiable ℝ (spatialMoment p u B) :=
      fun y => (spatialMoment_hasFDerivAt p hu B y).differentiableAt
    exact hd.continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun y => (spatialMoment_hasFDerivAt p hu B y).differentiableAt,by simp,?_⟩
    have h (e : E) : ContDiff ℝ (n:WithTop ℕ∞) (fun y => fderiv ℝ (spatialMoment p u B) y e) := by
      simp_rw [spatialMoment_fderiv_apply p hu]
      have hc : ContDiff ℝ (n:WithTop ℕ∞) (fun y : E => inner ℝ y e) := by
        rw [show (fun y : E => inner ℝ y e) = fun y => innerSL ℝ e y from
          funext fun y => real_inner_comm e y]
        exact (innerSL ℝ e).contDiff
      exact ((ih _).sub (hc.mul (ih B))).div_const u
    let b := stdOrthonormalBasis ℝ E
    have hR : fderiv ℝ (spatialMoment p u B) = fun y =>
        ∑ i, fderiv ℝ (spatialMoment p u B) y (b i) • innerSL ℝ (b i) := by
      funext y
      ext x
      symm
      conv_rhs => rw [← b.sum_repr' x]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
        innerSL_apply_apply, mul_comm]
    rw [hR]
    exact ContDiff.sum (fun i _ => (h (b i)).smul contDiff_const)

theorem gaussian_density_contDiff_nat (p : Measure E) [IsProbabilityMeasure p] {u : ℝ}
    (hu : 0 < u) (n : ℕ) : ContDiff ℝ (n:WithTop ℕ∞) (density p u) := by
  have hh := spatialMoment_contDiff_nat p hu n Observable.one
  have hEq : spatialMoment p u Observable.one = normalizer p u := by
    funext y
    unfold spatialMoment normalizer
    exact integral_congr_ae (Eventually.of_forall fun _ => mul_one _)
  rw [hEq] at hh
  exact contDiff_const.mul hh

end
end ColdStartV13.HeatSpatialJets
