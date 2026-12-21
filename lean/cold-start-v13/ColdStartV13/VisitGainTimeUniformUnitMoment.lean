import ColdStartV13.VisitGainTimeGaussianEvenGrowth

/-! One constant for an entire family of true whitened pre-heat laws,
provided a common positive ball mass has been proved. The permitted
polynomial degree is qualitative; no dimension-dependent number enters
the final mixed inequality. -/
namespace ColdStartV13.VisitGainTimeUniformUnitMoment
open Set Filter MeasureTheory ProbabilityTheory
open ColdStartV13.HeatEquation (normalizer weight)
open ColdStartV13.HeatTail (ballMass normalizer_lower_on_window)
open scoped ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem elementary (k : ℕ) (x y : E) :
    ‖x‖^k ≤ 2^k*(1+‖y‖)^k*(1+(‖x-y‖^2)^k) := by
  let w := ‖x-y‖
  have hw : 0≤w := norm_nonneg _
  have hy : 0≤‖y‖ := norm_nonneg _
  have h₀ : ‖x‖≤(1+‖y‖)*(1+w) := by
    have h := norm_add_le (x-y) y
    rw [sub_add_cancel] at h
    exact h.trans (by dsimp only [w]; nlinarith only [mul_nonneg hy hw])
  refine (pow_le_pow_left₀ (norm_nonneg _) h₀ k).trans ?_
  rw [mul_pow, mul_comm (2^k),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change (1+w)^k≤2^k*(1+(w^2)^k)
  by_cases h : w≤1
  · exact (pow_le_pow_left₀ (by positivity) (by linarith : 1+w≤(2:ℝ)) k).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
  · have hw1 := le_of_not_ge h
    have h₂ : 1+w≤2*w^2 := by nlinarith only [hw1,sq_nonneg (w-1)]
    exact (pow_le_pow_left₀ (by positivity) h₂ k).trans (by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))

omit [MeasurableSpace E] [BorelSpace E] in
private theorem yplus (R : ℝ) (hR : 0≤R) (y : E) : ‖y‖+R≤(1+R)*(1+‖y‖) := by
  nlinarith only [mul_nonneg hR (norm_nonneg y)]

theorem actual (k : ℕ) {R m : ℝ} (hR : 0≤R) (hm : 0<m) :
    ∃ C≥1,∀ (μ : Measure E) [IsProbabilityMeasure μ], m≤ballMass μ R →
      ∀ y, Integrable (fun x=>weight 1 y x*‖x‖^k) μ ∧
        (∫x,weight 1 y x*‖x‖^k ∂μ)/normalizer μ 1 y≤C*(1+‖y‖)^(3*k) := by
  let D := 1+(4:ℝ)^k*(k.factorial:ℝ)/m
  let A := (2*(1+R)^2)^k
  let C := (2:ℝ)^k*(D+A)
  have hD : 1≤D := le_add_of_nonneg_right (by positivity)
  have hA : 0≤A := by dsimp [A]; positivity
  refine ⟨C,one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (hD.trans (le_add_of_nonneg_right hA)),?_⟩
  intro μ _ hM y
  let K := (2:ℝ)^k*(1+‖y‖)^k
  have hW : Integrable (weight 1 y) μ := by
    refine Integrable.of_bound ((show Continuous (weight 1 y) by unfold weight; fun_prop).measurable.aestronglyMeasurable)
      1 (ae_of_all _ (fun x=>?_))
    rw [weight,Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
  have hM₂ : Integrable (fun x=>weight 1 y x*(‖x-y‖^2)^k) μ := by
    refine Integrable.of_bound (by
      have hC : Continuous (fun x=>weight 1 y x*(‖x-y‖^2)^k) := by unfold weight; fun_prop
      exact hC.measurable.aestronglyMeasurable) ((2:ℝ)^k*(k.factorial:ℝ)) (ae_of_all _ (fun x=>?_))
    rw [Real.norm_of_nonneg (by unfold weight; positivity)]
    simpa only [mul_one] using VisitGainTimeGaussianEvenGrowth.kernel 1 zero_lt_one k y x
  have hDom (x : E) : weight 1 y x*‖x‖^k ≤ K*(weight 1 y x+weight 1 y x*(‖x-y‖^2)^k) := by
    have h := mul_le_mul_of_nonneg_left (elementary k x y) (show 0≤weight 1 y x from Real.exp_nonneg _)
    exact h.trans_eq (by dsimp only [K];ring)
  have hI : Integrable (fun x=>weight 1 y x*‖x‖^k) μ := by
    apply ((hW.add hM₂).const_mul K).mono'
    · have hC : Continuous (fun x=>weight 1 y x*‖x‖^k) := by unfold weight; fun_prop
      exact hC.measurable.aestronglyMeasurable
    · apply ae_of_all
      intro x
      rw [Real.norm_of_nonneg (by unfold weight; positivity)]
      exact hDom x
  have hZ : 0<normalizer μ 1 y := by
    have hl := normalizer_lower_on_window μ zero_lt_one (le_refl (1:ℝ)) hR y
    exact (mul_pos (hm.trans_le hM) (Real.exp_pos _)).trans_le hl
  have hInt := integral_mono hI ((hW.add hM₂).const_mul K) hDom
  rw [integral_const_mul] at hInt
  simp only [Pi.add_apply] at hInt
  rw [integral_add hW hM₂] at hInt
  change (∫x,weight 1 y x*‖x‖^k ∂μ)≤K*(normalizer μ 1 y+∫x,weight 1 y x*(‖x-y‖^2)^k ∂μ) at hInt
  have hh := (div_le_div_of_nonneg_right hInt hZ.le)
  rw [mul_div_assoc,add_div,div_self hZ.ne'] at hh
  have he := VisitGainTimeGaussianEvenGrowth.normalized k μ (a:=1) (b:=1)
    zero_lt_one le_rfl le_rfl hR hm hM y
  have hY : (2*1/1*(‖y‖+R)^2)^k≤ A*(1+‖y‖)^(2*k) := by
    have h := pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg (norm_nonneg _) hR) (yplus R hR y) 2)
        (by norm_num : 0≤(2:ℝ)*1/1)) k
    refine h.trans_eq ?_
    rw [show 2*1/1*((1+R)*(1+‖y‖))^2=(2*(1+R)^2)*(1+‖y‖)^2 by ring,
      mul_pow,←pow_mul]
  refine ⟨hI,hh.trans ?_⟩
  calc
    _ ≤ K*(D+A*(1+‖y‖)^(2*k)) := mul_le_mul_of_nonneg_left (by dsimp only [D]; linarith only [he,hY]) (by positivity)
    _ ≤ K*((D+A)*(1+‖y‖)^(2*k)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [add_mul]
      exact add_le_add (le_mul_of_one_le_right (zero_le_one.trans hD) (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg y)))) le_rfl
    _ = _ := by
      dsimp only [K,C]
      rw [show 3*k=k+2*k by omega,pow_add]
      ring

#print axioms elementary
#print axioms actual
end
end ColdStartV13.VisitGainTimeUniformUnitMoment
