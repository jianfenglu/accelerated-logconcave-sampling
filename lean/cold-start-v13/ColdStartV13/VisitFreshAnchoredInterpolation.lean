import ColdStartV13.VisitFreshGaussianShift
import ColdStartV13.VisitFreshLogDefect
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
namespace ColdStartV13.VisitFreshAnchoredInterpolation
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- The Gaussian moment that prices the interpolation is independent of the center.
This also holds for the actual max-norm product Gaussian tape. -/
theorem gaussian_radial_pow (γ : Measure E) [IsGaussian γ] (n : ℕ) :
    Integrable (fun a : E => (1+‖a‖)^n) γ := by
  have h : MemLp (fun a : E => 1+‖a‖) (n:ℝ≥0∞) γ :=
    (memLp_const (μ:=γ) (p:=(n:ℝ≥0∞)) (1:ℝ)).add (IsGaussian.memLp_id γ _ (by simp)).norm
  have h' := h.integrable_norm_pow'
  have hh (a : E) : ‖1+‖a‖‖=1+‖a‖ := Real.norm_of_nonneg (by positivity)
  simpa only [hh] using h'

/-- An L¹ estimate plus the derivative growth, with no pointwise assumption on j(0)
and no a priori bound on any higher moment of j. -/
theorem anchored_fourth (γ : Measure E) [IsGaussian γ] (j : E→ℝ) (hj : Differentiable ℝ j)
    {C B : ℝ} (hC : 0≤C) (hgrad : ∀ a, ‖fderiv ℝ j a‖≤C*(1+‖a‖))
    (hB : ∫ a, |j a| ∂γ ≤ B) :
    let R := fun a : E => (1+‖a‖)^2
    let P := B+C*(∫ a, R a ∂γ)+C
    Integrable (fun a => j a^4) γ ∧
    (∫ a, j a^4 ∂γ) ≤ sqrt B * sqrt (P^7 * ∫ a, (1+‖a‖)^14 ∂γ) := by
  intro R P
  have hB0 : 0≤B := (integral_nonneg (fun a => abs_nonneg (j a))).trans hB
  have hR0 (a : E) : 0≤R a := sq_nonneg _
  have hR1 (a : E) : 1≤R a := by change 1≤(1+‖a‖)^2; nlinarith [norm_nonneg a,sq_nonneg ‖a‖]
  have hR : Integrable R γ := gaussian_radial_pow γ 2
  have hRI : 0≤∫ a, R a ∂γ := integral_nonneg hR0
  have hP : 0≤P := by dsimp [P]; positivity
  have hgap (a : E) : |j a-j 0|≤C*R a := by
    have h := VisitFreshPullback.logDiff_le_of_grad_linear j hj hC hgrad a 0
    simp only [norm_zero,add_zero,sub_zero] at h
    calc _ ≤ C*(1+‖a‖)*‖a‖ := h
         _ ≤ _ := by dsimp [R]; nlinarith [mul_nonneg hC (norm_nonneg a)]
  have hjI : Integrable j γ := VisitFreshPullback.integrable_log_of_L2 j hj hC hgrad (id : E→E)
    (IsGaussian.memLp_id γ 2 (by norm_num))
  have hab : |j 0| ≤ B+C*(∫ a, R a ∂γ) := by
    have h : (∫ _ : E, |j 0| ∂γ) ≤ ∫ a, |j a|+C*R a ∂γ := by
      apply integral_mono (integrable_const _) (hjI.abs.add (hR.const_mul C))
      intro a
      change |j 0| ≤ |j a|+C*R a
      have ht := abs_sub_abs_le_abs_sub (j 0) (j a)
      rw [abs_sub_comm (j 0) (j a)] at ht
      linarith [hgap a]
    rw [integral_const,probReal_univ,one_smul,integral_add hjI.abs (hR.const_mul C),integral_const_mul] at h
    linarith
  have hh (a : E) : |j a|≤P*R a := by
    have ht := abs_sub_abs_le_abs_sub (j a) (j 0)
    have hp' : 0≤B+C*(∫ a, R a ∂γ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left (hR1 a) hp'
    dsimp only [P]
    nlinarith only [hab,ht,hgap a,hmul]
  have H (a : E) : |j a|^7 ≤ P^7*(1+‖a‖)^14 := by
    have h := pow_le_pow_left₀ (abs_nonneg (j a)) (hh a) 7
    simpa only [mul_pow,R,←pow_mul] using h
  have hi := (gaussian_radial_pow γ 14).const_mul (P^7)
  have h7 : Integrable (fun a => |j a|^7) γ := hi.mono'
    ((hj.continuous.abs.pow 7).aestronglyMeasurable) (by
      filter_upwards with a
      rw [Real.norm_of_nonneg (by positivity : 0≤|j a|^7)]
      exact H a)
  have h7' := integral_mono h7 hi H
  rw [integral_const_mul] at h7'
  obtain ⟨hf,hfo⟩ := VisitFreshGaussianShift.fourth_from_first_seventh γ j hj.continuous.measurable hjI h7
  exact ⟨hf,hfo.trans (mul_le_mul (sqrt_le_sqrt hB) (sqrt_le_sqrt h7') (sqrt_nonneg _) (sqrt_nonneg _))⟩
/-- A fresh observation is compared on its original Gaussian tape, not on
an assumed optimal coupling. Pull it through the very same inverse chart. -/
theorem fresh_same_tape (γ : Measure E) [IsGaussian γ] (θ : E ≃ᵐ E)
    {L : NNReal} (hinv : LipschitzWith L θ.symm) (T : E→E) (hT : Measurable T)
    (j : E→ℝ) (hj : Differentiable ℝ j) {C : ℝ} (hC : 0≤C)
    (hgrad : ∀ a, ‖fderiv ℝ j a‖≤C*(1+‖a‖))
    (hσ : (γ.map T).map θ.symm = γ.withDensity (fun a => ENNReal.ofReal (exp (-j a))))
    (hfit : MemLp (fun a=>T a - θ a) 2 γ) {s : ℝ} (hs : 0<s) :
    let M := ∫ a, ‖a‖^2 ∂γ
    let cost := (L:ℝ)^2*(∫ a, ‖T a-θ a‖^2 ∂γ)
    let cap := (s^2+(1+s)*(C*sqrt (3*(1+4*M+cost))*sqrt cost))/s
    let P := cap+C*(∫ a : E, (1+‖a‖)^2 ∂γ)+C
    (∫ a, |j a| ∂γ) ≤ cap ∧ Integrable (fun a=>j a^4) γ ∧
    (∫ a, j a^4 ∂γ) ≤ sqrt cap * sqrt (P^7 * ∫ a : E, (1+‖a‖)^14 ∂γ) := by
  intro M cost cap P
  let Y := fun a=>θ.symm (T a)
  let δ := fun a=>‖T a-θ a‖
  have hmY : Measurable Y := θ.symm.measurable.comp hT
  have hδ : MemLp δ 2 γ := hfit.norm
  have hγ := IsGaussian.memLp_id γ 2 (by norm_num)
  have hγI : Integrable (fun a : E => ‖a‖^2) γ := hγ.integrable_norm_pow'
  have hδI : Integrable (fun a=>δ a^2) γ := hfit.integrable_norm_pow'
  have hgap (a : E) : ‖Y a-a‖≤(L:ℝ)*δ a := by
    simpa only [Y,δ,MeasurableEquiv.symm_apply_apply] using hinv.norm_sub_le (T a) (θ a)
  have hYn (a : E) : ‖Y a‖≤‖a‖+(L:ℝ)*δ a :=
    (norm_le_norm_add_norm_sub' _ a).trans (add_le_add le_rfl (hgap a))
  have hy : MemLp Y 2 γ := (hγ.norm.add (hδ.const_mul (L:ℝ))).mono'
    hmY.aestronglyMeasurable (.of_forall hYn)
  let σ := γ.map Y
  let w := fun a=>ENNReal.ofReal (exp (-j a))
  have hw : Measurable w := hj.continuous.measurable.neg.exp.ennreal_ofReal
  have hw' : ∀ᵐ a ∂γ, w a<⊤ := .of_forall fun _=>ENNReal.ofReal_lt_top
  have hσ' : σ=γ.withDensity w := by
    calc σ = (γ.map T).map θ.symm := (Measure.map_map θ.symm.measurable hT).symm
         _ = _ := hσ
  have hjI : Integrable j γ := VisitFreshPullback.integrable_log_of_L2 j hj hC hgrad id hγ
  have hjY : Integrable j σ := (integrable_map_measure hj.continuous.aestronglyMeasurable hmY.aemeasurable).2
    (VisitFreshPullback.integrable_log_of_L2 j hj hC hgrad Y hy)
  have hjσ := hjY
  rw [hσ',integrable_withDensity_iff_integrable_smul' hw hw'] at hjσ
  have hew (a : E) : (w a).toReal = exp (-j a) := ENNReal.toReal_ofReal (exp_pos _).le
  have hjW : Integrable (fun a=>j a*exp (-j a)) γ := by simpa only [hew,smul_eq_mul,mul_comm] using hjσ
  have hcost : (∫ a, ‖a-Y a‖^2 ∂γ) ≤ cost := by
    have hd : Integrable (fun a=>‖a-Y a‖^2) γ := (hγ.sub hy).integrable_norm_pow'
    have h := integral_mono hd (hδI.const_mul ((L:ℝ)^2)) (fun a=>by
      change ‖a-Y a‖^2 ≤ (L:ℝ)^2*δ a^2
      rw [norm_sub_rev a (Y a),←mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hgap a) 2)
    simpa only [integral_const_mul,δ,cost] using h
  have hweight : (∫ a, (1+‖a‖+‖Y a‖)^2 ∂γ) ≤ 3*(1+4*M+cost) := by
    have wm : MemLp (fun a : E => 1+‖a‖+‖Y a‖) 2 γ :=
      ((memLp_const (μ:=γ) (p:=(2:ℝ≥0∞)) (1:ℝ)).add hγ.norm).add hy.norm
    have wi := (memLp_two_iff_integrable_sq wm.aestronglyMeasurable).1 wm
    have r₁ := (integrable_const (μ:=γ) (1:ℝ)).add (hγI.const_mul 4)
    have r₂ := hδI.const_mul ((L:ℝ)^2)
    have hwI := integral_mono wi ((r₁.add r₂).const_mul 3) (fun a=>by
      change (1+‖a‖+‖Y a‖)^2 ≤ 3*(1+4*‖a‖^2+(L:ℝ)^2*δ a^2)
      calc _ ≤ (1+2*‖a‖+(L:ℝ)*δ a)^2 := pow_le_pow_left₀ (by positivity) (by linarith [hYn a]) 2
           _ ≤ _ := by nlinarith only [sq_nonneg (1-2*‖a‖),sq_nonneg (2*‖a‖-(L:ℝ)*δ a),sq_nonneg (1-(L:ℝ)*δ a)])
    change (∫ a, (1+‖a‖+‖Y a‖)^2 ∂γ) ≤
      ∫ a, 3*((1+4*‖a‖^2)+(L:ℝ)^2*δ a^2) ∂γ at hwI
    rw [integral_const_mul,integral_add (show Integrable (fun a : E=>1+4*‖a‖^2) γ from r₁) r₂,
      integral_add (integrable_const (μ:=γ) (1:ℝ)) (hγI.const_mul 4),integral_const_mul,integral_const_mul,
      integral_const,probReal_univ,one_smul] at hwI
    exact hwI
  have hE := VisitFreshPullback.expectation_gap_le j hj hC hgrad id Y hγ hy
  simp only [Measure.map_id,id_eq] at hE
  have hE' : (∫ a, j a ∂γ) - ∫ a, j a*exp (-j a) ∂γ ≤ C*sqrt (3*(1+4*M+cost))*sqrt cost := by
    have hInt : (∫ a,j a ∂σ) = ∫ a,j a*exp (-j a) ∂γ := by
      rw [hσ',integral_withDensity_eq_integral_toReal_smul hw hw' j]
      simp only [hew,smul_eq_mul,mul_comm]
    rw [←hInt]
    exact (le_abs_self _).trans (hE.trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hweight) hC) (sqrt_le_sqrt hcost)
        (sqrt_nonneg _) (mul_nonneg hC (sqrt_nonneg _))))
  have hB : (∫ a, |j a| ∂γ) ≤ cap := by
    apply (le_div_iff₀ hs).2
    rw [mul_comm]
    exact (VisitFreshLogDefect.l1_from_expectation_difference j hjI hjW hs).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hE' (by linarith : 0≤1+s)))
  exact ⟨hB,anchored_fourth γ j hj hC hgrad hB⟩
#print axioms fresh_same_tape
#print axioms gaussian_radial_pow
#print axioms anchored_fourth
end
end ColdStartV13.VisitFreshAnchoredInterpolation

