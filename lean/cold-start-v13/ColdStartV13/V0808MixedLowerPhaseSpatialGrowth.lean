import ColdStartV13.V0808MixedLowerPhaseMomentGrowth
import ColdStartV13.FisherSpatialCalculus

/-! The exact unit-whitened Gaussian density has polynomial first,
second and mixed third scalar log jets. These are true directional
covariances and third cumulants on one original posterior. -/
namespace ColdStartV13.V0808MixedLowerPhaseSpatialGrowth
open MeasureTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.HeatEquation (density)
open ColdStartV13.PosteriorMixedJets
  (expect MomentExpr dirObservable hasDerivAt_momentExpr)
open ColdStartV13.RelativeDeBruijn (directional)
open ColdStartV13.FisherSpatialCalculus (directional_contDiff)
open ColdStartV13.V0808MixedLowerPhaseMomentGrowth
  (Growth expression_growth UniformGrowth expression_growth_uniform score_read)
open ColdStartV13.HeatTail (ballMass)
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def L (μ : Measure E) (y : E) : ℝ := Real.log (density μ 1 y)

theorem smooth (μ : Measure E) [IsProbabilityMeasure μ] :
    ContDiff ℝ 3 (L μ) :=
  (HeatSpatialJets.gaussian_density_contDiff_nat μ (zero_lt_one : (0:ℝ)<1) 3).log
    (fun x => ((HeatEquation.gaussian_density_contDiff_pos μ (zero_lt_one : (0:ℝ)<1)).2 x).ne')

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem line (f : E→ℝ) (hf : Differentiable ℝ f) (y v : E) :
    HasDerivAt (fun t : ℝ=>f (y+t • v)) (directional f v y) 0 := by
  have hin : HasDerivAt (fun t : ℝ=>y+t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y
  have hOut : HasFDerivAt f (fderiv ℝ f y) (y+(0:ℝ) • v) := by
    simpa only [zero_smul,add_zero] using (hf y).hasFDerivAt
  exact HasFDerivAt.comp_hasDerivAt (l:=f) (f:=fun t : ℝ=>y+t • v) 0 hOut hin

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem inner_line (e y v : E) :
    HasDerivAt (fun t : ℝ=>inner ℝ (y+t • v) e) (inner ℝ v e) 0 := by
  have hAffine : (fun t : ℝ=>inner ℝ (y+t • v) e) =
      fun t=>inner ℝ y e+t*inner ℝ v e := by
    funext t
    rw [inner_add_left,real_inner_smul_left]
  rw [hAffine]
  simpa only [one_mul] using
    (((hasDerivAt_id' (0:ℝ)).mul_const (inner ℝ v e)).const_add (inner ℝ y e))

theorem second_read (μ : Measure E) [IsProbabilityMeasure μ] (e v y : E) :
    directional (directional (L μ) e) v y =
      ((MomentExpr.moment (dirObservable 1 e)).step 1 v).eval μ 1 y-inner ℝ v e := by
  let M := MomentExpr.moment (dirObservable 1 e)
  have hF : Differentiable ℝ (directional (L μ) e) :=
    (directional_contDiff (n:=2) (smooth μ) e).differentiable (by norm_num)
  have hEq : directional (L μ) e = fun z => M.eval μ 1 z - inner ℝ z e :=
    funext (fun z => score_read μ e z)
  have h := line _ hF y v
  have hLine : (fun t : ℝ=>directional (L μ) e (y+t • v)) =
      fun t=>M.eval μ 1 (y+t • v)-inner ℝ (y+t • v) e :=
    funext fun t=>congrFun hEq (y+t • v)
  rw [hLine] at h
  exact h.unique ((hasDerivAt_momentExpr μ zero_lt_one y v M).sub (inner_line e y v))

theorem third_read (μ : Measure E) [IsProbabilityMeasure μ] (e v w y : E) :
    directional (directional (directional (L μ) e) v) w y =
      (((MomentExpr.moment (dirObservable 1 e)).step 1 v).step 1 w).eval μ 1 y := by
  let M := (MomentExpr.moment (dirObservable 1 e)).step 1 v
  have hF : Differentiable ℝ (directional (directional (L μ) e) v) :=
    (directional_contDiff (n:=1) (directional_contDiff (n:=2) (smooth μ) e) v).differentiable_one
  have hEq : directional (directional (L μ) e) v = fun z => M.eval μ 1 z-inner ℝ v e :=
    funext (fun z => second_read μ e v z)
  have h := line _ hF y w
  have hLine : (fun t : ℝ=>directional (directional (L μ) e) v (y+t • w)) =
      fun t=>M.eval μ 1 (y+t • w)-inner ℝ v e :=
    funext fun t=>congrFun hEq (y+t • w)
  rw [hLine] at h
  exact h.unique ((hasDerivAt_momentExpr μ zero_lt_one y w M).sub_const (inner ℝ v e))

theorem third_growth (μ : Measure E) [IsProbabilityMeasure μ] (e v w : E) :
    Growth (directional (directional (directional (L μ) e) v) w) := by
  have he := funext (third_read μ e v w)
  rw [he]
  exact expression_growth μ _

theorem second_growth (μ : Measure E) [IsProbabilityMeasure μ] (e v : E) :
    Growth (directional (directional (L μ) e) v) := by
  let M := (MomentExpr.moment (dirObservable 1 e)).step 1 v
  obtain ⟨C,hC,n,h⟩ := expression_growth μ M
  refine ⟨C+|inner ℝ v e|,add_nonneg hC (abs_nonneg _),n,fun y=>?_⟩
  rw [second_read]
  have hP : 1≤(1+‖y‖)^n := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  calc
    _≤|M.eval μ 1 y|+|inner ℝ v e| := abs_sub _ _
    _ ≤ C*(1+‖y‖)^n + |inner ℝ v e| * (1+‖y‖)^n :=
      add_le_add (h y) (le_mul_of_one_le_right (abs_nonneg _) hP)
    _=_ := by ring

theorem first_growth (μ : Measure E) [IsProbabilityMeasure μ] (e : E) :
    Growth (directional (L μ) e) := by
  let M := MomentExpr.moment (dirObservable 1 e)
  obtain ⟨C,hC,n,h⟩ := expression_growth μ M
  refine ⟨C+‖e‖,add_nonneg hC (norm_nonneg _),max n 1,fun y=>?_⟩
  change |directional (fun z=>Real.log (density μ 1 z)) e y|≤_
  rw [score_read]
  have b : 1≤1+‖y‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hn := pow_le_pow_right₀ b (le_max_left n 1)
  have h1 : 1+‖y‖≤(1+‖y‖)^max n 1 := by
    simpa only [pow_one] using pow_le_pow_right₀ b (le_max_right n 1)
  calc
    _≤|M.eval μ 1 y|+|inner ℝ y e| := abs_sub _ _
    _≤C*(1+‖y‖)^max n 1+‖e‖*(1+‖y‖)^max n 1 := add_le_add
      ((h y).trans (mul_le_mul_of_nonneg_left hn hC))
      ((abs_real_inner_le_norm _ _).trans (by
        rw [mul_comm ‖y‖]
        exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left zero_le_one).trans h1) (norm_nonneg _)))
    _=_ := by ring

theorem third_uniform {ι : Type*} (μ : ι→Measure E)
    (hProb : ∀ i,IsProbabilityMeasure (μ i)) {R m : ℝ}
    (hR : 0≤R) (hm : 0<m) (hBall : ∀ i,m≤ballMass (μ i) R) (e v w : E) :
    UniformGrowth (fun i=>directional (directional (directional (L (μ i)) e) v) w) := by
  let M := ((MomentExpr.moment (dirObservable (1:ℝ) e)).step 1 v).step 1 w
  obtain ⟨C,hC,n,h⟩ := expression_growth_uniform μ hProb M hR hm hBall
  refine ⟨C,hC,n,fun i y=>?_⟩
  let : IsProbabilityMeasure (μ i) := hProb i
  change |directional (directional (directional (L (μ i)) e) v) w y| ≤ C*(1+‖y‖)^n
  rw [third_read]
  exact h i y

theorem second_uniform {ι : Type*} (μ : ι→Measure E)
    (hProb : ∀ i,IsProbabilityMeasure (μ i)) {R m : ℝ}
    (hR : 0≤R) (hm : 0<m) (hBall : ∀ i,m≤ballMass (μ i) R) (e v : E) :
    UniformGrowth (fun i=>directional (directional (L (μ i)) e) v) := by
  let M := (MomentExpr.moment (dirObservable (1:ℝ) e)).step 1 v
  obtain ⟨C,hC,n,h⟩ := expression_growth_uniform μ hProb M hR hm hBall
  refine ⟨C+|inner ℝ v e|,add_nonneg hC (abs_nonneg _),n,fun i y=>?_⟩
  let : IsProbabilityMeasure (μ i) := hProb i
  change |directional (directional (L (μ i)) e) v y| ≤ (C+|inner ℝ v e|)*(1+‖y‖)^n
  rw [second_read]
  have hP : 1≤(1+‖y‖)^n := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  calc
    _≤|M.eval (μ i) 1 y|+|inner ℝ v e| := abs_sub _ _
    _ ≤ C*(1+‖y‖)^n + |inner ℝ v e| * (1+‖y‖)^n :=
      add_le_add (h i y) (le_mul_of_one_le_right (abs_nonneg _) hP)
    _=_ := by ring

end
end ColdStartV13.V0808MixedLowerPhaseSpatialGrowth
#assert_standard_axioms ColdStartV13.V0808MixedLowerPhaseSpatialGrowth.second_growth
#assert_standard_axioms ColdStartV13.V0808MixedLowerPhaseSpatialGrowth.third_growth
#print axioms ColdStartV13.V0808MixedLowerPhaseSpatialGrowth.third_growth
#assert_standard_axioms ColdStartV13.V0808MixedLowerPhaseSpatialGrowth.second_uniform
#assert_standard_axioms ColdStartV13.V0808MixedLowerPhaseSpatialGrowth.third_uniform
