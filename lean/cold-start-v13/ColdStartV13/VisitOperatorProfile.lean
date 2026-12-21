import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Smooth Lipschitz majorants for the Appendix B Gram test

Mollification preserves the precise Lipschitz constant. Adding twice
the mollifier radius gives a positive majorant within three radii of
the original function. This avoids differentiating a maximum singular
value where it is not differentiable.
-/

namespace ColdStartV13.VisitOperatorProfile

open MeasureTheory Metric Set ContinuousLinearMap
open scoped Convolution ContDiff

noncomputable section

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]

theorem smooth_lipschitz_majorant (μ : Measure G) [Measure.IsAddHaarMeasure μ]
    (f : G → ℝ) (hf : LipschitzWith 1 f) {ε : ℝ} (he : 0 < ε) :
    ∃ r : G → ℝ, ContDiff ℝ ∞ r ∧ LipschitzWith 1 r ∧
      (∀ x, f x+ε ≤ r x ∧ r x ≤ f x+3*ε) ∧ ∀ x, ‖fderiv ℝ r x‖ ≤ 1 := by
  let b : ContDiffBump (0 : G) :=
    ⟨ε/2,ε,by linarith,by linarith⟩
  let K := b.normed μ
  let F := fun x : G => ∫ t, K t*f (x-t) ∂μ
  have hKn t : 0 ≤ K t := b.nonneg_normed t
  have hKc : ContDiff ℝ ∞ K := b.contDiff_normed
  have hKcp : HasCompactSupport K := b.hasCompactSupport_normed
  have hKi : Integrable K μ := b.integrable_normed
  have hK1 : (∫ t, K t ∂μ) = 1 := b.integral_normed
  have hi x : Integrable (fun t => K t*f (x-t)) μ :=
    (hKc.continuous.mul (hf.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      hKcp.mul_right
  have hF : ContDiff ℝ ∞ F :=
    hKcp.contDiff_convolution_left (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) hKc
      hf.continuous.locallyIntegrable
  have lip (x y : G) : |f x-f y| ≤ ‖x-y‖ := by
    have h := hf.dist_le_mul x y
    simpa only [NNReal.coe_one,one_mul,Real.dist_eq,dist_eq_norm,Real.norm_eq_abs] using h
  have near (x y : G) (d : ℝ) (hd : ∀ t, 0 < K t → |f (x-t)-f (y-t)| ≤ d) :
      |F x-F y| ≤ d := by
    have hiD : Integrable (fun t => K t*(f (x-t)-f (y-t))) μ := by
      have hh : (fun t => K t*(f (x-t)-f (y-t))) =
          (fun t => K t*f (x-t))-(fun t => K t*f (y-t)) := by
        funext t
        change K t*(f (x-t)-f (y-t)) = K t*f (x-t)-K t*f (y-t)
        rw [mul_sub]
      rw [hh]
      exact (hi x).sub (hi y)
    have hC : (F x-F y) = ∫ t, K t*(f (x-t)-f (y-t)) ∂μ := by
      unfold F
      simp only [mul_sub]
      rw [integral_sub (hi x) (hi y)]
    rw [hC]
    refine abs_integral_le_integral_abs.trans ?_
    have h := integral_mono hiD.abs (hKi.mul_const d) (fun t => ?_)
    · rw [integral_mul_const,hK1,one_mul] at h
      exact h
    · change |K t*(f (x-t)-f (y-t))| ≤ K t*d
      rw [abs_mul,abs_of_nonneg (hKn t)]
      rcases eq_or_lt_of_le (hKn t) with h | h
      · rw [← h,zero_mul,zero_mul]
      · exact mul_le_mul_of_nonneg_left (hd t h) h.le
  have hFL : LipschitzWith 1 F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one,one_mul,Real.dist_eq,dist_eq_norm]
    apply near x y ‖x-y‖
    intro t _
    simpa only [sub_sub_sub_cancel_right] using lip (x-t) (y-t)
  have clos (x : G) : |F x-f x| ≤ ε := by
    have hxi : Integrable (fun t => K t*f x) μ := hKi.mul_const (f x)
    have hiD : Integrable (fun t => K t*(f (x-t)-f x)) μ := by
      have hh : (fun t => K t*(f (x-t)-f x)) =
          (fun t => K t*f (x-t))-(fun t => K t*f x) := by
        funext t
        change K t*(f (x-t)-f x) = K t*f (x-t)-K t*f x
        rw [mul_sub]
      rw [hh]
      exact (hi x).sub hxi
    have hC : (F x-f x) = ∫ t, K t*(f (x-t)-f x) ∂μ := by
      unfold F
      simp only [mul_sub]
      rw [integral_sub (hi x) hxi,integral_mul_const,hK1,one_mul]
    rw [hC]
    refine abs_integral_le_integral_abs.trans ?_
    have h := integral_mono hiD.abs (hKi.mul_const ε) (fun t => ?_)
    · rw [integral_mul_const,hK1,one_mul] at h
      exact h
    · change |K t*(f (x-t)-f x)| ≤ K t*ε
      rw [abs_mul,abs_of_nonneg (hKn t)]
      rcases eq_or_lt_of_le (hKn t) with h | h
      · rw [← h,zero_mul,zero_mul]
      · have ht : t ∈ Function.support K := h.ne'
        rw [show K = b.normed μ from rfl,b.support_normed_eq] at ht
        have ht' : ‖t‖ < ε := by
          simpa only [mem_ball,dist_zero_right] using ht
        have hDiff := lip (x-t) x
        rw [sub_sub_cancel_left,norm_neg] at hDiff
        exact mul_le_mul_of_nonneg_left (hDiff.trans ht'.le) h.le
  let r := fun x => F x+2*ε
  have hr : ContDiff ℝ ∞ r := hF.add contDiff_const
  have hrL : LipschitzWith 1 r := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [r,Real.dist_eq,add_sub_add_right_eq_sub] using hFL.dist_le_mul x y
  refine ⟨r,hr,hrL,?_,?_⟩
  · intro x
    have hh := abs_le.mp (clos x)
    unfold r
    constructor <;> linarith
  · intro x
    simpa using norm_fderiv_le_of_lipschitz ℝ (x₀:=x) hrL

section Matrices

open Finset WithLp

variable {I J : Type*} [Fintype I] [Fintype J]

abbrev Frobenius (I J : Type*) [Fintype I] [Fintype J] := EuclideanSpace ℝ (J × I)

def matrixLinear (M : Frobenius I J) : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ J where
  toFun x := toLp 2 (fun j => ∑ i, M (j,i)*x i)
  map_add' x y := by
    ext j
    change ∑ i, M (j,i)*(x i+y i) = (∑ i, M (j,i)*x i)+(∑ i, M (j,i)*y i)
    simp_rw [mul_add,sum_add_distrib]
  map_smul' c x := by
    ext j
    change ∑ i, M (j,i)*(c*x i) = c*(∑ i, M (j,i)*x i)
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring

def matrixOperator (M : Frobenius I J) : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ J :=
  (matrixLinear M).toContinuousLinearMap

theorem matrixOperator_apply (M : Frobenius I J) (x : EuclideanSpace ℝ I) (j : J) :
    matrixOperator M x j = ∑ i, M (j,i)*x i := rfl

theorem matrixOperator_sub (M N : Frobenius I J) :
    matrixOperator (M-N) = matrixOperator M-matrixOperator N := by
  ext x j
  change ∑ i, (M (j,i)-N (j,i))*x i = (∑ i, M (j,i)*x i)-(∑ i, N (j,i)*x i)
  simp_rw [sub_mul,sum_sub_distrib]

theorem matrixOperator_norm_le (M : Frobenius I J) : ‖matrixOperator M‖ ≤ ‖M‖ := by
  apply opNorm_le_bound _ (norm_nonneg _)
  intro x
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [mul_pow,EuclideanSpace.real_norm_sq_eq (matrixOperator M x),
    EuclideanSpace.real_norm_sq_eq M,Fintype.sum_prod_type,mul_comm]
  rw [mul_comm (‖x‖^2),sum_mul]
  simp only [matrixOperator_apply]
  apply sum_le_sum fun j _ => ?_
  rw [EuclideanSpace.real_norm_sq_eq x]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

theorem operatorNorm_lipschitz :
    LipschitzWith 1 (fun M : Frobenius I J => ‖matrixOperator M‖) := by
  apply LipschitzWith.of_dist_le_mul
  intro M N
  rw [NNReal.coe_one,one_mul,dist_eq_norm]
  calc
    _ ≤ ‖matrixOperator M-matrixOperator N‖ := by
      simpa only [dist_eq_norm,NNReal.coe_one,one_mul] using (lipschitzWith_one_norm (E:=EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ J)).dist_le_mul (matrixOperator M) (matrixOperator N)
    _ ≤ _ := by rw [← matrixOperator_sub]; exact matrixOperator_norm_le _

theorem smooth_operator_profile {ε : ℝ} (he : 0 < ε) :
    ∃ r : Frobenius I J → ℝ, ContDiff ℝ ∞ r ∧ LipschitzWith 1 r ∧
      (∀ M, ‖matrixOperator M‖+ε ≤ r M ∧ r M ≤ ‖matrixOperator M‖+3*ε) ∧
      ∀ M, ‖fderiv ℝ r M‖ ≤ 1 :=
  smooth_lipschitz_majorant volume _ operatorNorm_lipschitz he

/-- A Frobenius-space profile costs no more than the tested derivative
of the matrix field itself, even when the operator norm has kinks. -/
theorem profile_chain_bound {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (R : D → Frobenius I J) (r : Frobenius I J → ℝ) {x : D}
    (hR : DifferentiableAt ℝ R x) (hr : DifferentiableAt ℝ r (R x))
    (hLip : LipschitzWith 1 r) (v : D) :
    |fderiv ℝ (r ∘ R) x v| ≤ ‖fderiv ℝ R x v‖ := by
  rw [fderiv_comp x hr hR,comp_apply,← Real.norm_eq_abs]
  have h := (fderiv ℝ r (R x)).le_opNorm (fderiv ℝ R x v)
  exact h.trans ((mul_le_mul_of_nonneg_right
    (by simpa using norm_fderiv_le_of_lipschitz ℝ (x₀:=R x) hLip) (norm_nonneg _)).trans_eq (one_mul _))

end Matrices

end
end ColdStartV13.VisitOperatorProfile
