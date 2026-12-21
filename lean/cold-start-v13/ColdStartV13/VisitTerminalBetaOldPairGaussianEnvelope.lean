import ColdStartV13.VisitFiniteGaussianProjection

namespace ColdStartV13.VisitTerminalBetaOldPairGaussianEnvelope
open Real
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
noncomputable section
variable {S A : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The literal retained/old residual pair has two-sided product
Gaussian bounds. No distribution conditioned on a rare retained
value has been normalized in this inequality. -/
theorem actual (f : S×A→ℝ) (hf : TameRatio f 1) :
    ∃ C L a b : ℝ, 0<C ∧ 0<L ∧ 0<a ∧ 0<b ∧
      (∀ s y,f (s,y)≤C*exp (-a*(‖s‖^2+‖y‖^2))) ∧
      (∀ s y,L*exp (-b*(‖s‖^2+‖y‖^2))≤f (s,y)) := by
  obtain ⟨_,C,L,a,b,D,hC,hL,ha,hb,_,hUp,hLo,_⟩ := hf
  have hSq₁ (s : S) (y : A) : ‖s‖^2+‖y‖^2≤2*‖(s,y)‖^2 := by
    have hs : ‖s‖≤‖(s,y)‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    have hy : ‖y‖≤‖(s,y)‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    linarith only [pow_le_pow_left₀ (norm_nonneg s) hs 2,pow_le_pow_left₀ (norm_nonneg y) hy 2]
  have hSq₂ (s : S) (y : A) : ‖(s,y)‖^2≤‖s‖^2+‖y‖^2 := by
    rw [Prod.norm_def]
    rcases le_total ‖s‖ ‖y‖ with h|h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (sq_nonneg _)
  refine ⟨C,L,a/2,b,hC,hL,by positivity,hb,?_ ,?_⟩
  · intro s y
    apply (hUp _).trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left (hSq₁ s y) ha.le]
  · intro s y
    apply le_trans _ (hLo _)
    exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hSq₂ s y) (neg_nonpos.mpr hb.le))) hL.le

end
end ColdStartV13.VisitTerminalBetaOldPairGaussianEnvelope
#print axioms ColdStartV13.VisitTerminalBetaOldPairGaussianEnvelope.actual
