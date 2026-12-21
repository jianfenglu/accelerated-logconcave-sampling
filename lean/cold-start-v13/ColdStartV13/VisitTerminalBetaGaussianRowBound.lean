import ColdStartV13.VisitTerminalBetaGaussianJet

namespace ColdStartV13.VisitTerminalBetaGaussianRowBound
open Real
open ColdStartV13.VisitTerminalBetaGaussianJet
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A literal positive Gaussian factor pays its own residual. This
uniform derivative envelope has no inverse likelihood and is affine
in the old raw row norm once centerDeriv is inserted. -/
theorem bound (χ : ℝ) {b : ℝ} (hv : 0<var χ b) (z : E×E) (o : E) :
    |weight χ b z o*rate χ b z o| ≤
      ((1+2*var χ b)/(var χ b))*‖centerDeriv z b‖+|varDeriv χ b|/(var χ b) := by
  let V := var χ b
  let R := center z b-o
  let t := ‖R‖^2/(2*V)
  let w := exp (-t)
  have hV : 0<V := hv
  have ht : 0≤t := div_nonneg (sq_nonneg _) (by positivity)
  have hw : 0<w := exp_pos _
  have hw₁ : w≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have hExp : t≤exp t := by linarith [add_one_le_exp t]
  have htw : w*t≤1 := by
    calc
      w*t ≤ w*exp t := mul_le_mul_of_nonneg_left hExp hw.le
      _ = 1 := by unfold w; rw [←exp_add,neg_add_cancel,exp_zero]
  have hsq : w*‖R‖^2≤2*V := by
    have h := mul_le_mul_of_nonneg_left htw (show 0≤2*V by positivity)
    change (2*V)*(w*(‖R‖^2/(2*V)))≤(2*V)*1 at h
    convert h using 1
    · field_simp [hV.ne']
    · ring
  have hR : w*‖R‖≤1+2*V := by
    have h1 : ‖R‖≤1+‖R‖^2 := by nlinarith [sq_nonneg (‖R‖-1)]
    exact (mul_le_mul_of_nonneg_left h1 hw.le).trans (by rw [mul_add,mul_one]; linarith)
  have hlin : |w*(-inner ℝ R (centerDeriv z b)/V)|≤(1+2*V)/V*‖centerDeriv z b‖ := by
    rw [abs_mul,abs_of_pos hw,abs_div,abs_neg,abs_of_pos hV]
    calc
      _ ≤ w*((‖R‖*‖centerDeriv z b‖)/V) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) hV.le) hw.le
      _ = (w*‖R‖)/V*‖centerDeriv z b‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hR hV.le) (norm_nonneg _)
  have hq : |w*(‖R‖^2*varDeriv χ b/(2*V^2))|≤|varDeriv χ b|/V := by
    rw [abs_mul,abs_of_pos hw,abs_div,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_nonneg (by positivity:0≤2*V^2)]
    calc
      _ = (w*‖R‖^2)*|varDeriv χ b|/(2*V^2) := by ring
      _ ≤ (2*V)*|varDeriv χ b|/(2*V^2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq (abs_nonneg _)) (by positivity)
      _ = _ := by field_simp [hV.ne']
  have hwEq : weight χ b z o = w := by
    dsimp only [weight,w,t,R,V]
    rw [neg_div]
  rw [hwEq]
  change |w*(-inner ℝ R (centerDeriv z b)/V+
    ‖R‖^2*varDeriv χ b/(2*V^2))|≤_
  rw [mul_add]
  exact (abs_add_le ..).trans (add_le_add hlin hq)

end
end ColdStartV13.VisitTerminalBetaGaussianRowBound
#print axioms ColdStartV13.VisitTerminalBetaGaussianRowBound.bound
