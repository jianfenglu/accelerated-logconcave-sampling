import ColdStartV13.KineticVariance
import ColdStartV13.StandardAxiomAudit

/-! Exact original fixed-length/variance cancellation with true near-optimal
plan slack; does not assume or need the later integrated Lyapunov result. -/
namespace ColdStartV13.KineticRandomSlack
open ColdStartV13.KineticVariance
noncomputable section

theorem transport_cancel_with_slack {A h hx Rz Rb L zW bW bP gap vI e : ℝ}
    (h₁ : Rb-e ≤ A-h-zW+Rz) (h₂ : Rz+h/2-e ≤ A-L+bW+Rb)
    (hplane : hx-gap-vI ≤ L+(bP-bW)) :
    zW-bP ≤ -hx/2+(A-hx)/2+3*(A-h)/2+gap+vI+2*e := by
  linarith only [h₁,h₂,hplane]

/-- One selected plan per endpoint, with half-quadratic cost tolerance η
and physical length b≥ell/2. The total current slack is at most 8η/ell². -/
theorem current_pointwise_random {ξ ell b A h hx L Rz Rb zW bW bP gap vI Q Qout η : ℝ}
    (hell : 0 < ell) (hξ : 0 ≤ ξ) (hξ₁ : ξ ≤ 1) (hb : ell/2 ≤ b ∧ b ≤ ell)
    (hhx : 0 ≤ hx) (hA₁ : hx ≤ A) (hA₂ : h ≤ A) (hgap : 0 ≤ gap) (hI : 0 ≤ vI)
    (hη : 0 ≤ η)
    (h₁ : Rb-η/b^2 ≤ A-h-zW+Rz) (h₂ : Rz+h/2-η/b^2 ≤ A-L+bW+Rb)
    (hplane : hx-gap-vI ≤ L+(bP-bW))
    (href : zW-bP = ell/b*((refresh ξ)⁻¹*Qout-Q)) :
    Qout-refresh ξ*Q ≤ -hx/8+(A-hx)/2+3*(A-h)/2+gap+vI+8*η/ell^2 := by
  have he : 0 ≤ η/b^2 := by positivity
  have h := current_pointwise hell hξ hξ₁ hb hhx
    (hA₁.trans (le_add_of_nonneg_right he)) (hA₂.trans (le_add_of_nonneg_right he)) hgap hI
    (show Rb ≤ (A+η/b^2)-h-zW+Rz by linarith only [h₁])
    (show Rz+h/2 ≤ (A+η/b^2)-L+bW+Rb by linarith only [h₂]) hplane href
  have hb' : 0 < b := (div_pos hell (by norm_num : 0 < (2:ℝ))).trans_le hb.1
  have hsq : ell^2 ≤ 4*b^2 := by
    have hs := (sq_le_sq₀ (by positivity : 0 ≤ ell/2) hb'.le).mpr hb.1
    nlinarith only [hs]
  have hError : 2*(η/b^2) ≤ 8*η/ell^2 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (sq_pos_of_pos hb') (sq_pos_of_pos hell)]
    nlinarith only [mul_le_mul_of_nonneg_left hsq hη]
  linarith only [h,hError]

end
end ColdStartV13.KineticRandomSlack
#assert_standard_axioms ColdStartV13.KineticRandomSlack.transport_cancel_with_slack
#assert_standard_axioms ColdStartV13.KineticRandomSlack.current_pointwise_random
