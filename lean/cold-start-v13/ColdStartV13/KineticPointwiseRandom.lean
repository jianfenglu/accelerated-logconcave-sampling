import ColdStartV13.KineticRandomPointwiseCore

/-! One-fibre comparison after the actual randomized endpoint KL cancellation. -/
namespace ColdStartV13.KineticPointwiseRandom
open ColdStartV13.KineticRandomSlack ColdStartV13.KineticVariance
noncomputable section

/-- The norm-normalized current comparison on one physical length and
variance. The inputs are the already-cancelled Gaussian comparison,
the verified crossed supporting plane, and the exact refresh identity. -/
theorem current_pointwise_from_actual {ξ ell b A h hx L zW bW bP gap vI Q Qout η : ℝ}
    (hell : 0 < ell) (hξ : 0 ≤ ξ) (hξ₁ : ξ ≤ 1) (hb : ell/2 ≤ b ∧ b ≤ ell)
    (hhx : 0 ≤ hx) (hA₁ : hx ≤ A) (hA₂ : h ≤ A) (hgap : 0 ≤ gap) (hI : 0 ≤ vI)
    (hη : 0 ≤ η)
    (hCmp : zW-bW ≤ 2*A-3*h/2-L+2*η/b^2)
    (hPlane : hx-gap-vI ≤ L+(bP-bW))
    (hRef : zW-bP = ell/b*((refresh ξ)⁻¹*Qout-Q)) :
    Qout-refresh ξ*Q ≤ -hx/8+(A-hx)/2+3*(A-h)/2+gap+vI+8*η/ell^2 := by
  let Rb := A-h-zW+η/b^2
  have h₁ : Rb-η/b^2 ≤ A-h-zW+0 := by unfold Rb; linarith only
  have h₂ : 0+h/2-η/b^2 ≤ A-L+bW+Rb := by
    unfold Rb
    rw [mul_div_assoc (2:ℝ) η (b^2)] at hCmp
    linarith only [hCmp]
  exact current_pointwise_random hell hξ hξ₁ hb hhx hA₁ hA₂ hgap hI hη h₁ h₂ hPlane hRef

end
end ColdStartV13.KineticPointwiseRandom

#print axioms ColdStartV13.KineticPointwiseRandom.current_pointwise_from_actual

#assert_standard_axioms ColdStartV13.KineticPointwiseRandom.current_pointwise_from_actual
