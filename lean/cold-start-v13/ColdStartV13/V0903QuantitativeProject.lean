import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import ColdStartV13.StandardAxiomAudit

/-! Numeric assembly of §6.4. In particular C₀−Cpre is bounded only
*after* length integration by parts. It need not have any pointwise sign.
The J and K arguments below are survival integrals; conversions from
sampled-length averages and absolute length-density slopes are contained
in b₁,b₂,b₃. Thus the final K/32 is not charged again for an endpoint. -/
namespace ColdStartV13.V0903QuantitativeProject
open Real
noncomputable section

/-- Cauchy's cross cost leaves an exact K/32, with no smoothness
or sign assumption on the pairing itself. -/
theorem cross {J K : ℝ} (j : 0≤J) (k : 0≤K) (b : ℝ) :
    b*sqrt (J*K)≤8*b^2*J+K/32 := by
  rw [Real.sqrt_mul j]
  have h : 0≤(16*b*sqrt J-sqrt K)^2 := sq_nonneg _
  rw [sub_sq,mul_pow,Real.sq_sqrt j,Real.sq_sqrt k] at h
  nlinarith only [h]

/-- A, B, C and P are respectively the length averages of C_f,
C_(1/p), C_0 and C_pre, and N is the actual refreshed endpoint. The
four estimates are separate: the third price is an integrated signed
inequality, and the fourth price only uses the genuine refresh drop.
The constant multiplying M is exactly 1/8 independently of all bills. -/
theorem actual {A B C P N Cnow M I T G iStar J K qJ cG b₁ b₂ b₃ : ℝ}
    (a₁ : 0≤b₁) (a₂ : 0≤b₂) (a₃ : 0≤b₃) (j : 0≤J) (k : 0≤K)
    (first : A-B≤b₁*J)
    (diagonal : B-C≤b₂*(J+sqrt (J*K)))
    (time : C-P≤b₃*(J+sqrt (J*K))+iStar)
    (refresh : P-N≤cG*G)
    (priceJ : J≤I+qJ*T) (priceK : K≤4*M+iStar) :
    let c := b₁+b₂+b₃+8*(b₂+b₃)^2
    (A-Cnow)-M/8-(c*(I+qJ*T)+(33/32)*iStar+cG*G)≤N-Cnow := by
  intro c
  have hc : 0≤c := by dsimp [c];positivity
  have e : A-N≤c*J+K/32+iStar+cG*G := by
    dsimp only [c]
    nlinarith only [first,diagonal,time,refresh,cross j k (b₂+b₃)]
  linarith only [e,mul_le_mul_of_nonneg_left priceJ hc,priceK]

end
end ColdStartV13.V0903QuantitativeProject
#assert_standard_axioms ColdStartV13.V0903QuantitativeProject.cross
#assert_standard_axioms ColdStartV13.V0903QuantitativeProject.actual
