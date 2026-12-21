import ColdStartV13.V0903QuantitativeLengthCross
import ColdStartV13.VisitLengthEnds

/-! The length cutoff must not multiply the coefficient of the physical path
maximum. Choose Young's scale to be the cutoff itself before telescoping the
four genuine prices. The cutoff is allowed to enlarge the direct bills. -/
namespace ColdStartV13.V0903QuantitativeTerminalCoupon
open MeasureTheory Real
open VisitLengthEnds (cutoffConstant)
open scoped ENNReal
noncomputable section

theorem cutoff_pos {L:ℝ}(hL:1≤L):0<cutoffConstant L:=by
  unfold cutoffConstant
  have :0<L:=lt_of_lt_of_le zero_lt_one hL
  positivity

/-- Extended-real form matching the last line of NativeNoisyLength.
The tail of the curvature is charged independently of the global M. -/
theorem charge {r:ℝ}(hr:0<r)(M Y:ℝ≥0∞):
    ENNReal.ofReal ((32*r)⁻¹)*(ENNReal.ofReal r*(4*M)+Y)=
      ENNReal.ofReal (1/8)*M+ENNReal.ofReal ((32*r)⁻¹)*Y:=by
  rw [mul_add]
  congr 1
  have h:ENNReal.ofReal ((32*r)⁻¹)*ENNReal.ofReal r*4=ENNReal.ofReal (1/8):=by
    rw [←ENNReal.ofReal_mul (by positivity),show (4:ℝ≥0∞)=ENNReal.ofReal 4 by norm_num,←ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [ne_of_gt hr]; ring
  calc
    _ = (ENNReal.ofReal ((32*r)⁻¹)*ENNReal.ofReal r*4)*M:=by ring
    _ = _:=by rw [h]

/-- Numerical combination of the signed prices supplied by the three
projection legs and refresh. Only the diagonal leg spends an M/8 coupon.
No absolute value, nonnegativity, or pointwise price is required for the
time-derivative leg. -/
theorem realized {A B C P N Cnow M U Y F T G b r:ℝ}
    (hr:0<r)(first:A-B≤F)(time:C-P≤T)(refresh:P-N≤G)
    (diag:B-C≤(b+8*r*b^2)*U+(32*r)⁻¹*(r*(4*M)+Y)):
    (A-Cnow)-M/8-(F+(b+8*r*b^2)*U+(32*r)⁻¹*Y+T+G)≤N-Cnow:=by
  have eq:(32*r)⁻¹*(r*(4*M)+Y)=M/8+(32*r)⁻¹*Y:=by
    rw [mul_add]
    congr 1
    field_simp [ne_of_gt hr]; ring
  rw [eq] at diag
  linarith only [first,time,refresh,diag]

end
end ColdStartV13.V0903QuantitativeTerminalCoupon
#assert_standard_axioms ColdStartV13.V0903QuantitativeTerminalCoupon.charge
#assert_standard_axioms ColdStartV13.V0903QuantitativeTerminalCoupon.realized
