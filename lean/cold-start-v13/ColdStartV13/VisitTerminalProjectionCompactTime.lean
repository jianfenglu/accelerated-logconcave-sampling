import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Ring

namespace ColdStartV13.VisitTerminalProjectionCompactTime

open MeasureTheory Set
noncomputable section

/-- Integrate the exact physical shear rate against the genuine compact
s-window. No division by the shear parameter is taken at a window end. -/
theorem compact_shear (P dP D dD T C : ℝ→ℝ) (c : ℝ) {lo hi : ℝ}
    (hlo : lo ≤ hi) (hP : ContinuousOn P (Icc lo hi))
    (hD : ContinuousOn D (Icc lo hi))
    (hdP : ∀ s∈Ioo lo hi, HasDerivAt P (dP s) s)
    (hdD : ∀ s∈Ioo lo hi, HasDerivAt D (dD s) s)
    (hintP : IntervalIntegrable dP volume lo hi) (hintD : IntervalIntegrable dD volume lo hi)
    (hintT : IntervalIntegrable (fun s => P s*T s) volume lo hi)
    (hintC : IntervalIntegrable (fun s => P s*C s) volume lo hi)
    (hP₀ : P lo=0) (hP₁ : P hi=0)
    (hphys : ∀ s ∈ Icc lo hi, dD s = c*T s+C s) :
    c*(∫ s in lo..hi, P s*T s) =
      -(∫ s in lo..hi, dP s*D s)-(∫ s in lo..hi, P s*C s) := by
  have h' : (∫ s in lo..hi, P s*dD s) = -(∫ s in lo..hi, dP s*D s) := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (by simpa only [uIcc_of_le hlo] using hP)
      (by simpa only [uIcc_of_le hlo] using hD)
      (by simpa only [min_eq_left hlo,max_eq_right hlo] using hdP)
      (by simpa only [min_eq_left hlo,max_eq_right hlo] using hdD) hintP hintD
    simpa only [hP₀,hP₁,zero_mul,sub_zero,zero_sub] using h
  have h'' : (∫ s in lo..hi, P s*dD s) = ∫ s in lo..hi, c*(P s*T s)+P s*C s := by
    apply intervalIntegral.integral_congr
    intro s hs
    change P s*dD s=c*(P s*T s)+P s*C s
    rw [hphys s (by simpa only [uIcc_of_le hlo] using hs)]
    ring
  rw [intervalIntegral.integral_add (hintT.const_mul c) hintC,
    intervalIntegral.integral_const_mul] at h''
  linarith

#print axioms compact_shear
end
end ColdStartV13.VisitTerminalProjectionCompactTime
