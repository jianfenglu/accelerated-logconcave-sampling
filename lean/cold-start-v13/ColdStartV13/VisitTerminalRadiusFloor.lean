import ColdStartV13.VisitTerminalCenterBudget
import ColdStartV13.VisitTerminalAllNodeTape
namespace ColdStartV13.VisitTerminalRadiusFloor
open ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree ColdStartV13.Quadrature ColdStartV13.QuadratureError
open ColdStartV13.VisitTerminalCenterBudget ColdStartV13.VisitTerminalBlockPrice
open scoped NNReal
noncomputable section
theorem floor {p:ℕ} {q:ℝ} (hq:0<q) (hu:q≤1) (i:Clock p) (l:List (Clock p)) {k:ℕ} (h:l.length≤k) :
    (q^2)^k/2 ≤ radius q i l := by
  have hn := node_mem_unitInterval ((2^p)^2) i
  have hroot : (1/2:ℝ)≤rootRadius p i := by
    unfold rootRadius
    apply (Real.le_sqrt (by norm_num) (by nlinarith only [hn.1,hn.2,mul_nonneg (sub_nonneg.mpr hn.2) (by linarith [hn.1] : 0≤1+node ((2^p)^2) i)])).mpr
    nlinarith only [hn.1,hn.2,mul_nonneg (sub_nonneg.mpr hn.2) (by linarith [hn.1] : 0≤1+node ((2^p)^2) i)]
  have hs : q^2≤1 := pow_le_one₀ hq.le hu
  have hh : (q^2)^k ≤ (q^2)^l.length := pow_le_pow_of_le_one (sq_nonneg _) hs h
  unfold radius
  nlinarith only [mul_le_mul hroot hh (pow_nonneg (sq_nonneg _) _) (rootRadius_bounds p i).1.le]
theorem price {p:ℕ} {q:ℝ} (hq:0<q) (hu:q≤1) (i:Clock p) (l:List (Clock p)) {k:ℕ} (h:l.length≤k) :
    (radius q i l)⁻¹ ≤ 2*(q⁻¹^2)^k := by
  have H := floor hq hu i l h
  have hr : 0<(q^2)^k/2 := by positivity
  have hl := (inv_le_inv₀ (hr.trans_le H) hr).2 H
  refine hl.trans_eq ?_
  rw [inv_div,inv_pow,inv_pow,div_eq_mul_inv]
end
end ColdStartV13.VisitTerminalRadiusFloor
#print axioms ColdStartV13.VisitTerminalRadiusFloor.price
