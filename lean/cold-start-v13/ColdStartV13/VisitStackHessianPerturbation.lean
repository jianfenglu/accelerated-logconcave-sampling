import Mathlib.Analysis.Normed.Operator.Basic
import ColdStartV13.VisitStackAmbientCurvature

namespace ColdStartV13.VisitStackHessianPerturbation
noncomputable section
variable {E Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [NormedSpace ℝ Y] in
/-- Keep coefficient one on the original chart Hessian by paying
the cross term at the manuscript perturbation scale a. -/
theorem young_norm (v w : Y) {a : ℝ} (ha : 0<a) :
    ‖v+w‖^2≤(1+a)*‖v‖^2+(1+a⁻¹)*‖w‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg (v+w)) (norm_add_le v w) 2
  refine h.trans ?_
  have hd : (‖v‖+‖w‖)^2*a≤((1+a)*‖v‖^2+(1+a⁻¹)*‖w‖^2)*a := by
    rw [add_mul,mul_assoc,show (1+a⁻¹)*‖w‖^2*a=(a+1)*‖w‖^2 by
      field_simp [ha.ne']]
    nlinarith only [sq_nonneg (a*‖v‖-‖w‖)]
  exact le_of_mul_le_mul_right hd ha

/-- Apply the actual native curvature factor to the original read
plus the true tested stack perturbation. The excess is O_q(a)
times H_*, without weakening the leading unit H_j coefficient. -/
theorem gram_shift (G : E→L[ℝ]Y) (u w : E) {a M C H : ℝ}
    (ha : 0<a) (ha₁ : a≤1) (hM : 0≤M) (hC : 0≤C) (hH : 0≤H)
    (hG : ‖G‖^2≤M*a) (hu : ‖G u‖^2≤H) (hw : ‖w‖^2≤C*a*H) :
    ‖G (u+w)‖^2≤‖G u‖^2+(1+2*M*C)*a*H := by
  have hW := (pow_le_pow_left₀ (norm_nonneg (G w)) (G.le_opNorm w) 2).trans_eq (mul_pow _ _ 2)
  have hWW : ‖G w‖^2≤M*C*a^2*H :=
    hW.trans ((mul_le_mul hG hw (sq_nonneg _) (by positivity)).trans_eq (by ring))
  have hK : (1+a⁻¹)*(M*C*a^2*H)≤2*M*C*a*H := by
    have hA : (1+a⁻¹)*a^2≤2*a := by
      have hEq : (1+a⁻¹)*a^2=a*(1+a) := by field_simp [ha.ne'] ; ring
      rw [hEq]
      have hh := mul_le_mul_of_nonneg_left (show 1+a≤(2:ℝ) by linarith) ha.le
      simpa only [mul_comm a 2] using hh
    have h := mul_le_mul_of_nonneg_right hA (show 0≤M*C*H by positivity)
    convert h using 1 <;> ring
  rw [map_add]
  calc
    _ ≤ (1+a)*‖G u‖^2+(1+a⁻¹)*‖G w‖^2 := young_norm _ _ ha
    _ ≤ ‖G u‖^2+a*H+2*M*C*a*H := by
      have h₀ := mul_le_mul_of_nonneg_left hu ha.le
      have h₁ := (mul_le_mul_of_nonneg_left hWW (by positivity : 0≤1+a⁻¹)).trans hK
      nlinarith only [h₀,h₁]
    _ = _ := by ring

#print axioms gram_shift
end
end ColdStartV13.VisitStackHessianPerturbation
