import ColdStartV13.Quadrature
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
namespace ColdStartV13.VisitFejerSineMoments
open Set MeasureTheory Real
open scoped Interval
noncomputable section
set_option maxHeartbeats 900000
theorem odd_nonzero (k : ℤ) : (2*(k:ℝ)+1)≠0 := by
  have h : (2*k+1:ℤ)≠0 := by omega
  exact_mod_cast h
theorem at_cos (k : ℤ) : cos ((2*(k:ℝ)+1)*π)=-1 := by
  rw [show (2*(k:ℝ)+1)*π=π+(k:ℝ)*(2*π) from by ring,cos_add_int_mul_two_pi,cos_pi]
theorem at_sin (k : ℤ) : sin ((2*(k:ℝ)+1)*π)=0 := by
  rw [show (2*(k:ℝ)+1)*π=π+(k:ℝ)*(2*π) from by ring,sin_add_int_mul_two_pi,sin_pi]
theorem odd_sin (k : ℤ) : (∫x in (0:ℝ)..π,sin ((2*(k:ℝ)+1)*x))=2/(2*(k:ℝ)+1) := by
  let b := 2*(k:ℝ)+1
  have hd (x : ℝ) : HasDerivAt (fun t=>-cos (b*t)/b) (sin (b*x)) x := by
    have h := ((((hasDerivAt_id' x).const_mul b).cos).neg).div_const b
    convert h using 1
    field_simp [show b≠0 from odd_nonzero k]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>hd x) ((by fun_prop : Continuous (fun x : ℝ=>sin (b*x))).intervalIntegrable _ _)]
  dsimp only [b]
  rw [at_cos,mul_zero,cos_zero]
  ring
theorem odd_cos (k : ℤ) : (∫x in (0:ℝ)..π,cos ((2*(k:ℝ)+1)*x))=0 := by
  let b := 2*(k:ℝ)+1
  have hd (x : ℝ) : HasDerivAt (fun t=>sin (b*t)/b) (cos (b*x)) x := by
    have h := (((hasDerivAt_id' x).const_mul b).sin).div_const b
    convert h using 1
    field_simp [show b≠0 from odd_nonzero k]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>hd x) ((by fun_prop : Continuous (fun x : ℝ=>cos (b*x))).intervalIntegrable _ _)]
  dsimp only [b]
  rw [at_sin,mul_zero,sin_zero,zero_div,sub_self]
theorem cos_moment (k : ℤ) :
    (∫x in (0:ℝ)..π,sin x*cos (2*(k:ℝ)*x))=2/(1-4*(k:ℝ)^2) := by
  have he (x : ℝ) : sin x*cos (2*(k:ℝ)*x) = (1/2:ℝ)*
      (sin ((2*(k:ℝ)+1)*x)+sin ((2*((-k:ℤ):ℝ)+1)*x)) := by
    simp only [Int.cast_neg]
    rw [show (2*(k:ℝ)+1)*x=x+(2*(k:ℝ)*x) from by ring,
      show (2 * -(k:ℝ)+1)*x=x-(2*(k:ℝ)*x) from by ring,sin_add,sin_sub]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add ((by fun_prop : Continuous (fun x : ℝ=>sin ((2*(k:ℝ)+1)*x))).intervalIntegrable _ _) ((by fun_prop : Continuous (fun x : ℝ=>sin ((2*((-k:ℤ):ℝ)+1)*x))).intervalIntegrable _ _),odd_sin,odd_sin,Int.cast_neg]
  have hpos : (2*(k:ℝ)+1)≠0 := odd_nonzero k
  have hneg : (2*(-(k:ℝ))+1)≠0 := by simpa only [Int.cast_neg] using odd_nonzero (-k)
  have he' : 1-4*(k:ℝ)^2=(2*(k:ℝ)+1)*(2*(-(k:ℝ))+1) := by ring
  rw [he',div_add_div (2:ℝ) (2:ℝ) hpos hneg,← mul_div_assoc]
  congr 1
  ring
theorem sin_moment (k : ℤ) : (∫x in (0:ℝ)..π,sin x*sin (2*(k:ℝ)*x))=0 := by
  have he (x : ℝ) : sin x*sin (2*(k:ℝ)*x) = (1/2:ℝ)*
      (cos ((2*((-k:ℤ):ℝ)+1)*x)-cos ((2*(k:ℝ)+1)*x)) := by
    simp only [Int.cast_neg]
    rw [show (2*(k:ℝ)+1)*x=x+(2*(k:ℝ)*x) from by ring,
      show (2 * -(k:ℝ)+1)*x=x-(2*(k:ℝ)*x) from by ring,cos_add,cos_sub]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub ((by fun_prop : Continuous (fun x : ℝ=>cos ((2*((-k:ℤ):ℝ)+1)*x))).intervalIntegrable _ _) ((by fun_prop : Continuous (fun x : ℝ=>cos ((2*(k:ℝ)+1)*x))).intervalIntegrable _ _),odd_cos,odd_cos,sub_self,mul_zero]
end
end ColdStartV13.VisitFejerSineMoments
#print axioms ColdStartV13.VisitFejerSineMoments.cos_moment
#print axioms ColdStartV13.VisitFejerSineMoments.sin_moment
