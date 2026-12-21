import ColdStartV13.VisitFejerSineMoments
import Mathlib.Analysis.Fourier.AddCircle

namespace ColdStartV13.VisitFejerSineSeries
open Set MeasureTheory Real Filter
open scoped Interval Topology
open ColdStartV13.Quadrature ColdStartV13.VisitFejerSineMoments
noncomputable section
set_option maxHeartbeats 1000000
local instance : Fact (0<Real.pi) := ⟨Real.pi_pos⟩
def f : C(AddCircle Real.pi,ℂ) :=
  ⟨AddCircle.liftIco Real.pi 0 (fun x=>(Real.pi/2*Real.sin x:ℝ)),by
    apply AddCircle.liftIco_zero_continuous
    · simp
    · exact (Complex.continuous_ofReal.comp (continuous_const.mul continuous_sin)).continuousOn⟩
theorem f_at (x : ℝ) (hx : x∈Ico (0:ℝ) π) : f (x:AddCircle π)=(π/2*sin x:ℝ) :=
  AddCircle.liftIco_zero_coe_apply (f:=fun x=>(↑(π/2*sin x):ℂ)) hx
theorem exponential (k : ℤ) (x : ℝ) :
    fourier k (x:AddCircle π)=((cos (2*(k:ℝ)*x):ℝ):ℂ)+Complex.I*(sin (2*(k:ℝ)*x):ℝ) := by
  rw [fourier_coe_apply]
  have he : (2:ℂ)*(π:ℝ)*Complex.I*(k:ℂ)*(x:ℝ)/(π:ℝ)= ((2*(k:ℝ)*x:ℝ):ℂ)*Complex.I := by
    push_cast
    field_simp [show (π:ℂ)≠0 by exact_mod_cast Real.pi_pos.ne']
  rw [he,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin,mul_comm (Complex.sin _)]
theorem coeff (k : ℤ) : fourierCoeff f k=((1/(1-4*(k:ℝ)^2):ℝ):ℂ) := by
  rw [fourierCoeff_eq_intervalIntegral (a:=0),zero_add]
  have h : (∫x in (0:ℝ)..π,fourier (-k) (x:AddCircle π) • f (x:AddCircle π)) =
      ∫x in (0:ℝ)..π,((π/2*sin x*cos (2*(k:ℝ)*x):ℝ):ℂ) -
        Complex.I*((π/2*sin x*sin (2*(k:ℝ)*x):ℝ):ℂ) := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le,intervalIntegral.integral_of_le Real.pi_pos.le,
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    dsimp only []
    rw [f_at x ⟨hx.1.le,hx.2⟩,exponential]
    simp only [Int.cast_neg,show 2 * -(k:ℝ)*x = -(2*(k:ℝ)*x) from by ring,cos_neg,sin_neg,smul_eq_mul]
    push_cast; ring
  rw [h,intervalIntegral.integral_sub ((by fun_prop : Continuous (fun x : ℝ=>((π/2*sin x*cos (2*(k:ℝ)*x):ℝ):ℂ))).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun x : ℝ=>Complex.I*((π/2*sin x*sin (2*(k:ℝ)*x):ℝ):ℂ))).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal,intervalIntegral.integral_ofReal]
  have hC : (∫x in (0:ℝ)..π,π/2*sin x*cos (2*(k:ℝ)*x))=(π/2)*(2/(1-4*(k:ℝ)^2)) := by
    have he : (fun x : ℝ=>π/2*sin x*cos (2*(k:ℝ)*x))=fun x=>π/2*(sin x*cos (2*(k:ℝ)*x)) := funext (fun x=>by ring)
    rw [he,intervalIntegral.integral_const_mul,cos_moment]
  have hS : (∫x in (0:ℝ)..π,π/2*sin x*sin (2*(k:ℝ)*x))=0 := by
    have he : (fun x : ℝ=>π/2*sin x*sin (2*(k:ℝ)*x))=fun x=>π/2*(sin x*sin (2*(k:ℝ)*x)) := funext (fun x=>by ring)
    rw [he,intervalIntegral.integral_const_mul,sin_moment,mul_zero]
  rw [hC,hS,Complex.ofReal_zero,mul_zero,sub_zero,Complex.real_smul,← Complex.ofReal_mul]
  congr 1
  have hh : 1/(π:ℝ)*(π/2)=1/2 := by field_simp [pi_pos.ne']
  rw [← mul_assoc,hh]
  ring
end
end ColdStartV13.VisitFejerSineSeries
#print axioms ColdStartV13.VisitFejerSineSeries.coeff
