import ColdStartV13.VisitNativeDensityIBP
import ColdStartV13.ExponentialSquareMoment
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
namespace ColdStartV13.VisitGaussianHaarDominator
open MeasureTheory Module Set
open ColdStartV13.VisitNativeDensityIBP ColdStartV13.RelativeDeBruijn ColdStartV13.ExponentialSquareMoment
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
set_option maxHeartbeats 450000
/-- The native norm may be the sup norm of a product, not the Hilbert norm. -/
theorem poly_gaussian_int (m : Measure E) [m.IsAddHaarMeasure] (a : ℝ) (ha : 0<a) (n : ℕ) :
    Integrable (fun x : E => Real.exp (-a*‖x‖^2)*(1+‖x‖)^n) m := by
  let D := finrank ℝ E+1
  let K := (↑(n+D):ℝ)
  let B := Real.exp (K^2/(4*a))
  have hD : (finrank ℝ E : ℝ) < (D : ℝ) := by dsimp [D]; push_cast; linarith
  apply ((integrable_one_add_norm (μ:=m) hD).const_mul B).mono' (by fun_prop)
  apply ae_of_all; intro x
  let r := ‖x‖
  have hr : 0≤r := norm_nonneg x
  change ‖Real.exp (-a*r^2)*(1+r)^n‖ ≤ B*(1+r)^(-(D:ℝ))
  rw [Real.norm_of_nonneg (by positivity),Real.rpow_neg (by positivity),Real.rpow_natCast,← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos (by positivity) D)).2
  have hbase : 1+r ≤ Real.exp r := by linarith only [Real.add_one_le_exp r]
  have hsq : -a*r^2+K*r ≤ K^2/(4*a) := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith only [sq_nonneg (2*a*r-K)]
  calc
    Real.exp (-a*r^2)*(1+r)^n*(1+r)^D = Real.exp (-a*r^2)*(1+r)^(n+D) := by rw [pow_add]; ring
    _ ≤ Real.exp (-a*r^2)*(Real.exp r)^(n+D) := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hbase (n+D)) (Real.exp_pos _).le
    _ = Real.exp (-a*r^2+K*r) := by rw [Real.exp_add,Real.exp_nat_mul]
    _ ≤ B := Real.exp_le_exp.mpr hsq

theorem moment (m : Measure E) [m.IsAddHaarMeasure] (a : ℝ) (ha : 0<a) :
    HasMoment (densityLaw m (fun x : E=>Real.exp (-a*‖x‖^2))) := by
  refine ⟨a/2,by positivity,?_⟩
  apply (density_integrable m _ _ (by fun_prop) (fun x=>(Real.exp_pos _).le)).2
  convert poly_gaussian_int m (a/2) (by positivity) 0 using 1
  funext x; simp only [pow_zero,mul_one,← Real.exp_add]; congr 1; ring
end
end ColdStartV13.VisitGaussianHaarDominator
#print axioms ColdStartV13.VisitGaussianHaarDominator.poly_gaussian_int
#print axioms ColdStartV13.VisitGaussianHaarDominator.moment
