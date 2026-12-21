import ColdStartV13.VisitPathLengthFTC
import ColdStartV13.VisitPathComparisonScalar
namespace ColdStartV13.VisitInitialWeightedTimePrice
open Set Filter MeasureTheory
open scoped Interval
open ColdStartV13.VisitPathLengthFTC ColdStartV13.VisitLengthDensity ColdStartV13.VisitLengthHazard
open ColdStartV13.VisitGaussianDirection ColdStartV13.VisitGaussianSupply ColdStartV13.VisitScheduledDriver
open ColdStartV13.VisitPathComparisonScalar
noncomputable section
set_option maxHeartbeats 780000
theorem left_support (d j : ℕ) : ∀ᵐ s ∂law d j, hi/2≤s := by
  rw [law,ae_map_iff (sample_measurable j).aemeasurable measurableSet_Ici]
  apply ae_of_all
  intro ω
  let K := ((readScalar ω j 0)^2+(readScalar ω j 1)^2)/2
  change hi/2≤(hi/2)*(1+Real.sqrt (K/(1+K)))
  exact le_mul_of_one_le_right (by norm_num [hi]) (by linarith [Real.sqrt_nonneg (K/(1+K))])

theorem curvature (d j : ℕ) (K : ℝ→ℝ→ℝ) (c : ℝ) (hc : 0≤c)
    (hK : ∀ᵐ s ∂law d j,∀t∈Icc (0:ℝ) c,0≤K t s)
    (hKi : Integrable (fun s=>∫t in (0:ℝ)..c,K t s) (law d j)) :
    timeAvg (law d j) c K ≤ (2/hi)*timeAvg (law d j) c (fun t s=>s*K t s) := by
  have hi₀ : 0<hi := by norm_num [hi]
  let B := fun s : ℝ=>∫t in (0:ℝ)..c,K t s
  have he : (fun s=>∫t in (0:ℝ)..c,s*K t s)=fun s=>s*B s :=
    funext (fun s=>intervalIntegral.integral_const_mul s (fun t=>K t s))
  have hV : Integrable (fun s=>s*B s) (law d j) := by
    refine (hKi.abs.const_mul hi).mono' ((measurable_id.aestronglyMeasurable).mul hKi.aestronglyMeasurable) ?_
    filter_upwards [support d j] with s hs
    change ‖s*B s‖≤hi*|B s|
    rw [norm_mul,Real.norm_of_nonneg hs.1,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)
  unfold timeAvg
  rw [he,←integral_const_mul]
  apply integral_mono_ae hKi (hV.const_mul _)
  filter_upwards [left_support d j,hK] with s hs hK
  change B s≤(2/hi)*(s*B s)
  have hB : 0≤B s := intervalIntegral.integral_nonneg hc hK
  rw [←mul_assoc]
  apply le_mul_of_one_le_left hB
  rw [div_mul_eq_mul_div,le_div_iff₀ hi₀,one_mul]
  linarith

end
end ColdStartV13.VisitInitialWeightedTimePrice
#print axioms ColdStartV13.VisitInitialWeightedTimePrice.curvature
