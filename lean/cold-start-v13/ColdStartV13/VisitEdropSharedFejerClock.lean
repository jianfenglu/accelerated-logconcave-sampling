import ColdStartV13.VisitInitialSignedPairFTC
import ColdStartV13.VisitActualFejerDiscrepancy

/-! The Fejér cumulative discrepancy in the original signed clock is
literally the one in the gain-time absorption theorem. No independent
atomic normalization or sign is introduced. -/
namespace ColdStartV13.VisitEdropSharedFejerClock
open Set MeasureTheory Finset
open Quadrature VisitController VisitInitialSignedPairFTC VisitPathComparisonScalar
noncomputable section

theorem cumulative {p : ℕ} (hp : 1≤p) (t : ℝ) :
    initialCDF p t = (VisitActualFejerDiscrepancy.ν (gridN p)).real (Icc 0 t) := by
  rw [VisitActualFejerDiscrepancy.cdf_eq]
  unfold initialCDF VisitInitialSignedPairFTC.cdf VisitFejerCumulative.cdf
  rw [order_gridN p hp,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : node ((2^p)^2) j≤2*t
  · have h' : t∈Ici (node ((2^p)^2) j/2) := by
      change node ((2^p)^2) j/2≤t
      linarith
    rw [Set.indicator_of_mem h',ite_eq_left h]
    ring
  · have h' : t∉Ici (node ((2^p)^2) j/2) := by
      change ¬node ((2^p)^2) j/2≤t
      intro hn
      apply h
      linarith
    rw [Set.indicator_of_notMem h',ite_eq_right h,zero_div]

theorem coefficient {p : ℕ} (hp : 1≤p) (t : ℝ) :
    initialCDF p t-t=massMismatch (VisitActualFejerDiscrepancy.ν (gridN p)) t := by
  rw [massMismatch,cumulative hp t]

theorem timeAverage {p : ℕ} (hp : 1≤p) (μ : Measure ℝ) (D : ℝ→ℝ→ℝ) :
    (∫ s,s*(∫ t in (0:ℝ)..(1/2),(initialCDF p t-t)*D t s) ∂μ)=
      timeAvg μ (1/2) (fun t s=>s*massMismatch (VisitActualFejerDiscrepancy.ν (gridN p)) t*D t s) := by
  unfold timeAvg
  apply integral_congr_ae (ae_of_all _ (fun s=>?_))
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  change s*((initialCDF p t-t)*D t s)=
    s*massMismatch (VisitActualFejerDiscrepancy.ν (gridN p)) t*D t s
  rw [coefficient hp t,mul_assoc]

end
end ColdStartV13.VisitEdropSharedFejerClock
#print axioms ColdStartV13.VisitEdropSharedFejerClock.cumulative
#print axioms ColdStartV13.VisitEdropSharedFejerClock.coefficient
#print axioms ColdStartV13.VisitEdropSharedFejerClock.timeAverage
