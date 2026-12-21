import ColdStartV13.V0106RefreshWeight
import ColdStartV13.VisitTerminalRefreshPrecision
import ColdStartV13.VisitPrecisionAverage

/-! The transported exponential bracket needs no precision derivative of
the physical observable. The only derivative is the explicit OU flow's. -/
namespace ColdStartV13.V0106RefreshBorel
open Set Real MeasureTheory
open VisitPrecisionAverage VisitTerminalRefreshPrecision
noncomputable section

theorem actual (B : ℝ→ℝ) (hB : Measurable B) {t L S : ℝ} (ht : 0≤t) (hL : 1≤L)
    (hS : 0≤S) (hb : ∀ u∈Icc (refresh t 10) (endPoint L), |B u|≤S) :
    |average L (pairing B t)-average L B|≤t*S*V0106RefreshWeight.coeff (endPoint L)/normalization L := by
  have hM : 10≤endPoint L := by unfold endPoint; linarith
  have h := V0106RefreshWeight.actual B hB ht hM
    (fun p hp=>refresh_precision_deriv t ht (by linarith [hp.1])) hS hb
  unfold VisitPrecisionAverage.average
  rw [←sub_div,abs_div,abs_of_pos (normalization_pos hL)]
  exact div_le_div_of_nonneg_right h (normalization_pos hL).le
end
end ColdStartV13.V0106RefreshBorel
#assert_standard_axioms ColdStartV13.V0106RefreshBorel.actual
