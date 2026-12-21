import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Real.Sqrt

/-! Convert a checked same-tape second-moment estimate to its RMS form
without adding positivity or moment premises for the individual positions. -/
namespace ColdStartV13.V0704TapeRMS
open MeasureTheory
noncomputable section

theorem lpNorm_le_of_integral_sq_le {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    {μ : Measure Ω} {f : Ω→F} {a : ℝ} (ha : 0≤a) (hf : AEStronglyMeasurable f μ)
    (hs : (∫ w,‖f w‖^2 ∂μ)≤a^2) : lpNorm f 2 μ≤a := by
  have h : (∫ w,‖f w‖^2 ∂μ)=(lpNorm f 2 μ)^2 := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf]
    simp only [ENNReal.toReal_ofNat,Real.rpow_two]
    rw [←one_div,←Real.sqrt_eq_rpow]
    exact (Real.sq_sqrt (integral_nonneg (fun _=>sq_nonneg _))).symm
  exact le_of_sq_le_sq (h.symm.trans_le hs) ha

end
end ColdStartV13.V0704TapeRMS
#print axioms ColdStartV13.V0704TapeRMS.lpNorm_le_of_integral_sq_le
