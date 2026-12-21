import ColdStartV13.VisitImpulseLocalClockOriginPair
import Mathlib.MeasureTheory.Function.L2Space

/-! L² products needed for the genuine physical skew cutoff; the two
fields may have different types and are on one unchanged source law. -/
namespace ColdStartV13.VisitImpulseTestIntegrability
open MeasureTheory InnerProductSpace
noncomputable section
variable {A E F:Type*} [MeasurableSpace A] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ:Measure A}

theorem pair {P R:A→E} (hP:MemLp P 2 μ) (hR:MemLp R 2 μ) :
    Integrable (fun y=>inner ℝ (P y) (R y)) μ := by
  have hI:Integrable (fun y=>‖R y‖^2+‖P y‖^2) μ :=
    ((memLp_two_iff_integrable_sq_norm hR.aestronglyMeasurable).mp hR).add
      ((memLp_two_iff_integrable_sq_norm hP.aestronglyMeasurable).mp hP)
  apply hI.mono' (hP.aestronglyMeasurable.inner hR.aestronglyMeasurable)
  apply ae_of_all
  intro y
  rw [Real.norm_eq_abs]
  simpa only [inv_one,one_mul,one_pow] using
    VisitImpulseLocalClockOriginPair.young (R y) (P y) (show 0<(1:ℝ) by norm_num)

theorem bounded_apply {D:A→(E→L[ℝ]F)} {V:A→E}
    (hV:MemLp V 2 μ) {K:ℝ} (hK:0≤K) (hD:∀y,‖D y‖≤K)
    (hM:AEStronglyMeasurable (fun y=>D y (V y)) μ) :
    MemLp (fun y=>D y (V y)) 2 μ := by
  refine (hV.norm.const_smul K).mono hM (ae_of_all _ fun y=>?_ )
  change ‖D y (V y)‖ ≤ |K*‖V y‖|
  rw [abs_of_nonneg (mul_nonneg hK (norm_nonneg _))]
  exact ((D y).le_opNorm (V y)).trans (mul_le_mul_of_nonneg_right (hD y) (norm_nonneg _))

end
end ColdStartV13.VisitImpulseTestIntegrability
#print axioms ColdStartV13.VisitImpulseTestIntegrability.pair
#print axioms ColdStartV13.VisitImpulseTestIntegrability.bounded_apply
