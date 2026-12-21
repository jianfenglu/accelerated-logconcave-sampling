import ColdStartV13.VisitCoefficientNativeThetaMean
import ColdStartV13.VisitCoefficientNativeZeroGaussian

namespace ColdStartV13.VisitCoefficientActualThetaMean
open MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitCoefficientNativeThetaMean ColdStartV13.VisitCoefficientPhysicalDyadic
open scoped ENNReal
noncomputable section

/-- The actual Φ, Φ⁰ clock derivative has negligible mean in each W/G
output, uniformly in the entering center and the selected original time. -/
theorem actual (target:ℕ):
    ∃Amin:ℕ,∀{d:ℕ}(C:Data d),Amin≤C.A→∀(u:C.ClockChoice)(i:Root C.p)(a:Prefix C.p C.H)
      (term b:Bool)(x:V (Fin d)),
      let γ:=stdGaussian (V (Fin d))
      let Y:=dotTheta C u i a term b x
      Integrable Y (γ.prod γ) ∧ ‖∫z,Y z ∂(γ.prod γ)‖^2≤(base C)⁻¹^target:=by
  obtain ⟨Amin,H⟩:=VisitCoefficientNativeZeroGaussian.actual target
  refine ⟨Amin,?_⟩
  intro d C hA u i a term b x γ Y
  have he:0≤(base C)⁻¹^target:=pow_nonneg (inv_nonneg.mpr (by unfold base;positivity)) _
  exact of_fibre C u i a term x he (H C hA u i a term x).2.1 b
end
end ColdStartV13.VisitCoefficientActualThetaMean
#print axioms ColdStartV13.VisitCoefficientActualThetaMean.actual
