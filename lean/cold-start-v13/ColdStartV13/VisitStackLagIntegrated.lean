import ColdStartV13.VisitStackLagEnergy
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace ColdStartV13.VisitStackLagIntegrated
open MeasureTheory ContinuousLinearMap Finset
open scoped BigOperators
noncomputable section
variable {Ω X E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Conditional or unconditional squared-energy estimate of the
actual lag covector. The finite scaled read Jacobian price is
a deterministic clock/table budget; marks may be dependent. -/
theorem integrated_lag {I : Type*} [Fintype I] (μ : Measure Ω)
    (r : I→ℝ) (hr : ∀ i,0<r i) (C : Ω→I→X→L[ℝ]E) (m : Ω→I→E) (g : Ω→X)
    {L : ℝ}
    (h : ∀ᵐ ω ∂μ,∀ u, inner ℝ (g ω) u=∑ i,inner ℝ (m ω i) (C ω i u))
    (hC : ∀ᵐ ω ∂μ, (∑ i,‖r i • C ω i‖^2)≤L)
    (hg : AEStronglyMeasurable (fun ω=>‖g ω‖^2) μ)
    (hm : ∀ i, Integrable (fun ω=>‖(r i)⁻¹ • m ω i‖^2) μ) :
    (∫ ω,‖g ω‖^2 ∂μ) ≤ L * ∑ i, ∫ ω,‖(r i)⁻¹ • m ω i‖^2 ∂μ := by
  let G := fun ω=>∑ i,‖(r i)⁻¹ • m ω i‖^2
  have hG : Integrable G μ := integrable_finsetSum _ fun i _=>hm i
  have hh : ∀ᵐ ω ∂μ, ‖g ω‖^2≤L*G ω := by
    filter_upwards [h,hC] with ω H HC
    exact (VisitStackLagEnergy.lag_energy r hr (C ω) (m ω) (g ω) H).trans
      (mul_le_mul_of_nonneg_right HC (sum_nonneg fun i _=>sq_nonneg _))
  have hgi : Integrable (fun ω=>‖g ω‖^2) μ := by
    apply (hG.const_mul L).mono' hg
    filter_upwards [hh] with ω H
    rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ ∫ ω,L*G ω ∂μ := integral_mono_ae hgi (hG.const_mul L) hh
    _ = _ := by
      rw [integral_const_mul]
      congr 1
      exact integral_finsetSum _ fun i _=>hm i

#print axioms integrated_lag
end
end ColdStartV13.VisitStackLagIntegrated
