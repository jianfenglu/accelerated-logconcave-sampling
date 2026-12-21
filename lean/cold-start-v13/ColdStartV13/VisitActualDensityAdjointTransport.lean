import ColdStartV13.VisitAdjointDensityDisintegration
import ColdStartV13.VisitConditionalAdjointTransport

/-! Conditional adjoint inequalities integrate over the actual original
position-observation joint density, with its true normalized tilt fibres. -/
namespace ColdStartV13.VisitActualDensityAdjointTransport

open MeasureTheory ProbabilityTheory Filter
open ColdStartV13.VisitAdjointDensityDisintegration
open ColdStartV13.VisitConditionalAdjointTransport
open scoped ENNReal
noncomputable section

variable {X O : Type*} [MeasurableSpace X] [MeasurableSpace O]

theorem actual_tilted_density_energy (lX : Measure X) [SFinite lX]
    (lO : Measure O) [SFinite lO] (q : X × O → ℝ≥0∞)
    (hq : Measurable q) (V : O → X → ℝ) (A : O → ℝ)
    (hA : ∀ o, 0 < A o)
    (hi : ∀ o, Integrable (fun x => Real.exp (V o x)) lX)
    (hZ : ∀ o, 0 < ∫ x, Real.exp (V o x) ∂lX)
    (hDensity : ∀ x o, q (x,o) = ENNReal.ofReal (A o * Real.exp (V o x)))
    (D B : X × O → ℝ) (hDm : Measurable D) (hD : ∀ z, 0 ≤ D z)
    (hBm : Measurable B) (hBI : Integrable B ((lX.prod lO).withDensity q))
    (hF : ∀ᵐ o ∂lO.withDensity (marginalDensity lX q),
      Integrable (fun x => D (x,o)) (lX.tilted (V o)) ∧
      (∫ x, D (x,o) ∂lX.tilted (V o)) ≤ ∫ x, B (x,o) ∂lX.tilted (V o)) :
    Integrable D ((lX.prod lO).withDensity q) ∧
      (∫ z, D z ∂(lX.prod lO).withDensity q) ≤ ∫ z, B z ∂(lX.prod lO).withDensity q := by
  have hMarg o : marginalDensity lX q o = ENNReal.ofReal (A o * ∫ x, Real.exp (V o x) ∂lX) := by
    unfold marginalDensity
    simp_rw [hDensity]
    rw [← ofReal_integral_eq_lintegral_ofReal ((hi o).const_mul (A o))
      (ae_of_all _ fun x => mul_nonneg (hA o).le (Real.exp_nonneg _)), integral_const_mul]
  have h0 o : marginalDensity lX q o ≠ 0 := by
    rw [hMarg]
    exact (ENNReal.ofReal_pos.mpr (mul_pos (hA o) (hZ o))).ne'
  have hTop o : marginalDensity lX q o ≠ ∞ := by rw [hMarg]; exact ENNReal.ofReal_ne_top
  let : IsMarkovKernel (positionKernel lX q) := positionKernel_isMarkov lX q hq h0 hTop
  let ν := lO.withDensity (marginalDensity lX q)
  have hEq := exact_position_disintegration lX lO q hq h0 hTop
  refine conditional_nonnegative_energy_swapped _ ν (positionKernel lX q) hEq D B hDm hD hBm hBI ?_
  filter_upwards [hF] with o ho
  rw [positionKernel_eq_tilted lX q hq o (V o) (A o) (hA o) (hi o) (hZ o) (fun x => hDensity x o)]
  exact ho
theorem actual_tilted_density_fibre_integrable (lX : Measure X) [SFinite lX]
    (lO : Measure O) [SFinite lO] (q : X × O → ℝ≥0∞)
    (hq : Measurable q) (V : O → X → ℝ) (A : O → ℝ)
    (hA : ∀ o, 0 < A o)
    (hi : ∀ o, Integrable (fun x => Real.exp (V o x)) lX)
    (hZ : ∀ o, 0 < ∫ x, Real.exp (V o x) ∂lX)
    (hDensity : ∀ x o, q (x,o) = ENNReal.ofReal (A o * Real.exp (V o x)))
    (D : X × O → ℝ) (hD : Integrable D ((lX.prod lO).withDensity q)) :
    ∀ᵐ o ∂lO.withDensity (marginalDensity lX q),
      Integrable (fun x => D (x,o)) (lX.tilted (V o)) := by
  have hMarg o : marginalDensity lX q o = ENNReal.ofReal (A o * ∫ x, Real.exp (V o x) ∂lX) := by
    unfold marginalDensity
    simp_rw [hDensity]
    rw [← ofReal_integral_eq_lintegral_ofReal ((hi o).const_mul (A o))
      (ae_of_all _ fun x => mul_nonneg (hA o).le (Real.exp_nonneg _)), integral_const_mul]
  have h0 o : marginalDensity lX q o ≠ 0 := by
    rw [hMarg]
    exact (ENNReal.ofReal_pos.mpr (mul_pos (hA o) (hZ o))).ne'
  have hTop o : marginalDensity lX q o ≠ ∞ := by rw [hMarg]; exact ENNReal.ofReal_ne_top
  let : IsMarkovKernel (positionKernel lX q) := positionKernel_isMarkov lX q hq h0 hTop
  let ν := lO.withDensity (marginalDensity lX q)
  rw [exact_position_disintegration lX lO q hq h0 hTop] at hD
  have hDm := (integrable_map_measure hD.aestronglyMeasurable measurable_swap.aemeasurable).mp hD
  have hP := ((Measure.integrable_compProd_iff hDm.aestronglyMeasurable).mp hDm).1
  filter_upwards [hP] with o ho
  rw [← positionKernel_eq_tilted lX q hq o (V o) (A o) (hA o) (hi o) (hZ o) (fun x => hDensity x o)]
  exact ho

end

end ColdStartV13.VisitActualDensityAdjointTransport


