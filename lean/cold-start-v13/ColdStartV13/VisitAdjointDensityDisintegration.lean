import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

namespace ColdStartV13.VisitAdjointDensityDisintegration

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal MeasureTheory
noncomputable section

variable {X O : Type*} [MeasurableSpace X] [MeasurableSpace O]

def marginalDensity (lX : Measure X) (q : X × O → ℝ≥0∞) (o : O) : ℝ≥0∞ :=
  ∫⁻ x, q (x,o) ∂lX

def positionDensity (lX : Measure X) (q : X × O → ℝ≥0∞) (o : O) (x : X) : ℝ≥0∞ :=
  (marginalDensity lX q o)⁻¹ * q (x,o)

def positionKernel (lX : Measure X) [SFinite lX] (q : X × O → ℝ≥0∞) : Kernel O X :=
  (Kernel.const O lX).withDensity (positionDensity lX q)

theorem measurable_marginalDensity (lX : Measure X) [SFinite lX] (q : X × O → ℝ≥0∞)
    (hq : Measurable q) : Measurable (marginalDensity lX q) := by
  exact (hq.comp measurable_swap).lintegral_prod_right'

theorem measurable_positionDensity (lX : Measure X) [SFinite lX] (q : X × O → ℝ≥0∞)
    (hq : Measurable q) : Measurable (Function.uncurry (positionDensity lX q)) :=
  (((measurable_marginalDensity lX q hq).inv).comp measurable_fst).mul (hq.comp measurable_swap)

theorem positionKernel_apply (lX : Measure X) [SFinite lX] (q : X × O → ℝ≥0∞)
    (hq : Measurable q) (o : O) :
    positionKernel lX q o = lX.withDensity (positionDensity lX q o) :=
  Kernel.withDensity_apply _ (measurable_positionDensity lX q hq) _

theorem positionKernel_isMarkov (lX : Measure X) [SFinite lX] (q : X × O → ℝ≥0∞)
    (hq : Measurable q) (h0 : ∀ o, marginalDensity lX q o ≠ 0)
    (hTop : ∀ o, marginalDensity lX q o ≠ ∞) : IsMarkovKernel (positionKernel lX q) := by
  refine ⟨fun o => ⟨?_⟩⟩
  rw [positionKernel_apply lX q hq o, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  unfold positionDensity
  have hm : Measurable (fun x => q (x,o)) := hq.comp measurable_prodMk_right
  rw [lintegral_const_mul _ hm]
  exact ENNReal.inv_mul_cancel (h0 o) (hTop o)

theorem exact_position_disintegration (lX : Measure X) [SFinite lX]
    (lO : Measure O) [SFinite lO] (q : X × O → ℝ≥0∞)
    (hq : Measurable q) (h0 : ∀ o, marginalDensity lX q o ≠ 0)
    (hTop : ∀ o, marginalDensity lX q o ≠ ∞) :
    (lX.prod lO).withDensity q =
      ((lO.withDensity (marginalDensity lX q)) ⊗ₘ positionKernel lX q).map Prod.swap := by
  let : IsMarkovKernel (positionKernel lX q) := positionKernel_isMarkov lX q hq h0 hTop
  have hA : (lO.withDensity (marginalDensity lX q)) ⊗ₘ positionKernel lX q =
      (lO.prod lX).withDensity (q ∘ Prod.swap) := by
    let : IsSFiniteKernel ((Kernel.const O lX).withDensity (positionDensity lX q)) :=
      inferInstanceAs (IsSFiniteKernel (positionKernel lX q))
    change (lO.withDensity (marginalDensity lX q)) ⊗ₘ
      ((Kernel.const O lX).withDensity (positionDensity lX q)) = _
    rw [Measure.withDensity_compProd_withDensity (κ:=Kernel.const O lX)
      (measurable_marginalDensity lX q hq) (measurable_positionDensity lX q hq), Measure.compProd_const]
    congr 1
    funext p
    simp only [positionDensity,Function.comp_apply,Prod.swap]
    rw [← mul_assoc, ENNReal.mul_inv_cancel (h0 _) (hTop _), one_mul]
  rw [hA]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf measurable_swap, lintegral_withDensity_eq_lintegral_mul _ hq hf]
  have hf' : Measurable (fun p : O × X => f p.swap) := hf.comp measurable_swap
  rw [lintegral_withDensity_eq_lintegral_mul _ (hq.comp measurable_swap) hf']
  exact (lintegral_prod_swap (μ:=lX) (ν:=lO) (q*f)).symm

/-- The observation-only Gaussian normalizer cancels. This is exactly
the spatial tilt used in the position adjoint, not a substitute law. -/
theorem positionKernel_eq_tilted (lX : Measure X) [SFinite lX] (q : X × O → ℝ≥0∞)
    (hq : Measurable q) (o : O) (V : X → ℝ) (A : ℝ)
    (hA : 0 < A) (hi : Integrable (fun x => Real.exp (V x)) lX)
    (hZ : 0 < ∫ x, Real.exp (V x) ∂lX)
    (hDensity : ∀ x, q (x,o) = ENNReal.ofReal (A * Real.exp (V x))) :
    positionKernel lX q o = lX.tilted V := by
  let Z := ∫ x, Real.exp (V x) ∂lX
  have hZA : 0 < A*Z := mul_pos hA hZ
  have hZe : marginalDensity lX q o = ENNReal.ofReal (A*Z) := by
    unfold marginalDensity
    simp_rw [hDensity]
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul A)
      (ae_of_all _ fun x => mul_nonneg hA.le (Real.exp_nonneg _)), integral_const_mul]
  rw [positionKernel_apply lX q hq o, Measure.tilted]
  congr 1
  funext x
  rw [positionDensity, hZe, hDensity, ← ENNReal.ofReal_inv_of_pos hZA,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hZA.le)]
  congr 1
  change (A*Z)⁻¹ * (A*Real.exp (V x)) = Real.exp (V x)/Z
  field_simp [hA.ne', hZ.ne']

end
end ColdStartV13.VisitAdjointDensityDisintegration


