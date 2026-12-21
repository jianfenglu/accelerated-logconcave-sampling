import ColdStartV13.StandardAxiomAudit
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic.Linarith

/-! Absolute integrability of the unaveraged signed test, before any
Fubini or conditional expectation. This is a measure-polymorphic
intermediate; actual moments are supplied by separately proved owners. -/
namespace ColdStartV13.V0808MixedT4RawPairCore
open Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace
noncomputable section
variable {W X : Type*} [MeasurableSpace W]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]

theorem abs_le (A U : X) (Q : X→L[ℝ]X) {b : ℝ} (hb : |b|≤1) :
    |b*inner ℝ A (Q U)| ≤ ‖A‖^2/2+(‖Q‖^4+‖U‖^4)/4 := by
  have hQ := (Q.le_opNorm U)
  have hR := abs_real_inner_le_norm A (Q U)
  rw [abs_mul]
  calc
    |b| * |inner ℝ A (Q U)| ≤ |inner ℝ A (Q U)| :=
      mul_le_of_le_one_left (abs_nonneg _) hb
    _ ≤ ‖A‖*(‖Q‖*‖U‖) :=
      hR.trans (mul_le_mul_of_nonneg_left hQ (norm_nonneg _))
    _ ≤ ‖A‖^2/2+(‖Q‖^4+‖U‖^4)/4 := by
      nlinarith only [sq_nonneg (‖A‖-‖Q‖*‖U‖),sq_nonneg (‖Q‖^2-‖U‖^2)]

theorem weighted (μ : Measure W) (A U : W→X) (Q : W→(X→L[ℝ]X)) (b : W→ℝ)
    (hM : AEStronglyMeasurable (fun y=>b y*inner ℝ (A y) (Q y (U y))) μ)
    (hb : ∀ᵐ y ∂μ,|b y|≤1)
    (hA : Integrable (fun y=>‖A y‖^2) μ)
    (hQ : Integrable (fun y=>‖Q y‖^4) μ)
    (hU : Integrable (fun y=>‖U y‖^4) μ) :
    Integrable (fun y=>b y*inner ℝ (A y) (Q y (U y))) μ := by
  have hD : Integrable (fun y=>‖A y‖^2/2+(‖Q y‖^4+‖U y‖^4)/4) μ :=
    (hA.div_const 2).add ((hQ.add hU).div_const 4)
  apply hD.mono' hM
  filter_upwards [hb] with y hy
  simpa only [Real.norm_eq_abs] using abs_le (A y) (U y) (Q y) hy

end
end ColdStartV13.V0808MixedT4RawPairCore
#assert_standard_axioms ColdStartV13.V0808MixedT4RawPairCore.abs_le
#assert_standard_axioms ColdStartV13.V0808MixedT4RawPairCore.weighted
