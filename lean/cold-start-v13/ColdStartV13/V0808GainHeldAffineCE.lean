import ColdStartV13.StandardAxiomAudit
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Pull out the affine field fixed by the held position and array.
This uses one original conditioning measure. Square integrability of the
actual residual and old momentum mark supply the two required integrals;
no uniform operator-norm assumption is introduced here. -/
namespace ColdStartV13.V0808GainHeldAffineCE
open MeasureTheory ContinuousLinearMap

variable {Ω X Y : Type*} {m₀ : MeasurableSpace Ω}
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem actual (μ : Measure Ω) [IsFiniteMeasure μ] (m : MeasurableSpace Ω) (hm : m ≤ m₀)
    (z : Ω→X) (b : Ω→Y) (A : Ω→X→L[ℝ]Y)
    (hz : Integrable z μ) (hbi : Integrable b μ) (hb : StronglyMeasurable[m] b)
    (hA : StronglyMeasurable[m] A) (hAz : Integrable (fun w=>A w (z w)) μ) :
    μ[fun w=>b w + A w (z w) | m] =ᵐ[μ] fun w=>b w + A w (μ[z | m] w) := by
  let ev : (X→L[ℝ]Y)→L[ℝ]X→L[ℝ]Y := (ContinuousLinearMap.apply ℝ Y).flip
  have he : μ[fun w=>A w (z w) | m] =ᵐ[μ] fun w=>A w (μ[z | m] w) :=
    condExp_bilin_of_stronglyMeasurable_left ev hA hAz hz
  have hb' := condExp_of_stronglyMeasurable hm hb hbi
  refine (condExp_add hbi hAz m).trans ?_
  filter_upwards [he] with w hw
  change μ[b | m] w + μ[fun u=>A u (z u) | m] w=b w + A w (μ[z | m] w)
  rw [hb',hw]

end ColdStartV13.V0808GainHeldAffineCE

#assert_standard_axioms ColdStartV13.V0808GainHeldAffineCE.actual
#print axioms ColdStartV13.V0808GainHeldAffineCE.actual
