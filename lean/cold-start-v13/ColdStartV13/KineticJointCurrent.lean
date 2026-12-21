import ColdStartV13.StandardAxiomAudit
import ColdStartV13.KineticVarianceCurrent
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Measurability of the true randomized current along changing history/length. -/
namespace ColdStartV13.KineticJointCurrent
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.KineticVarianceCurrent
open scoped ProbabilityTheory MeasureTheory RealInnerProductSpace
noncomputable section
variable {S Ω E : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Conditional on parameters s, observe the original realized position
with extra noise variance v(s), sample the moved endpoint from the
jointly measurable kernel, and pair its *actual* displacement with P(s). -/
def jointClockCurrent (μ : Measure Ω) (X P : S×Ω→E) (v : S→ℝ)
    (C : Kernel (S×E) E) (ell : ℝ) (s : S) : ℝ :=
  (∫ z : Ω×E, ∫ y, inner ℝ (observe (fun ω => X (s,ω)) (v s) z-y) (P (s,z.1))
    ∂(C (s,observe (fun ω => X (s,ω)) (v s) z)) ∂(μ.prod (stdGaussian E)))/ell

/-- The whole current integrand is measurable in arbitrary combined
parameters (history, length and variance), given joint realizing maps
and the joint transport kernel itself. -/
theorem jointClockCurrent_measurable (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X P : S×Ω→E} (hX : Measurable X) (hP : Measurable P)
    {v : S→ℝ} (hv : Measurable v) (C : Kernel (S×E) E) [IsMarkovKernel C] (ell : ℝ) :
    Measurable (jointClockCurrent μ X P v C ell) := by
  let T := fun z : S×(Ω×E) => (z.1,observe (fun ω => X (z.1,ω)) (v z.1) z.2)
  have hT : Measurable T := by unfold T observe; fun_prop
  let F := fun z : (S×(Ω×E))×E =>
    inner ℝ (observe (fun ω => X (z.1.1,ω)) (v z.1.1) z.1.2-z.2) (P (z.1.1,z.1.2.1))
  have hF : Measurable F := by unfold F observe; fun_prop
  let CC := C.comap T hT
  have hI := hF.stronglyMeasurable.integral_kernel_prod_right' (κ:=CC)
  have hOuter := hI.integral_kernel_prod_right' (κ := Kernel.const S (μ.prod (stdGaussian E)))
  change Measurable (fun s : S =>
    (∫ z : Ω×E, ∫ y, inner ℝ (observe (fun ω => X (s,ω)) (v s) z-y) (P (s,z.1))
      ∂(C (s,observe (fun ω => X (s,ω)) (v s) z)) ∂(μ.prod (stdGaussian E)))/ell)
  simpa only [CC,Kernel.comap_apply,Kernel.const_apply,T,F] using hOuter.measurable.div_const ell

end
end ColdStartV13.KineticJointCurrent

#print axioms ColdStartV13.KineticJointCurrent.jointClockCurrent_measurable

#assert_standard_axioms ColdStartV13.KineticJointCurrent.jointClockCurrent_measurable
