import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import ColdStartV13.StandardAxiomAudit

/-! A state-dependent observation can be pushed through an actual
disintegration without introducing another realization of the state. -/
namespace ColdStartV13.V0106ConditionalRead
open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
noncomputable section
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

theorem keep_map (μ : Measure X) [SFinite μ] (K : Kernel X Y) [IsMarkovKernel K]
    {g : X×Y→Z} (hg : Measurable g) :
    (μ⊗ₘ K).map (fun z=>(z.1,g z)) = μ⊗ₘ ((Kernel.id ×ₖ K).map g) := by
  let F := fun z : X×Y=>(z.1,g z)
  have hm : Measurable F := measurable_fst.prodMk hg
  ext S hS
  rw [Measure.map_apply hm hS,Measure.compProd_apply (hm hS),Measure.compProd_apply hS]
  apply lintegral_congr
  intro x
  rw [Kernel.map_apply' _ hg x (measurable_prodMk_left hS),
    Kernel.id_prod_apply' _ x (hg (measurable_prodMk_left hS))]
  rfl

theorem keep_kernel_apply (K : Kernel X Y) [IsMarkovKernel K] (x : X) :
    (Kernel.id ×ₖ K) x=(K x).map (Prod.mk x) := by
  ext S hS
  rw [Kernel.id_prod_apply' _ x hS,Measure.map_apply measurable_prodMk_left hS]

/-- Nonnegative real integrals are controlled by their extended integral
even before proving L¹: if the extended bound is finite it does not create
a hidden integrability requirement on the right. -/
theorem ofReal_integral_le {f : X→ℝ} (μ : Measure X) (h0 : ∀ x,0≤f x) :
    ENNReal.ofReal (∫x, f x ∂μ) ≤ ∫⁻x, ENNReal.ofReal (f x) ∂μ := by
  simpa only [Real.enorm_eq_ofReal_abs,abs_of_nonneg (show 0 ≤ ∫ x, f x ∂μ from integral_nonneg (fun x => h0 x)),
    abs_of_nonneg (h0 _)] using (enorm_integral_le_lintegral_enorm (μ:=μ) f)

end
end ColdStartV13.V0106ConditionalRead

#assert_standard_axioms ColdStartV13.V0106ConditionalRead.keep_map
