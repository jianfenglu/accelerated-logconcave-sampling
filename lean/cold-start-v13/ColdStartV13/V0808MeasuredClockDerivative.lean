import ColdStartV13.StandardAxiomAudit
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! Borel parameterized derivative on an observed clock window.
Difference quotients use the same physical parameter, never a
different conditional-law representative. -/
namespace ColdStartV13.V0808MeasuredClockDerivative
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
variable {P : Type*} [MeasurableSpace P]

theorem actual (F D : ℝ×P→ℝ) (hF : Measurable F) (S : Set (ℝ×P)) (hS : MeasurableSet S)
    (hD : ∀z∈S,HasDerivAt (fun t=>F (t,z.2)) (D z) z.1) :
    Measurable (S.indicator D) := by
  let h := fun n : ℕ=>(1:ℝ)/(n+1)
  let g := fun n : ℕ=>S.indicator (fun z : ℝ×P=>(h n)⁻¹*(F (z.1+h n,z.2)-F z))
  have hg (n : ℕ) : Measurable (g n) := by
    have hm : Measurable (fun z : ℝ×P=>(z.1+h n,z.2)) :=
      (measurable_fst.add_const _).prodMk measurable_snd
    exact (measurable_const.mul ((hF.comp hm).sub hF)).indicator hS
  have hh : Tendsto h atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall (fun n=>show 0<(1:ℝ)/(n+1) by positivity))
  apply measurable_of_tendsto_metrizable hg
  rw [tendsto_pi_nhds]
  intro z
  by_cases hz : z∈S
  · simpa only [g,indicator_of_mem hz,smul_eq_mul,Function.comp_def,Prod.eta] using
      ((hD z hz).tendsto_slope_zero_right.comp hh)
  · simpa only [g,indicator_of_notMem hz] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 0))

end
end ColdStartV13.V0808MeasuredClockDerivative
#assert_standard_axioms ColdStartV13.V0808MeasuredClockDerivative.actual
#print axioms ColdStartV13.V0808MeasuredClockDerivative.actual
