import ColdStartV13.OUProjection
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The manuscript's gₛ is a genuine position function in L². -/
namespace ColdStartV13.KineticMeanForce
open MeasureTheory ProbabilityTheory Filter
open ColdStartV13.OUProjection
open scoped ENNReal MeasureTheory
noncomputable section

variable {Ω S E : Type*} [mΩ : MeasurableSpace Ω] [mS : MeasurableSpace S]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A strongly measurable position-indexed version of the mean
descriptor E[(P−W)/b | X], including its actual law L² bound. -/
theorem exists_mean_force (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω→S} (hX : Measurable X) {f : Ω→E} (hf : MemLp f 2 μ)
    {b : ℝ} (hb : 0 < b) :
    ∃ g : S→E, StronglyMeasurable g ∧ MemLp g 2 (μ.map X) ∧
      (μ[f | mS.comap X]) = fun ω => b • g (X ω) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let m := mS.comap X
  let : MeasurableSpace Ω := mΩ
  have hC : StronglyMeasurable[m] (μ[f | m]) := stronglyMeasurable_condExp
  obtain ⟨g,hg,hEq⟩ := hC.exists_eq_measurable_comp
  have hL := memLp_condExp hX.comap_le hf
  change MemLp (μ[f | m]) 2 μ at hL
  rw [hEq] at hL
  have hG : MemLp g 2 (μ.map X) :=
    (memLp_map_measure_iff hg.aestronglyMeasurable hX.aemeasurable).2 hL
  refine ⟨fun x => b⁻¹ • g x, hg.const_smul _,hG.const_smul _,?_⟩
  rw [hEq]
  funext ω
  change g (X ω) = b • (b⁻¹ • g (X ω))
  rw [smul_smul,mul_inv_cancel₀ hb.ne',one_smul]

end
end ColdStartV13.KineticMeanForce

#print axioms ColdStartV13.KineticMeanForce.exists_mean_force
