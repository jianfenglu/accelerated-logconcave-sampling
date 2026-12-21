import ColdStartV13.StandardAxiomAudit
import ColdStartV13.KineticRandomPosterior
import ColdStartV13.KineticRandomEndpoint
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! Identify the actual physical proposal with each randomized KL lift. -/
namespace ColdStartV13.KineticEndpointRealization
open MeasureTheory ProbabilityTheory Filter
open ColdStartV13.KineticRandomPosterior ColdStartV13.KineticRandomEndpoint
open scoped ENNReal ProbabilityTheory MeasureTheory
noncomputable section
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E]

/-- For arbitrary measurable original endpoint random variables, sampling
the moved endpoint using its actual conditional transport kernel gives
exactly the law used in the forward KL comparison. -/
theorem realize_retainedMove (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Y X : Ω→E} (hY : Measurable Y) (hX : Measurable X)
    (K : Kernel E E) [IsMarkovKernel K] :
    let Q := μ.map (fun z => (Y z,X z))
    letI : IsProbabilityMeasure Q :=
      (Measure.isProbabilityMeasure_map_iff (hY.prodMk hX).aemeasurable).mpr inferInstance
    let Γ := (μ.map Y) ⊗ₘ K
    (μ ⊗ₘ K.comap Y hY).map (fun z : Ω×E => ((Y z.1,z.2),X z.1)) =
      retainedMove Γ Q.condKernel := by
  dsimp only
  let Q := μ.map (fun z => (Y z,X z))
  let : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (hY.prodMk hX).aemeasurable).mpr inferInstance
  have hM : Measurable (fun z => (Y z,X z)) := hY.prodMk hX
  have hQ : Q.fst = μ.map Y := by
    unfold Q Measure.fst
    rw [Measure.map_map measurable_fst hM]
    rfl
  have hDis := Q.disintegrate Q.condKernel
  rw [hQ] at hDis
  exact append_posterior_joint μ hY hX Q.condKernel K hDis.symm

private theorem condKernel_congr {ν₁ ν₂ : Measure (E×E)}
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] (h : ν₁ = ν₂) :
    ν₁.condKernel = ν₂.condKernel := by
  subst ν₂
  rfl

/-- The second endpoint law is exactly the swapped law used by the
reverse KL comparison, without any reversal of the physical path. -/
theorem realize_retainedMove_reverse (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Z B : Ω→E} (hZ : Measurable Z) (hB : Measurable B)
    (K : Kernel E E) [IsMarkovKernel K] :
    let Q := μ.map (fun z => (Z z,B z))
    letI : IsProbabilityMeasure Q :=
      (Measure.isProbabilityMeasure_map_iff (hZ.prodMk hB).aemeasurable).mpr inferInstance
    let Qs := Q.map Prod.swap
    letI : IsProbabilityMeasure Qs :=
      (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance
    (μ ⊗ₘ K.comap B hB).map (fun z : Ω×E => ((B z.1,z.2),Z z.1)) =
      retainedMove ((μ.map B) ⊗ₘ K) Qs.condKernel := by
  dsimp only
  have h := realize_retainedMove μ hB hZ K
  dsimp only at h
  have hM : Measurable (fun z => (Z z,B z)) := hZ.prodMk hB
  have hQ : (μ.map (fun z => (Z z,B z))).map Prod.swap =
      μ.map (fun z => (B z,Z z)) := by rw [Measure.map_map measurable_swap hM]; rfl
  rw [condKernel_congr hQ]
  exact h

end
end ColdStartV13.KineticEndpointRealization

#print axioms ColdStartV13.KineticEndpointRealization.realize_retainedMove
#print axioms ColdStartV13.KineticEndpointRealization.realize_retainedMove_reverse

#assert_standard_axioms ColdStartV13.KineticEndpointRealization.realize_retainedMove
#assert_standard_axioms ColdStartV13.KineticEndpointRealization.realize_retainedMove_reverse
