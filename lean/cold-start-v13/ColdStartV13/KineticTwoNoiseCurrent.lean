import ColdStartV13.StandardAxiomAudit
import ColdStartV13.KineticOutgoingReplay
import ColdStartV13.KineticReferencePair

/-! True two-noise physical current agrees with the compressed comparison law. -/
namespace ColdStartV13.KineticTwoNoiseCurrent
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.KineticVariance ColdStartV13.KineticOutgoingReplay ColdStartV13.KineticReferencePair
open scoped ProbabilityTheory MeasureTheory RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Equality of the literal refreshed current before and after replacing
the two independent position Gaussians by a single one; both transports
are sampled from the same actual Z kernel. -/
theorem outgoing_two_noises_eq (Λ : Measure (E×E)) [IsProbabilityMeasure Λ]
    {b u : ℝ} (hb : 0 < b) (hu : 0 ≤ u) (ξ : ℝ)
    (C : Kernel E E) [IsMarkovKernel C] :
    let σ₁ := Λ.prod (stdGaussian E)
    let σ₂ := Λ.prod ((stdGaussian E).prod (stdGaussian E))
    let Z₁ := fun z : (E×E)×E => z.1.1+Real.sqrt (u+b^2) • z.2
    let Z₂ := fun z : (E×E)×(E×E) => z.1.1+b • z.2.1+Real.sqrt u • z.2.2
    let hZ₁ : Measurable Z₁ := by dsimp only [Z₁]; fun_prop
    let hZ₂ : Measurable Z₂ := by dsimp only [Z₂]; fun_prop
    let M₁ := σ₁ ⊗ₘ C.comap Z₁ hZ₁
    let M₂ := σ₂ ⊗ₘ C.comap Z₂ hZ₂
    (∫ z : (((E×E)×E)×E)×E, inner ℝ (Z₁ z.1.1-z.1.2)
      (refresh ξ • (z.1.1.1.2+Real.sqrt ξ • z.2)) ∂(M₁.prod (stdGaussian E))) =
    (∫ z : (((E×E)×(E×E))×E)×E, inner ℝ (Z₂ z.1.1-z.1.2)
      (refresh ξ • (z.1.1.1.2+Real.sqrt ξ • z.2)) ∂(M₂.prod (stdGaussian E))) := by
  dsimp only
  let σ₁ := Λ.prod (stdGaussian E)
  let σ₂ := Λ.prod ((stdGaussian E).prod (stdGaussian E))
  let Z₁ := fun z : (E×E)×E => z.1.1+Real.sqrt (u+b^2) • z.2
  let Z₂ := fun z : (E×E)×(E×E) => z.1.1+b • z.2.1+Real.sqrt u • z.2.2
  let B₁ := fun z : (E×E)×E => Z₁ z-b • z.1.2
  let B₂ := fun z : (E×E)×(E×E) => Z₂ z-b • z.1.2
  have hZ₁ : Measurable Z₁ := by unfold Z₁; fun_prop
  have hZ₂ : Measurable Z₂ := by unfold Z₂; fun_prop
  have hB₁ : Measurable B₁ := by unfold B₁; fun_prop
  have hB₂ : Measurable B₂ := by unfold B₂; fun_prop
  have hs₁ (z : (E×E)×E) : Z₁ z-B₁ z = b • z.1.2 := by unfold B₁; abel
  have hs₂ (z : (E×E)×(E×E)) : Z₂ z-B₂ z = b • z.1.2 := by unfold B₂; abel
  have h₁ := outgoing_current_of_endpoint_law σ₁ hZ₁ hB₁ hb hs₁ C ξ
  have h₂ := outgoing_current_of_endpoint_law σ₂ hZ₂ hB₂ hb hs₂ C ξ
  let w := fun z : ((E×E)×E)×E => inner ℝ (z.1.1.1-z.1.2)
    (refresh ξ • (b⁻¹ • (z.1.1.1-z.1.1.2)+Real.sqrt ξ • z.2))
  let T₁ := (endpointLaw Λ b u) ⊗ₘ C.comap (Prod.fst : E×E→E) measurable_fst
  let T₂ := (physicalEndpointLaw Λ b u) ⊗ₘ C.comap (Prod.fst : E×E→E) measurable_fst
  change _ = ∫ z, w z ∂(T₁.prod (stdGaussian E)) at h₁
  change _ = ∫ z, w z ∂(T₂.prod (stdGaussian E)) at h₂
  have hT : T₂ = T₁ := by unfold T₂ T₁; rw [physicalEndpointLaw_eq Λ hb.le hu]
  rw [hT] at h₂
  exact h₁.trans h₂.symm

end
end ColdStartV13.KineticTwoNoiseCurrent

#print axioms ColdStartV13.KineticTwoNoiseCurrent.outgoing_two_noises_eq

#assert_standard_axioms ColdStartV13.KineticTwoNoiseCurrent.outgoing_two_noises_eq
