import ColdStartV13.ComparisonMomentStep
import ColdStartV13.GaussianObservationTwo
import ColdStartV13.HeatLawSemigroup

namespace ColdStartV13.VisitEdropPostNoiseReference
open MeasureTheory ProbabilityTheory
open ColdStartV13.ComparisonMomentStep ColdStartV13.HeatTail
open ColdStartV13.HeatLawSemigroup
noncomputable section

private def exchange {E : Type*} (z : (E×E)×(E×E)) : (E×E)×(E×E) :=
  ((z.1.1,z.2.1),(z.1.2,z.2.2))

/-- Regroup the old position and its own fresh draw without changing any
of the variables of the actual reference sample. -/
theorem exchange_preserving {E : Type*} [MeasurableSpace E]
    (ρ γ : Measure E) [IsFiniteMeasure ρ] [IsFiniteMeasure γ] :
    MeasurePreserving exchange ((ρ.prod γ).prod (γ.prod γ)) ((ρ.prod γ).prod (γ.prod γ)) := by
  have h₁ := measurePreserving_prodAssoc ρ γ (γ.prod γ)
  have h₂ := (MeasurePreserving.id ρ).prod
    (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc γ γ γ))
  have hS : MeasurePreserving (Prod.swap : E×E→E×E) (γ.prod γ) (γ.prod γ) :=
    Measure.measurePreserving_swap
  have h₃ := (MeasurePreserving.id ρ).prod (hS.prod (MeasurePreserving.id γ))
  have h₄ := (MeasurePreserving.id ρ).prod (measurePreserving_prodAssoc γ γ γ)
  have h₅ := MeasurePreserving.symm MeasurableEquiv.prodAssoc h₁
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def momentum (ξ : ℝ) (z : E×E) : E :=
  (Real.sqrt (1+ξ))⁻¹ • (z.1+Real.sqrt ξ • z.2)

/-- Exact momentum normalization used in the defining physical step. -/
theorem momentum_preserving {ξ : ℝ} (hξ : 0≤ξ) :
    ((stdGaussian E).prod (stdGaussian E)).map (momentum ξ) = stdGaussian E := by
  let c := Real.sqrt (1+ξ)
  let a := c⁻¹ * Real.sqrt ξ
  let b := c⁻¹
  have hc : c≠0 := (Real.sqrt_pos.2 (by linarith : 0<1+ξ)).ne'
  have hc₂ : c^2=1+ξ := Real.sq_sqrt (by linarith)
  have hb : b^2*(1+ξ)=1 := by
    rw [← hc₂,← mul_pow,show b*c=1 from inv_mul_cancel₀ hc,one_pow]
  have hab : a^2+b^2=1 := by
    change (b * Real.sqrt ξ)^2+b^2=1
    rw [mul_pow,Real.sq_sqrt hξ]
    calc
      _ = b^2 * (1+ξ) := by ring
      _ = 1 := hb
  have h := congrArg (fun ν : Measure (E×E) => ν.map Prod.snd)
    (GaussianObservationTwo.stdGaussian_prod_rotate (E:=E) a b hab)
  rw [Measure.map_map measurable_snd (GaussianObservationTwo.rotate a b).continuous.measurable,
    Measure.map_snd_prod,measure_univ,one_smul] at h
  have hpoint : (Prod.snd ∘ GaussianObservationTwo.rotate a b : E×E→E) = momentum ξ := by
    funext z
    change b • z.1+a • z.2=_
    simp only [momentum,b,c,a,smul_add,smul_smul]
  rwa [hpoint] at h

/-- The literal two independent physical noises send the product input
reference to the exact heat position reference and standard momentum. -/
theorem product (ρ : Measure E) [IsProbabilityMeasure ρ]
    {s ξ : ℝ} (hs : 0≤s) (hξ : 0≤ξ) :
    noisyPhase (ρ.prod (stdGaussian E)) s ξ = (heatLaw ρ (s^2)).prod (stdGaussian E) := by
  let Γ := stdGaussian E
  let f : E×E→E := fun z => z.1+s • z.2
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hg : Measurable (momentum (E:=E) ξ) := by unfold momentum; fun_prop
  have ht : (ρ.prod Γ).map f = heatLaw ρ (s^2) := by
    rw [heatLaw,Real.sqrt_sq hs]
  have hex := exchange_preserving ρ Γ
  have hpoint : physicalNoises (E:=E) s ξ = (Prod.map f (momentum ξ)) ∘ exchange := rfl
  change (((ρ.prod Γ).prod (Γ.prod Γ)).map (physicalNoises s ξ))=_
  rw [hpoint,← Measure.map_map (hf.prodMap hg) hex.measurable,hex.map_eq,
    ← Measure.map_prod_map _ _ hf hg,ht,momentum_preserving (E:=E) hξ]

/-- Before and after the actual half-length position heat and momentum
refresh, the references are the very ones in the manuscript. -/
theorem actual (ν : Measure E) [IsProbabilityMeasure ν]
    {s ξ : ℝ} (hs : 0≤s) (hs₁ : s≤1) (hξ : 0≤ξ) :
    noisyPhase ((heatLaw ν (1-s^2)).prod (stdGaussian E)) s ξ =
      (heatLaw ν 1).prod (stdGaussian E) := by
  let : IsProbabilityMeasure (heatLaw ν (1-s^2)) :=
    ColdStartV13.HeatEndpoint.isProbabilityMeasure_heatLaw _ _
  have hsq : s^2≤1 := by simpa only [one_pow] using (sq_le_sq₀ hs zero_le_one).2 hs₁
  rw [product _ hs hξ,heatLaw_add _ (sub_nonneg.mpr hsq) (sq_nonneg _)]
  rw [show 1-s^2+s^2=1 by ring]

end
end ColdStartV13.VisitEdropPostNoiseReference
#print axioms ColdStartV13.VisitEdropPostNoiseReference.exchange_preserving
#print axioms ColdStartV13.VisitEdropPostNoiseReference.momentum_preserving
#print axioms ColdStartV13.VisitEdropPostNoiseReference.product
#print axioms ColdStartV13.VisitEdropPostNoiseReference.actual
