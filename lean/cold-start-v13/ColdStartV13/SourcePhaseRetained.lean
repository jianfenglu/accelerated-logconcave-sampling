import ColdStartV13.SourceFisherProjection
import ColdStartV13.ComparisonMomentStep

/-! The actual physical phase can be viewed by refreshing momentum
first, then performing ordinary position heat while keeping momentum
as retained data. Thus the retained score projection at the next
step uses the genuine observed phase, not an extra perturbation. -/
namespace ColdStartV13.SourcePhaseRetained
open MeasureTheory ProbabilityTheory Filter
open ColdStartV13.HeatConditionalDissipation ColdStartV13.HeatTail
open ColdStartV13.ComparisonMomentStep ColdStartV13.ExponentialSquareMoment
open ColdStartV13.SourceFisherProjection
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def retainMomentum (ξ : ℝ) (z : (E×E)×E) : E×E :=
  ((Real.sqrt (1+ξ))⁻¹ • (z.1.2+Real.sqrt ξ • z.2), z.1.1)

def retainedPrior (p : Measure (E×E)) (ξ : ℝ) : Measure (E×E) :=
  (p.prod (stdGaussian E)).map (retainMomentum ξ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem retainMomentum_lipschitz (ξ : ℝ) :
    ∃ L : NNReal, LipschitzWith L (retainMomentum (E:=E) ξ) := by
  have q := (projection_lipschitz (E:=E×E) E).1
  have hP := (projection_lipschitz (E:=E) E).2.comp q
  have hX := (projection_lipschitz (E:=E) E).1.comp q
  have hG := (projection_lipschitz (E:=E×E) E).2
  exact ⟨_,(smul_lipschitz (hP.add (smul_lipschitz hG (Real.sqrt ξ)))
    (Real.sqrt (1+ξ))⁻¹).prodMk hX⟩

instance retainedPrior_probability (p : Measure (E×E)) [IsProbabilityMeasure p] (ξ : ℝ) :
    IsProbabilityMeasure (retainedPrior p ξ) := by
  obtain ⟨_,hL⟩ := retainMomentum_lipschitz (E:=E) ξ
  exact (Measure.isProbabilityMeasure_map_iff hL.continuous.measurable.aemeasurable).2 inferInstance

theorem retainedPrior_hasMoment {p : Measure (E×E)} [IsProbabilityMeasure p]
    (hp : HasMoment p) (ξ : ℝ) : HasMoment (retainedPrior p ξ) := by
  obtain ⟨_,hL⟩ := retainMomentum_lipschitz (E:=E) ξ
  exact map_lipschitz hL (prod_hasMoment hp std_hasMoment)

theorem swap_gaussian_block (p : Measure (E×E)) [IsProbabilityMeasure p] :
    ((p.prod (stdGaussian E)).prod (stdGaussian E)).map
      (fun z : ((E×E)×E)×E => (z.1.1,(z.2,z.1.2))) =
      p.prod ((stdGaussian E).prod (stdGaussian E)) := by
  let γ := stdGaussian E
  let M : ((E×E)×E)×E ≃ᵐ (E×E)×(E×E) := MeasurableEquiv.prodAssoc
  let S : (E×E)×(E×E) → (E×E)×(E×E) := Prod.map id Prod.swap
  have hs : Measurable S := measurable_id.prodMap measurable_swap
  have h := Measure.map_prod_map p (γ.prod γ) measurable_id measurable_swap
  rw [Measure.map_id,Measure.prod_swap] at h
  change ((p.prod γ).prod γ).map (S ∘ M) = _
  rw [← Measure.map_map hs M.measurable,Measure.prodAssoc_prod,← h]

theorem noisyPhase_eq_heatJoint_retained (p : Measure (E×E)) [IsProbabilityMeasure p]
    {b : ℝ} (hb : 0 ≤ b) (ξ : ℝ) :
    let ρ := retainedPrior p ξ
    (noisyPhase p b ξ).map Prod.swap = heatJoint ρ.fst ρ.condKernel (b^2) := by
  intro ρ
  let γ := stdGaussian E
  obtain ⟨_,hR⟩ := retainMomentum_lipschitz (E:=E) ξ
  obtain ⟨_,hN⟩ := physicalNoises_lipschitz (E:=E) b ξ
  have h := Measure.map_prod_map (p.prod γ) γ hR.continuous.measurable measurable_id
  rw [Measure.map_id] at h
  unfold noisyPhase heatJoint
  rw [ρ.disintegrate ρ.condKernel,Real.sqrt_sq hb,Measure.map_map measurable_swap hN.continuous.measurable]
  change (p.prod (γ.prod γ)).map (Prod.swap ∘ physicalNoises b ξ) =
    ((retainedPrior p ξ).prod γ).map _
  unfold retainedPrior
  rw [h,Measure.map_map (by fun_prop) (hR.continuous.measurable.prodMap measurable_id),
    ← swap_gaussian_block p,Measure.map_map
      (measurable_swap.comp hN.continuous.measurable) (by fun_prop)]
  rfl

end
end ColdStartV13.SourcePhaseRetained
