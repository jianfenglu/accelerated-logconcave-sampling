import ColdStartV13.StandardAxiomAudit
import ColdStartV13.KineticReferencePair
import ColdStartV13.KineticVarianceCurrent
import ColdStartV13.KineticGaussianEndpoints

/-! Actual phase-lift of the entropy floor and data processing. -/
namespace ColdStartV13.KineticPhaseEntropy
open MeasureTheory ProbabilityTheory InformationTheory Filter InnerProductSpace
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint ColdStartV13.KineticReferencePair
open ColdStartV13.KineticVarianceCurrent ColdStartV13.KineticGaussianEndpoints
open scoped ENNReal ProbabilityTheory MeasureTheory
noncomputable section
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- In the actual independent Gaussian phase realization, B is noisy X
and Z is its shifted copy. Its entropy is bounded by exactly Aₛ; no
bounding KL appears as a hypothesis. Its B marginal is exactly νᵥ. -/
theorem actual_phase_pair_entropy (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X W : Ω→E} (hX : Measurable X) (hW : Measurable W)
    (ρ₀ : Measure E) [IsProbabilityMeasure ρ₀] {b u : ℝ}
    (hb : 0 ≤ b) (hu : 0 ≤ u) :
    let v := u+b^2
    let ν := μ.map X
    let σ := μ.prod (stdGaussian E)
    let Y := observe X v
    let Λ := μ.map (fun z => (X z+b • W z,W z))
    let Q := σ.map (fun z : Ω×E => (Y z+b • W z.1,Y z))
    let ρu := heatLaw (heatLaw ρ₀ (b^2)) u
    Q.snd = heatLaw ν v ∧
      klDiv Q (forwardReference ρu b) ≤ klDiv Λ (ρ₀.prod (stdGaussian E)) ∧
      klDiv ν (heatLaw ρ₀ (b^2)) ≤ klDiv Λ (ρ₀.prod (stdGaussian E)) := by
  dsimp only
  let v := u+b^2
  let ν := μ.map X
  let σ := μ.prod (stdGaussian E)
  let Y := observe X v
  let L := fun z => (X z+b • W z,W z)
  have hL : Measurable L := by unfold L; fun_prop
  let Λ := μ.map L
  let : IsProbabilityMeasure Λ :=
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance
  let F := fun z : Ω×E => (Y z+b • W z.1,Y z)
  have hF : Measurable F := by unfold F Y observe; fun_prop
  let Q := σ.map F
  let ρu := heatLaw (heatLaw ρ₀ (b^2)) u
  have hQ : Q = endpointLaw Λ b u := by
    let A := fun z : (E×E)×E =>
      let Z := z.1.1+Real.sqrt (u+b^2) • z.2
      (Z,Z-b • z.1.2)
    have hA : Measurable A := by unfold A; fun_prop
    have hProd : Λ.prod (stdGaussian E) = σ.map (Prod.map L id) := by
      simpa only [Λ,σ,Measure.map_id] using (Measure.map_prod_map μ (stdGaussian E) hL measurable_id)
    unfold endpointLaw
    change σ.map F = (Λ.prod (stdGaussian E)).map A
    rw [hProd,Measure.map_map hA (hL.prodMap measurable_id)]
    congr 1
    funext z
    change (X z.1+Real.sqrt (u+b^2) • z.2+b • W z.1,X z.1+Real.sqrt (u+b^2) • z.2) =
      (X z.1+b • W z.1+Real.sqrt (u+b^2) • z.2,
       X z.1+b • W z.1+Real.sqrt (u+b^2) • z.2-b • W z.1)
    congr 1 <;> abel
  have hν : Λ.map (undoShift b) = ν := by
    have hM : Measurable (undoShift (E:=E) b) := by unfold undoShift; fun_prop
    unfold Λ
    rw [Measure.map_map hM hL]
    congr 1
    funext x
    change X x+b • W x-b • W x = X x
    abel
  have hQsnd : Q.snd = heatLaw ν v := by
    unfold Q Measure.snd
    rw [Measure.map_map measurable_snd hF]
    exact observe_map_heat μ hX v
  have hDpi := physical_endpoint_entropy_le Λ ρ₀ hb hu
  rw [physicalEndpointLaw_eq Λ hb hu,← hQ] at hDpi
  have hLow := position_entropy_floor Λ ρ₀ hb
  rw [hν] at hLow
  exact ⟨hQsnd,hDpi,hLow⟩

end
end ColdStartV13.KineticPhaseEntropy

#print axioms ColdStartV13.KineticPhaseEntropy.actual_phase_pair_entropy

#assert_standard_axioms ColdStartV13.KineticPhaseEntropy.actual_phase_pair_entropy
