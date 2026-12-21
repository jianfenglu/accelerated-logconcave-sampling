import ColdStartV13.StandardAxiomAudit
import ColdStartV13.KineticEndpointRealization
import ColdStartV13.HeatEquation

/-! Equality of the real crossed-current and actual retained-law integrals. -/
namespace ColdStartV13.KineticEndpointPairing
open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open ColdStartV13.KineticEndpointRealization ColdStartV13.KineticRandomEndpoint
open scoped RealInnerProductSpace ProbabilityTheory MeasureTheory
noncomputable section
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The two physical momenta are read from the same endpoint difference;
both Gaussian KL comparisons therefore use the literal W in the current. -/
theorem retained_motion_pairings (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Z B W : Ω→E} (hZ : Measurable Z) (hB : Measurable B)
    {b : ℝ} (hb : 0 < b) (hW : ∀ z, Z z-B z = b • W z)
    (Kz Kb : Kernel E E) [IsMarkovKernel Kz] [IsMarkovKernel Kb] :
    letI : CompleteSpace E := FiniteDimensional.complete ℝ E
    let Q := μ.map (fun z => (Z z,B z))
    letI : IsProbabilityMeasure Q :=
      (Measure.isProbabilityMeasure_map_iff (hZ.prodMk hB).aemeasurable).mpr inferInstance
    let Qs := Q.map Prod.swap
    letI : IsProbabilityMeasure Qs :=
      (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance
    let Γz := (μ.map Z) ⊗ₘ Kz
    let Γb := (μ.map B) ⊗ₘ Kb
    let Tz := retainedMove Γz Q.condKernel
    let Tb := retainedMove Γb Qs.condKernel
    let Mz := μ ⊗ₘ Kz.comap Z hZ
    let Mb := μ ⊗ₘ Kb.comap B hB
    (∫ z : (E×E)×E, inner ℝ (z.1.1-z.1.2) (b⁻¹ • (z.1.1-z.2))/b ∂Tz) =
        (∫ z : Ω×E, inner ℝ (Z z.1-z.2) (W z.1) ∂Mz)/b ∧
    (∫ z : (E×E)×E, inner ℝ (z.1.1-z.1.2) (b⁻¹ • (z.2-z.1.1))/b ∂Tb) =
        (∫ z : Ω×E, inner ℝ (B z.1-z.2) (W z.1) ∂Mb)/b := by
  dsimp only
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let Q := μ.map (fun z => (Z z,B z))
  let : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (hZ.prodMk hB).aemeasurable).mpr inferInstance
  let Qs := Q.map Prod.swap
  let : IsProbabilityMeasure Qs :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance
  let Γz := (μ.map Z) ⊗ₘ Kz
  let Γb := (μ.map B) ⊗ₘ Kb
  let Tz := retainedMove Γz Q.condKernel
  let Tb := retainedMove Γb Qs.condKernel
  let Mz := μ ⊗ₘ Kz.comap Z hZ
  let Mb := μ ⊗ₘ Kb.comap B hB
  let Fz := fun z : (E×E)×E => inner ℝ (z.1.1-z.1.2) (b⁻¹ • (z.1.1-z.2))/b
  let Fb := fun z : (E×E)×E => inner ℝ (z.1.1-z.1.2) (b⁻¹ • (z.2-z.1.1))/b
  let Φz := fun z : Ω×E => ((Z z.1,z.2),B z.1)
  let Φb := fun z : Ω×E => ((B z.1,z.2),Z z.1)
  have hΦz : Measurable Φz := by unfold Φz; fun_prop
  have hΦb : Measurable Φb := by unfold Φb; fun_prop
  have hFz : Measurable Fz := by unfold Fz; fun_prop
  have hFb : Measurable Fb := by unfold Fb; fun_prop
  have hMapZ : Mz.map Φz = Tz := realize_retainedMove μ hZ hB Kz
  have hMapB : Mb.map Φb = Tb := realize_retainedMove_reverse μ hZ hB Kb
  have hS (ω : Ω) : b⁻¹ • (Z ω-B ω) = W ω := by
    rw [hW,smul_smul, inv_mul_cancel₀ hb.ne',one_smul]
  constructor
  · change (∫ z, Fz z ∂Tz) = _
    rw [← hMapZ,integral_map hΦz.aemeasurable hFz.aestronglyMeasurable,← integral_div]
    apply integral_congr_ae (Eventually.of_forall fun z => ?_)
    change inner ℝ (Z z.1-z.2) (b⁻¹ • (Z z.1-B z.1))/b = _
    rw [hS]
  · change (∫ z, Fb z ∂Tb) = _
    rw [← hMapB,integral_map hΦb.aemeasurable hFb.aestronglyMeasurable,← integral_div]
    apply integral_congr_ae (Eventually.of_forall fun z => ?_)
    change inner ℝ (B z.1-z.2) (b⁻¹ • (Z z.1-B z.1))/b = _
    rw [hS]

/-- The signed likelihood from the reverse KL lift is exactly its
mixed likelihood on the retained old–new endpoint plan. -/
theorem retained_log_pair (Γ : Measure (E×E)) [IsProbabilityMeasure Γ]
    (χ : Kernel E E) [IsMarkovKernel χ] {l : E×E→ℝ} (hl : Measurable l) :
    (∫ z : (E×E)×E, l z.1 ∂(retainedMove Γ χ)) = ∫ z, l z ∂Γ := by
  let T := retainedMove Γ χ
  have hf : T.map Prod.fst = Γ := Measure.fst_compProd Γ _
  change (∫ z : (E×E)×E, l z.1 ∂T) = _
  calc
    _ = ∫ z, l z ∂(T.map Prod.fst) := (integral_map measurable_fst.aemeasurable hl.aestronglyMeasurable).symm
    _ = _ := by rw [hf]

end
end ColdStartV13.KineticEndpointPairing

#print axioms ColdStartV13.KineticEndpointPairing.retained_motion_pairings
#print axioms ColdStartV13.KineticEndpointPairing.retained_log_pair

#assert_standard_axioms ColdStartV13.KineticEndpointPairing.retained_motion_pairings
#assert_standard_axioms ColdStartV13.KineticEndpointPairing.retained_log_pair
