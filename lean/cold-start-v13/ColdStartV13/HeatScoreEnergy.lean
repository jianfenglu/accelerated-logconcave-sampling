import ColdStartV13.StandardAxiomAudit
import ColdStartV13.SourceFisherProjection
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! Absolute positional scores of a Gaussian observation satisfy a
noise-floor energy bound independent of the conditional prior. -/
namespace ColdStartV13.HeatScoreEnergy
open MeasureTheory ProbabilityTheory Filter
open ColdStartV13.HeatEquation ColdStartV13.HeatNoiseScore ColdStartV13.RetainedHeatNoiseScore
open ColdStartV13.OUProjection
open ColdStartV13.HeatConditionalDissipation ColdStartV13.SourceFisherProjection
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section
variable {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem retained_score_expected_sq (ν : Measure A) [IsProbabilityMeasure ν]
    (κ : Kernel A E) [IsMarkovKernel κ] {v : ℝ} (hv : 0 < v)
    (hX : Integrable (Prod.snd : A×E→E) (ν ⊗ₘ κ)) :
    let f := fun z : A×E => ‖logDensityScore (κ z.1) v z.2‖^2
    Integrable f (heatJoint ν κ v) ∧
      (∫ z, f z ∂heatJoint ν κ v) ≤ v⁻¹ * ∫ g : E, ‖g‖^2 ∂stdGaussian E := by
  intro f
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let η := κ ×ₖ Kernel.const A (stdGaussian E)
  let μ := ν ⊗ₘ η
  let Z := fun z : A×(E×E) => (z.1,heatObservation v z.2)
  let T : (A×E)×E≃ᵐ A×(E×E) := MeasurableEquiv.prodAssoc
  let G : A×(E×E)→E := fun z => -(Real.sqrt v)⁻¹ • z.2.2
  let P := (ν ⊗ₘ κ).prod (stdGaussian E)
  have hμ : P.map T = μ := retainAssoc_gaussian ν κ
  have hZ : Measurable Z := by unfold Z heatObservation; fun_prop
  have hJ : μ.map Z = heatJoint ν κ v := by rw [← hμ,Measure.map_map hZ T.measurable]; rfl
  have hG : Measurable G := measurable_const.smul (measurable_snd.comp measurable_snd)
  have hG2 : MemLp G 2 μ := by
    rw [← hμ]
    apply (memLp_map_measure_iff hG.aestronglyMeasurable T.measurable.aemeasurable).2
    exact ((IsGaussian.memLp_two_id (μ:=stdGaussian E)).comp_snd (ν ⊗ₘ κ)).const_smul _
  have hI := retained_heat_score_noise ν κ hX hv
  have hM : AEStronglyMeasurable f (μ.map Z) :=
    ((measurable_conditional_logScore κ hv).norm.pow 2).aestronglyMeasurable
  have hCE : Integrable (f ∘ Z) μ := by
    refine ((memLp_condExp hZ.comap_le hG2).integrable_norm_pow' (p:=2)).congr ?_
    exact hI.mono (fun z hz => congrArg (fun x : E => ‖x‖^2) hz)
  have hGI : Integrable (fun z : A×(E×E) => ‖G z‖^2) μ := hG2.integrable_norm_pow' (p:=2)
  have hL := integral_norm_condExp_rpow_le
    (m := (inferInstance : MeasurableSpace (A×E)).comap Z) (μ:=μ) (f:=G)
    (p:=2) (by norm_num) (by simpa only [Real.rpow_two] using hGI)
  simp only [Real.rpow_two] at hL
  rw [← hJ]
  refine ⟨(integrable_map_measure hM hZ.aemeasurable).2 hCE,?_⟩
  rw [integral_map hZ.aemeasurable hM]
  refine (le_trans (le_of_eq (integral_congr_ae (hI.symm.mono
    (fun z hz => congrArg (fun x : E => ‖x‖^2) hz)))) (hL.trans_eq ?_))
  rw [← hμ,integral_map T.measurable.aemeasurable]
  swap
  · exact (hG.norm.pow_const 2).aestronglyMeasurable
  change (∫ z : (A×E)×E, ‖-(Real.sqrt v)⁻¹ • z.2‖^2 ∂P) = _
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,neg_sq,inv_pow,Real.sq_sqrt hv.le]
  have hi : Integrable (fun z : E => ‖z‖^2) (stdGaussian E) :=
    (IsGaussian.memLp_two_id (μ:=stdGaussian E)).integrable_norm_pow' (p:=2)
  have he : (∫ z : (A×E)×E, ‖z.2‖^2 ∂P) = ∫ z : E, ‖z‖^2 ∂stdGaussian E := by
    rw [integral_prod _ (hi.comp_snd (ν ⊗ₘ κ))]
    simp [probReal_univ]
  rw [integral_const_mul,he]

end
end ColdStartV13.HeatScoreEnergy


#assert_standard_axioms ColdStartV13.HeatScoreEnergy.retained_score_expected_sq
#print axioms ColdStartV13.HeatScoreEnergy.retained_score_expected_sq
