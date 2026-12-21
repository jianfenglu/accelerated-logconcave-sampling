import ColdStartV13.HeatPosteriorLowerOnly
import ColdStartV13.HeatPositiveCurvatureDeBruijn
import ColdStartV13.ApproxLMCTransfer
import ColdStartV13.Reuse.TauCeti.ConditionalKL

/-! Exact conditional position-heat entropy/Fisher dissipation. -/
namespace ColdStartV13.HeatConditionalDissipation
open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open ColdStartV13.HeatEndpoint ColdStartV13.HeatTail ColdStartV13.GibbsCurvature
open ColdStartV13.HeatPosteriorLowerOnly ColdStartV13.HeatPositiveCurvatureDeBruijn ColdStartV13.TauCetiPort ColdStartV13.ApproxLMCTransfer
open scoped ENNReal ProbabilityTheory
noncomputable section

variable {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Add an actual independent centered Gaussian in the conditional coordinate. -/
def heatKernel (v : ℝ) : Kernel E E := gaussianStep id v

instance heatKernel_markov (v : ℝ) : IsMarkovKernel (heatKernel (E:=E) v) :=
  gaussianStep_markov id measurable_id v

theorem heatKernel_comp_apply (κ : Kernel A E) [IsMarkovKernel κ] (v : ℝ) (a : A) :
    (heatKernel v ∘ₖ κ) a = heatLaw (κ a) v := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [Kernel.comp_apply,Measure.lintegral_bind (heatKernel v).aemeasurable hf.aemeasurable,
    heatLaw,lintegral_map hf (by fun_prop),lintegral_prod _ (by fun_prop)]
  apply lintegral_congr
  intro z
  rw [heatKernel,gaussianStep_apply id measurable_id,lintegral_map hf (by fun_prop)]
  rfl

/-- The actual independent-noise position observation, retaining the data. -/
def heatJoint (μ : Measure A) (κ : Kernel A E) (v : ℝ) : Measure (A×E) :=
  ((μ ⊗ₘ κ).prod (stdGaussian E)).map
    (fun z : (A×E)×E => (z.1.1,z.1.2+Real.sqrt v • z.2))

theorem heatJoint_eq_compProd (μ : Measure A) [IsProbabilityMeasure μ]
    (κ : Kernel A E) [IsMarkovKernel κ] (v : ℝ) :
    heatJoint μ κ v = μ ⊗ₘ (heatKernel v ∘ₖ κ) := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hM : Measurable (fun z : (A×E)×E => (z.1.1,z.1.2+Real.sqrt v • z.2)) := by fun_prop
  have hF : Measurable (fun z : (A×E)×E => f (z.1.1,z.1.2+Real.sqrt v • z.2)) := hf.comp hM
  rw [heatJoint,lintegral_map hf hM,lintegral_prod _ hF.aemeasurable,
    Measure.lintegral_compProd hF.lintegral_prod_right',Measure.lintegral_compProd hf]
  apply lintegral_congr
  intro x
  have hf' : Measurable (fun y : E => f (x,y)) := hf.comp (measurable_const.prodMk measurable_id)
  have hf'' : Measurable (fun z : E×E => f (x,z.1+Real.sqrt v • z.2)) := by fun_prop
  rw [heatKernel_comp_apply,heatLaw,lintegral_map hf' (by fun_prop),lintegral_prod _ hf''.aemeasurable]

/-- Mean position Fisher pressure after increasing the position variance.
The retained datum is commonly the unrefreshed momentum. -/
def conditionalHeatFisher (μ : Measure A) (κ : Kernel A E) (q : Measure E) (v : ℝ) : ℝ≥0∞ :=
  ∫⁻ a, ENNReal.ofReal ((v/2)*relativeFisher (κ a) q v) ∂μ

/-- The first noise consumes at least v/2 times the position Fisher of
the actual resulting law, expressed fibrewise. No latent moment premise. -/
theorem conditional_heat_dissipation [Nontrivial E]
    (μ ν : Measure A) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : Kernel A E) [IsMarkovKernel κ] {W : E→ℝ} {h v : ℝ}
    (hv : 0 < v) (hW : Continuous W)
    (hIW : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hh : 0 ≤ h) (hsc : StrongConvexOn univ h W)
    (hFin : klDiv (μ ⊗ₘ κ) (ν.prod (gibbs W)) ≠ ⊤) :
    klDiv (heatJoint μ κ v) (ν.prod (heatLaw (gibbs W) v)) +
      conditionalHeatFisher μ κ (gibbs W) v ≤ klDiv (μ ⊗ₘ κ) (ν.prod (gibbs W)) := by
  let q := gibbs W
  let : IsProbabilityMeasure q := gibbs_probability hIW
  let : IsProbabilityMeasure (heatLaw q v) := isProbabilityMeasure_heatLaw q v
  let η := Kernel.const A q
  let η' := Kernel.const A (heatLaw q v)
  let κ' := heatKernel v ∘ₖ κ
  have hM : Measurable (fun a => klDiv (κ a) q) := Kernel.measurable_klDiv κ η
  have hM' : Measurable (fun a => klDiv (κ' a) (heatLaw q v)) := Kernel.measurable_klDiv κ' η'
  have hChain : klDiv (μ ⊗ₘ κ) (ν.prod q) = klDiv μ ν + ∫⁻ a, klDiv (κ a) q ∂μ := by
    rw [← Measure.compProd_const,klDiv_compProd_eq_add_lintegral]
    rfl
  have hChain' : klDiv (heatJoint μ κ v) (ν.prod (heatLaw q v)) =
      klDiv μ ν + ∫⁻ a, klDiv (κ' a) (heatLaw q v) ∂μ := by
    rw [heatJoint_eq_compProd,← Measure.compProd_const,klDiv_compProd_eq_add_lintegral]
    rfl
  have hCondFin : (∫⁻ a, klDiv (κ a) q ∂μ) ≠ ⊤ := by
    change klDiv (μ ⊗ₘ κ) (ν.prod q) ≠ ⊤ at hFin
    rw [hChain] at hFin
    exact (ENNReal.add_ne_top.mp hFin).2
  have hC : ∀ᵐ a ∂μ, klDiv (κ' a) (heatLaw q v) +
      ENNReal.ofReal ((v/2)*relativeFisher (κ a) q v) ≤ klDiv (κ a) q := by
    filter_upwards [ae_lt_top hM hCondFin] with a ha
    let I := relativeFisher (κ a) q v
    have hI : 0 ≤ I := integral_nonneg (fun _ => sq_nonneg _)
    have hK : klDiv (κ a) q ≠ ⊤ := ha.ne
    have hth := (ct_heat_lowerOnly (κ a) hW hIW hh hsc hv hK).2
    rw [observedFisher_eq_heatFisher (κ a) q hv] at hth
    change (1+h*v)*v/2*I ≤ (klDiv (κ a) q).toReal -
      (klDiv (heatLaw (κ a) v) (heatLaw q v)).toReal at hth
    have hA : v/2*I ≤ (1+h*v)*v/2*I := by
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (le_mul_of_one_le_left hv.le (by linarith only [mul_nonneg hh hv.le])) (by norm_num)) hI
    have hB : klDiv (heatLaw (κ a) v) (heatLaw q v) ≠ ⊤ :=
      ne_of_lt ((heatLaw_klDiv_le (κ a) q v).trans_lt ha)
    rw [heatKernel_comp_apply,← ENNReal.toReal_le_toReal
      (ENNReal.add_ne_top.mpr ⟨hB,ENNReal.ofReal_ne_top⟩) hK,
      ENNReal.toReal_add hB ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (mul_nonneg (by positivity) hI)]
    linarith
  change klDiv (heatJoint μ κ v) (ν.prod (heatLaw q v)) +
    (∫⁻ a, ENNReal.ofReal ((v/2)*relativeFisher (κ a) q v) ∂μ) ≤ klDiv (μ ⊗ₘ κ) (ν.prod q)
  rw [hChain,hChain',add_assoc,add_comm (∫⁻ a, klDiv (κ' a) (heatLaw q v) ∂μ),
    ← lintegral_add_right _ hM']
  apply add_le_add_right
  exact lintegral_mono_ae (hC.mono (fun _ h => by rwa [add_comm]))

end
end ColdStartV13.HeatConditionalDissipation
