import ColdStartV13.SignedReferenceDefect

/-! Joint relative-RN defect of a conditional visit. Conditioning data
may include the entire prior history and all unchanged blocks. -/
namespace ColdStartV13.ConditionalVisitDefect
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open ColdStartV13.SignedReferenceDefect
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section
variable {A E Ω : Type*} [MeasurableSpace A] [MeasurableSpace E] [MeasurableSpace Ω]
    [MeasurableSpace.CountableOrCountablyGenerated A E]

def conditionalLLR (κ η : Kernel A E) (z : A×E) : ℝ :=
  Real.log (Kernel.rnDeriv κ η z.1 z.2).toReal

theorem conditionalLLR_measurable (κ η : Kernel A E) :
    Measurable (conditionalLLR κ η) :=
  Real.measurable_log.comp (Kernel.measurable_rnDeriv κ η).ennreal_toReal

theorem conditionalLLR_on_actual (ρ : Measure A) [IsFiniteMeasure ρ]
    (κ η : Kernel A E) [IsFiniteKernel κ] [IsFiniteKernel η]
    {P : Measure (A×E)} (hP : P ≪ ρ ⊗ₘ κ) (hA : ∀ᵐ a ∂ρ, κ a ≪ η a) :
    llr (ρ ⊗ₘ κ) (ρ ⊗ₘ η) =ᵐ[P] conditionalLLR κ η := by
  have hρ : ρ ⊗ₘ κ ≪ ρ ⊗ₘ η := Measure.absolutelyContinuous_compProd_right_iff.2 hA
  filter_upwards [(hP.trans hρ).ae_eq (rnDeriv_measure_compProd_right ρ κ η)] with z hz
  exact congrArg (fun s : ℝ≥0∞ => Real.log s.toReal) hz

theorem conditionalLLR_fibre (κ η : Kernel A E) [IsFiniteKernel κ] [IsFiniteKernel η]
    (a : A) (hA : κ a ≪ η a) :
    (fun x => conditionalLLR κ η (a,x)) =ᵐ[κ a] llr (κ a) (η a) := by
  filter_upwards [hA.ae_eq (Kernel.rnDeriv_eq_rnDeriv_measure (κ:=κ) (η:=η) (a:=a))] with x hz
  exact congrArg (fun s : ℝ≥0∞ => Real.log s.toReal) hz

theorem conditional_visit_entropy_change (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (ρ : Measure A) [IsProbabilityMeasure ρ] (κ η : Kernel A E)
    [IsMarkovKernel κ] [IsMarkovKernel η] (T : Ω≃ᵐ (A×E))
    (hPQ : P ≪ Q) (hQ : Q.map T = ρ ⊗ₘ κ)
    (hA : ∀ᵐ a ∂ρ, κ a ≪ η a) (hI : Integrable (llr P Q) P)
    (hD : Integrable (conditionalLLR κ η ∘ T) P) :
    klDiv (P.map T) (ρ ⊗ₘ η) ≠ ⊤ ∧
    (klDiv (P.map T) (ρ ⊗ₘ η)).toReal =
      (klDiv P Q).toReal+∫ x, conditionalLLR κ η (T x) ∂P := by
  have hQR : Q.map T ≪ ρ ⊗ₘ η := by
    rw [hQ]
    exact Measure.absolutelyContinuous_compProd_right_iff.2 hA
  have hP' : P.map T ≪ ρ ⊗ₘ κ := by rw [← hQ]; exact hPQ.map T.measurable
  have he := conditionalLLR_on_actual ρ κ η hP' hA
  rw [← hQ] at he
  exact realized_ref_defect P Q (ρ ⊗ₘ η) T hPQ hQR hI
    (ae_of_ae_map T.measurable.aemeasurable he) hD

end
end ColdStartV13.ConditionalVisitDefect

