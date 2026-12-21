import ColdStartV13.VisitImpulseNativeEntropyAverageTransfer
import Mathlib.MeasureTheory.Integral.Prod

namespace ColdStartV13.VisitImpulseNativeProjectionAv
open MeasureTheory
open scoped ENNReal
noncomputable section
variable {A P : Type*} [MeasurableSpace A] [MeasurableSpace P]

/-- Average the actual fixed-chart projection bound on its original
sample bank. The projected scalar entropy is independent of auxiliary
precision. No extra joint choice of a measurable chart is needed: its
signed upper majorant is L¹ on the actual sample/precision product. -/
theorem actual (μ : Measure A) (π : Measure P) [IsProbabilityMeasure μ] [IsProbabilityMeasure π]
    (H : ℝ) (E : A→ℝ≥0∞) (W : A×P→ℝ) (hW : Integrable W (μ.prod π))
    (h : ∀ᵐ z ∂μ.prod π,E z.1≠⊤ ∧ (E z.1).toReal-H≤W z) :
    (∫⁻ x,E x ∂μ)≠⊤ ∧ (∫⁻ x,E x ∂μ).toReal-H≤∫ x,∫ p,W (x,p) ∂π ∂μ := by
  let ρ := μ.prod π
  obtain ⟨hFin,hB⟩ := VisitImpulseNativeEntropyAverageTransfer.actual ρ H
    (fun z=>E z.1) W hW h
  have hm : ρ.map Prod.fst=μ := by
    change (μ.prod π).map Prod.fst=μ
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  have hle : (∫⁻ x,E x ∂μ)≤∫⁻ z,E z.1 ∂ρ := by
    rw [←hm]
    exact lintegral_map_le E measurable_fst.aemeasurable
  have hf := ne_top_of_le_ne_top hFin hle
  have hI := ENNReal.toReal_mono hFin hle
  rw [integral_prod W hW] at hB
  exact ⟨hf,by linarith only [hI,hB]⟩

end
end ColdStartV13.VisitImpulseNativeProjectionAv
#print axioms ColdStartV13.VisitImpulseNativeProjectionAv.actual
