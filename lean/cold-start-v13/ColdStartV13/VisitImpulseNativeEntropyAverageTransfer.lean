import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace ColdStartV13.VisitImpulseNativeEntropyAverageTransfer
open MeasureTheory
open scoped ENNReal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The true sampled entropy inequality can be integrated in its
nonnegative KL form before passing to real values. No auxiliary
measurability hypothesis on a choice of per-sample chart is needed:
only the actual signed majorant is an L¹ function. -/
theorem actual (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (H : ℝ) (A : Ω→ℝ≥0∞) (W : Ω→ℝ) (hI : Integrable W ρ)
    (h : ∀ᵐ z ∂ρ,A z≠⊤ ∧ (A z).toReal-H≤W z) :
    (∫⁻ z,A z ∂ρ)≠⊤ ∧ (∫⁻ z,A z ∂ρ).toReal-H≤∫ z,W z ∂ρ := by
  let M := fun z=>H+W z
  have hM : Integrable M ρ := (integrable_const H).add hI
  have hPos : ∀ᵐ z ∂ρ,0≤M z := h.mono (fun z hz=>
    (ENNReal.toReal_nonneg : 0≤(A z).toReal).trans (by
      change (A z).toReal≤H+W z
      linarith only [hz.2]))
  have hPoint : ∀ᵐ z ∂ρ,A z≤ENNReal.ofReal (M z) := by
    filter_upwards [h] with z hz
    rw [←ENNReal.ofReal_toReal hz.1]
    apply ENNReal.ofReal_le_ofReal
    change (A z).toReal≤H+W z
    linarith only [hz.2]
  have hLe := lintegral_mono_ae hPoint
  rw [←ofReal_integral_eq_lintegral_ofReal hM hPos] at hLe
  have hFin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hLe
  have hAvg := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLe
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hPos)] at hAvg
  have hEq : (∫ z,M z ∂ρ)=H+∫ z,W z ∂ρ := by
    unfold M
    rw [integral_add (integrable_const H) hI,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  rw [hEq] at hAvg
  exact ⟨hFin,by linarith only [hAvg]⟩

end
end ColdStartV13.VisitImpulseNativeEntropyAverageTransfer
#print axioms ColdStartV13.VisitImpulseNativeEntropyAverageTransfer.actual
