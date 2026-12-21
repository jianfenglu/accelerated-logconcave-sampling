import ColdStartV13.VisitDerivativeWindowBudget
import ColdStartV13.VisitPrecisionSignSelection
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Exact source precision bump as a probability measure. Neither
normalization nor the underlying set integral is altered. -/
namespace ColdStartV13.VisitDerivativeBump
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal
noncomputable section

def bumpLaw (a : ℝ) (χ : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Icc a (a+1))).withDensity (fun p => ENNReal.ofReal (χ p))

theorem bumpLaw_probability (a : ℝ) (χ : ℝ → ℝ)
    (hχ : ∀ p, 0 ≤ χ p)
    (hI : IntegrableOn χ (Icc a (a+1))) (hMass : (∫ p in Icc a (a+1), χ p) = 1) :
    IsProbabilityMeasure (bumpLaw a χ) := by
  refine ⟨?_⟩
  rw [bumpLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hχ),hMass,ENNReal.ofReal_one]

theorem bumpLaw_supported (a : ℝ) (χ : ℝ → ℝ) :
    ∀ᵐ p ∂bumpLaw a χ, p ∈ Icc a (a+1) :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Icc)

theorem bumpLaw_integral (a : ℝ) (χ k : ℝ → ℝ)
    (hM : Measurable χ) (hχ : ∀ p, 0 ≤ χ p) :
    (∫ p, k p ∂bumpLaw a χ) = ∫ p in Icc a (a+1), χ p*k p := by
  have he : (fun p => ENNReal.ofReal (χ p)) = (fun p => (Real.toNNReal (χ p):ℝ≥0∞)) := by
    rfl
  rw [bumpLaw,he,integral_withDensity_eq_integral_smul (hM.real_toNNReal)]
  simp only [NNReal.smul_def,Real.coe_toNNReal _ (hχ _),smul_eq_mul]

theorem bumpLaw_subprobability (a : ℝ) (χ : ℝ → ℝ) (hχ : ∀ p, χ p ≤ 1) :
    IsFiniteMeasure (bumpLaw a χ) ∧ (bumpLaw a χ).real univ ≤ 1 := by
  have hM : bumpLaw a χ univ ≤ 1 := by
    rw [bumpLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    calc
      _ ≤ ∫⁻ _ in Icc a (a+1), (1:ℝ≥0∞) :=
        lintegral_mono fun p => (ENNReal.ofReal_le_ofReal (hχ p)).trans_eq ENNReal.ofReal_one
      _ = _ := by
        rw [lintegral_const,one_mul,Measure.restrict_apply MeasurableSet.univ,
          univ_inter,Real.volume_Icc,show a+1-a=1 by ring,ENNReal.ofReal_one]
  refine ⟨⟨hM.trans_lt (by simp)⟩,?_⟩
  exact (ENNReal.toReal_mono ENNReal.one_ne_top hM).trans_eq ENNReal.toReal_one

end
end ColdStartV13.VisitDerivativeBump

open ColdStartV13.VisitDerivativeBump
#print axioms bumpLaw_probability
#print axioms bumpLaw_supported
#print axioms bumpLaw_integral

#print axioms bumpLaw_subprobability
