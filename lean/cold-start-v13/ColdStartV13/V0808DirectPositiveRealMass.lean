import ColdStartV13.StandardAxiomAudit
import Mathlib.MeasureTheory.Integral.Bochner.Basic
namespace ColdStartV13.V0808DirectPositiveRealMass
open MeasureTheory
open scoped ENNReal
noncomputable section
variable {A : Type*} [MeasurableSpace A]
theorem actual (M : Measure A) (W : A→ℝ≥0∞) (hm : Measurable W) (hf : ∀a,W a≠⊤)
    {B : ℝ≥0∞} (hB : (∫⁻a,W a ∂M)=B) (hfin : B≠⊤) :
    Integrable (fun a=>(W a).toReal) M ∧ (∫ a,|(W a).toReal| ∂M)=B.toReal := by
  let L := fun a=>(W a).toReal
  have hL : Measurable L := ENNReal.measurable_toReal.comp hm
  have hn (a : A) : 0≤L a := ENNReal.toReal_nonneg
  have he (a : A) : ENNReal.ofReal (L a)=W a := ENNReal.ofReal_toReal (hf a)
  have hI : Integrable L M := by
    refine ⟨hL.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ hn)).2 ?_⟩
    simp_rw [he,hB]
    exact lt_top_iff_ne_top.mpr hfin
  refine ⟨hI,?_⟩
  change (∫ a,|L a| ∂M)=B.toReal
  simp_rw [abs_of_nonneg (hn _)]
  have h := ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hn)
  simp_rw [he,hB] at h
  exact (ENNReal.toReal_ofReal (integral_nonneg hn)).symm.trans (congrArg ENNReal.toReal h)

end
end ColdStartV13.V0808DirectPositiveRealMass
#assert_standard_axioms ColdStartV13.V0808DirectPositiveRealMass.actual
#print axioms ColdStartV13.V0808DirectPositiveRealMass.actual
