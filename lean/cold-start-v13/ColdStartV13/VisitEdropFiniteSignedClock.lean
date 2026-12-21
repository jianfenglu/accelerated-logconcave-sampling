import Mathlib.MeasureTheory.Integral.Prod

namespace ColdStartV13.VisitEdropFiniteSignedClock
open Filter MeasureTheory
open scoped ENNReal
noncomputable section
variable {E P : Type*} [MeasurableSpace E] [MeasurableSpace P]

/-- A measured signed clock with finite paid absolute error from an
integrable physical endpoint is itself integrable. The resulting
upper bound retains the original signed average. -/
theorem actual (μ : Measure E) (ν : Measure P) [SFinite μ] [SFinite ν]
    (A Q : E×P→ℝ) (hA : Integrable A (μ.prod ν))
    (hQ : AEStronglyMeasurable Q (μ.prod ν)) (C : ℝ≥0∞) (hC : C≠⊤)
    (hPay : (∫⁻ x,∫⁻ w,ENNReal.ofReal |A (x,w)-Q (x,w)| ∂ν ∂μ)≤C) :
    Integrable Q (μ.prod ν) ∧
      (∫ x,∫ w,A (x,w) ∂ν ∂μ) ≤
        (∫ x,∫ w,Q (x,w) ∂ν ∂μ)+C.toReal := by
  let D := fun z : E×P=>A z-Q z
  have hDm : AEStronglyMeasurable D (μ.prod ν) := hA.aestronglyMeasurable.sub hQ
  have hAbsM : AEMeasurable (fun z=>ENNReal.ofReal |D z|) (μ.prod ν) := by
    simpa only [Real.norm_eq_abs] using hDm.norm.aemeasurable.ennreal_ofReal
  have hP : (∫⁻ z,ENNReal.ofReal |D z| ∂μ.prod ν)≤C := by
    rw [lintegral_prod _ hAbsM]
    exact hPay
  have hD : Integrable D (μ.prod ν) := by
    refine ⟨hDm,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_eq_abs] using hP.trans_lt (lt_top_iff_ne_top.mpr hC)
  have hQi : Integrable Q (μ.prod ν) := by
    apply (hA.sub hD).congr
    exact ae_of_all _ (fun z=>by
      change A z-(A z-Q z)=Q z
      ring)
  have hLe : (∫ z,D z ∂μ.prod ν)≤∫ z,|D z| ∂μ.prod ν :=
    integral_mono hD hD.abs (fun z=>le_abs_self (D z))
  have hAbs : (∫ z,|D z| ∂μ.prod ν)≤C.toReal := by
    have he := ofReal_integral_eq_lintegral_ofReal hD.abs (ae_of_all _ (fun z=>abs_nonneg (D z)))
    have hni : 0≤(∫ z,|D z| ∂μ.prod ν) := integral_nonneg (fun z=>abs_nonneg (D z))
    simpa only [ENNReal.toReal_ofReal hni] using ENNReal.toReal_mono hC (he.trans_le hP)
  have hDiff : (∫ z,A z ∂μ.prod ν)-(∫ z,Q z ∂μ.prod ν)≤C.toReal := by
    rw [←integral_sub hA hQi]
    exact hLe.trans hAbs
  refine ⟨hQi,?_⟩
  rw [←integral_prod _ hA,←integral_prod _ hQi]
  linarith

end
end ColdStartV13.VisitEdropFiniteSignedClock
#print axioms ColdStartV13.VisitEdropFiniteSignedClock.actual
