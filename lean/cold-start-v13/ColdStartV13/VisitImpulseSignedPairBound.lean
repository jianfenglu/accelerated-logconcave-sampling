import ColdStartV13.VisitImpulseLocalClockOriginPair

/-! Absolute price of a *signed expectation*. This estimate is applied
after physical skew cancellation, not to the pre-cancellation integrand.
Both energy bills stay on the original common law. -/
namespace ColdStartV13.VisitImpulseSignedPairBound
open MeasureTheory InnerProductSpace
open scoped ENNReal
noncomputable section

theorem integral {Y E:Type*} [MeasurableSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ:Measure Y} {U W:Y→E}
    (hInt:Integrable (fun y=>inner ℝ (U y) (W y)) μ)
    (hW:AEMeasurable (fun y=>ENNReal.ofReal (‖W y‖^2)) μ) :
    ENNReal.ofReal |∫ y,inner ℝ (U y) (W y) ∂μ|≤
      (∫⁻ y,ENNReal.ofReal (‖U y‖^2) ∂μ)+(∫⁻ y,ENNReal.ofReal (‖W y‖^2) ∂μ) := by
  let f:=fun y=>inner ℝ (U y) (W y)
  calc
    ENNReal.ofReal |∫y,f y ∂μ|≤ENNReal.ofReal (∫y,‖f y‖ ∂μ):=
      ENNReal.ofReal_le_ofReal (by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=μ) f)
    _=∫⁻y,ENNReal.ofReal |f y| ∂μ:=by
      rw [ofReal_integral_norm_eq_lintegral_enorm hInt]
      exact lintegral_congr (fun y=>by rw [←ofReal_norm,Real.norm_eq_abs])
    _≤∫⁻y,ENNReal.ofReal (‖U y‖^2)+ENNReal.ofReal (‖W y‖^2) ∂μ:=by
      apply lintegral_mono
      intro y
      change ENNReal.ofReal |f y|≤ENNReal.ofReal (‖U y‖^2)+ENNReal.ofReal (‖W y‖^2)
      rw [←ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      simpa only [f,inv_one,one_mul,add_comm] using ENNReal.ofReal_le_ofReal
        (VisitImpulseLocalClockOriginPair.young (W y) (U y) (t:=1) zero_lt_one)
    _=_:=lintegral_add_right' _ hW

end
end ColdStartV13.VisitImpulseSignedPairBound
#print axioms ColdStartV13.VisitImpulseSignedPairBound.integral
