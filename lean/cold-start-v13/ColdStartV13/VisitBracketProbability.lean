import ColdStartV13.OuterTableColumns

/-! Normalization of the literal bracket measure, independent of the
higher-order score and correction estimates that use this law. -/
namespace ColdStartV13.VisitBracketProbability

open MeasureTheory Set Real Filter
open ColdStartV13.VisitPrecisionAverage ColdStartV13.OuterTableColumns
open scoped ENNReal
noncomputable section

theorem bracket_probability {L : ℝ} (hL : 1≤L) : IsProbabilityMeasure (bracketMeasure L) := by
  let P := endPoint L
  have hP : 10≤P := by dsimp [P,endPoint]; linarith
  have hN := normalization_pos hL
  let f := fun p : ℝ => exp (-p)/normalization L
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hi : IntegrableOn f (Ioc 10 P) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hP).mp (hf.intervalIntegrable 10 P)
  constructor
  rw [bracketMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  change (∫⁻p in Ioc 10 P, ENNReal.ofReal (f p))=1
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun p => div_nonneg (exp_nonneg _) hN.le))]
  rw [←intervalIntegral.integral_of_le hP]
  unfold f
  rw [intervalIntegral.integral_div,show (∫p in (10:ℝ)..P, exp (-p))=normalization L from rfl,div_self hN.ne',ENNReal.ofReal_one]

end
end ColdStartV13.VisitBracketProbability

#print axioms ColdStartV13.VisitBracketProbability.bracket_probability
