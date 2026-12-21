import ColdStartV13.ObservationDerivatives

/-! The initial displacement reference-score input at the exact
source gain c=1/2, with spatial shift held fixed. -/
namespace ColdStartV13.InitialRefCentreScore
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianObservation
open ColdStartV13.ObservationDerivatives ColdStartV13.ForceMixing
open scoped ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem original_initial_reference_center_gradient {F : E→ℝ} (hF : ContDiff ℝ 1 F)
    {a : NNReal} (hLip : LipschitzWith a (gradient F))
    (hZ : Integrable (fun y => Real.exp (-F y)) volume) (x z : E) :
    let π := gibbs F
    let r := Real.sqrt (3/4)
    HasGradientAt (fun x => Real.log ((likelihoodRatio π x 1 (1/2) r z).toReal))
      (meanForce π F 1 x-meanForce π F r (x+(1/2:ℝ) • z)) x := by
  dsimp
  have h := scalar_gain_logDensity_hasGradientAt hF hLip hZ (r:=1) (s:=Real.sqrt (3/4))
    one_pos (Real.sqrt_pos.mpr (by norm_num)) x (1/2) z
  simpa only [one_mul,shiftedCenter] using h

end
end ColdStartV13.InitialRefCentreScore

