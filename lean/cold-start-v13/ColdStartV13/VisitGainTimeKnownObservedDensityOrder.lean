import ColdStartV13.VisitGainTimeHigherChartDensity
import ColdStartV13.VisitGainTimeSideLogRead

/-! Transport spatial regularity to the *selected* positive Haar
density of the same actual chart, by density uniqueness rather than
choosing a different conditional representative. -/
namespace ColdStartV13.VisitGainTimeKnownObservedDensityOrder
open MeasureTheory
open scoped ContDiff
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitFullArrayChart (positive_C2_density_of_chart)
open ColdStartV13.VisitSideLogDensityIdentification (continuous_density_unique)
open ColdStartV13.RelativeDeBruijn (densityLaw)
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem actual (m : ℕ) (v μ : Measure E) [v.IsAddHaarMeasure]
    (e : E≃E) (hE : ContDiff ℝ 3 e) (hI : ContDiff ℝ 3 e.symm)
    (hI' : ContDiff ℝ ((m+1:ℕ):WithTop ℕ∞) e.symm)
    (f g : E→ℝ) (hf : μ=densityLaw v f) (hG : μ.map e=densityLaw v g)
    (hF : ContDiff ℝ 2 f) (hF' : ContDiff ℝ (m:WithTop ℕ∞) f) (hC : Continuous g)
    (hPos : ∀y,0<f y) (hg : ∀y,0≤g y) :
    ContDiff ℝ (m:WithTop ℕ∞) g := by
  obtain ⟨hL,_,hPos'⟩ := positive_C2_density_of_chart v e hE hI f hF hPos
  have hEq₀ : densityLaw v g=densityLaw v (obs e f) := by
    rw [←hG,hf]
    exact hL
  obtain ⟨hF₂,_,_⟩ := VisitGainTimeHigherChartDensity.actual m e (hE.differentiable (by norm_num))
    hI' f hF' hPos
  have hEq : g=obs e f :=
    continuous_density_unique v g (obs e f) hC hF₂.continuous hg (fun y=>(hPos' y).le) hEq₀
  exact hEq.symm ▸ hF₂

#print axioms actual
end
end ColdStartV13.VisitGainTimeKnownObservedDensityOrder
