import ColdStartV13.VisitJointPairAdjoint
import ColdStartV13.VisitNativeObservedMoment
namespace ColdStartV13.VisitObservedPairIntegrable
open MeasureTheory
open ColdStartV13.VisitStackPriceCalculus ColdStartV13.VisitStackThirdCalculus ColdStartV13.VisitDensityRatioCalculus
open ColdStartV13.VisitNativePairAdjoints ColdStartV13.VisitFullArrayChart ColdStartV13.VisitChartContinuity
open ColdStartV13.VisitJetPolyPrice ColdStartV13.VisitTameIntegrand ColdStartV13.VisitTestedScorePrice
open ColdStartV13.VisitPricedObservedScore ColdStartV13.VisitRawLogPrice ColdStartV13.VisitNativeObservedMoment
open ColdStartV13.RelativeDeBruijn ColdStartV13.ExponentialSquareMoment
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
set_option maxHeartbeats 850000
theorem score_pair (m : Measure E) [m.IsAddHaarMeasure] (C : E≃E)
    (hC : PricedThird ⇑C) (hi : Priced ⇑C.symm) (hI : ContDiff ℝ 3 C.symm)
    (k q : E→ℝ) (hk : RatioTwo k) (hq : RatioTwo q) (hm : HasMoment (densityLaw m k)) (u v : E) :
    let p := obs C k
    let L := fun x=>Real.log (p x/q x)
    Integrable (fun x=>dir L u x*dir L v x) ((densityLaw m k).map C) := by
  intro p L
  have hp := positive_C2_density_of_chart m C hC.smooth hI k hk.smooth hk.pos
  have hObs := priced_observed_score C hC hi hI k (hk.smooth.differentiable (by norm_num)) hk.pos (ratio_jet hk)
  have hl := relative_jet p q (hp.2.1.differentiable (by norm_num)) (hq.smooth.differentiable (by norm_num)) hp.2.2 hq.pos hObs (ratio_jet hq)
  obtain ⟨_,_,hh⟩ := hC.price
  have H := map_lipschitz hh.lip hm
  let : IsFiniteMeasure ((densityLaw m k).map C) := finite_of_moment H
  exact ((Tame.jet (dir_jet L hl u)).mul (Tame.jet (dir_jet L hl v))).int _ H
end
end ColdStartV13.VisitObservedPairIntegrable
#print axioms ColdStartV13.VisitObservedPairIntegrable.score_pair
