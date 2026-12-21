import ColdStartV13.VisitGainReadEnvelope
import ColdStartV13.VisitTestedScorePrice
namespace ColdStartV13.VisitObservedGainReadSplit
open MeasureTheory
open ColdStartV13.VisitStackPriceCalculus ColdStartV13.VisitStackThirdCalculus
open ColdStartV13.VisitChartContinuity ColdStartV13.VisitPricedObservedScore ColdStartV13.VisitPricedGainFlux
open ColdStartV13.VisitGainReadEnvelope ColdStartV13.VisitJetPolyPrice ColdStartV13.VisitDensityRatioCalculus
open ColdStartV13.VisitRawLogPrice ColdStartV13.VisitTestedScorePrice ColdStartV13.VisitFullArrayChart
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
set_option maxHeartbeats 650000
def anchor (C : E≃E) (g r : E→ℝ) (x : E) :=
  fderiv ℝ (fun y=>Real.log (obs C g y/r y)) (C x)
def inverseJet (C : E≃E) (x : E) := fderiv ℝ C.symm (C x)

omit [FiniteDimensional ℝ E] in
theorem split (C : E≃E) (g r : E→ℝ) (k : F→ℝ) (Q : E→L[ℝ]F)
    (hi : Differentiable ℝ C.symm) (hg : ∀ y,0<obs C g y) (hr : ∀ y,0<r y)
    (hk : Differentiable ℝ k) (hkp : ∀ z,0<k z) (hbase : Differentiable ℝ (fun y=>Real.log (obs C g y/r y)))
    (x v : E) :
    fderiv ℝ (fun y=>Real.log (obs C (fun z=>g z*k (Q z)) y/r y)) (C x) v =
      read (anchor C g r) (inverseJet C) (fderiv ℝ (Real.log ∘ k)) Q v x := by
  have eq : (fun y=>Real.log (obs C (fun z=>g z*k (Q z)) y/r y)) =
      fun y=>Real.log (obs C g y / r y)+ Real.log (k (Q (C.symm y))) := by
    funext y
    rw [← Real.log_mul (div_pos (hg y) (hr y)).ne' (hkp _).ne']
    congr 1; unfold obs; ring
  have h := ((hbase (C x)).hasFDerivAt.add
    ((((hk _).log (hkp _).ne').hasFDerivAt.comp _ Q.hasFDerivAt).comp _ (hi (C x)).hasFDerivAt)).fderiv
  rw [eq]
  change fderiv ℝ ((fun y=>Real.log (obs C g y/r y)) + ((fun y=>Real.log (k y)) ∘ ⇑Q) ∘ ⇑C.symm) (C x) v=_
  rw [h]; simp only [add_apply,ContinuousLinearMap.comp_apply,Equiv.symm_apply_apply]
  rfl

variable [MeasurableSpace E] [BorelSpace E]
theorem fixed_prices (m : Measure E) [m.IsAddHaarMeasure] (C : E≃E) (hC : PricedThird (⇑C))
    (hi : Priced (⇑C.symm)) (hI : ContDiff ℝ 3 C.symm) (g r : E→ℝ) (hg : RatioTwo g) (hr : RatioTwo r) :
    Grows (anchor C g r) ∧ Grows (inverseJet C) := by
  have hs := priced_observed_score C hC hi hI g (hg.smooth.differentiable (by norm_num)) hg.pos (ratio_jet hg)
  have hd := positive_C2_density_of_chart m C hC.smooth hI g hg.smooth hg.pos
  have ha := relative_jet (obs C g) r (hd.2.1.differentiable (by norm_num)) (hr.smooth.differentiable (by norm_num))
    hd.2.2 hr.pos hs (ratio_jet hr)
  obtain ⟨_,_,hLip⟩ := hC.price
  exact ⟨grow_comp_lip ha.val hLip.lip,grow_comp_lip (djet hI hi).val hLip.lip⟩
end
end ColdStartV13.VisitObservedGainReadSplit
#print axioms ColdStartV13.VisitObservedGainReadSplit.split
#print axioms ColdStartV13.VisitObservedGainReadSplit.fixed_prices
