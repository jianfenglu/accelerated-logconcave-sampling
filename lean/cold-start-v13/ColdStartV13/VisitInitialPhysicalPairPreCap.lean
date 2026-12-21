import ColdStartV13.VisitPhysicalTimeFluxPriced

namespace ColdStartV13.VisitInitialPhysicalPairPreCap
open MeasureTheory ProbabilityTheory Set ContinuousLinearMap Filter
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTimeChartJacobi ColdStartV13.VisitInitialReferencePDE
open ColdStartV13.VisitInitialReferencePrices ColdStartV13.VisitInitialPhysicalFields
open ColdStartV13.VisitMovingChartControls ColdStartV13.VisitChartContinuity
open ColdStartV13.VisitActualMovingChartControls
open ColdStartV13.VisitMovingRelativeNativeScore ColdStartV13.VisitRelativePairUniform
open ColdStartV13.VisitRelativePairAdjoint ColdStartV13.VisitJetPolyPrice
open ColdStartV13.VisitFamilyPoly ColdStartV13.VisitTranslatedPolyIntegral
open ColdStartV13.VisitNativeObservedMoment ColdStartV13.VisitTestedScorePrice
open ColdStartV13.VisitFullArrayChart ColdStartV13.VisitPricedObservedScore ColdStartV13.VisitRawLogPrice
open ColdStartV13.VisitDensityRatioCalculus
open ColdStartV13.FisherHeatPointwise ColdStartV13.RelativeDeBruijn ColdStartV13.ExponentialSquareMoment
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "E" => State d n

/-- Uniform expected derivative of the exact physical pair columns
with frozen original directions. The charge is only a finite
existence bound, constructed on the same raw law from the
material pre family. This is what permits the signed quadrature
FTC despite no endpoint derivatives being needed. -/
theorem actual (P : Measure X) [IsProbabilityMeasure P] (R : X→L[ℝ]ArraySpace n d)
    (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X)
    (T : ℝ×E→E) (e : ℝ→E≃E)
    (hc : Controls (fun s : IntTime=>e s.val) (fun s=>vel T s.val))
    (f : E→ℝ) (hf : RatioTwo f) (hm : HasMoment (densityLaw (vol d n) f)) (u v : E) :
    let μ₀ := densityLaw (vol d n) f
    let p := fun t=>obs (e t) f
    let q := rdens P R
    let L := fun t y=>Real.log (p t y)-Real.log (q t y)
    let B := fun t=>initVel (logDensity P (1-t^2)) R t
    let V := fun t y=>adv T (e t) t y-B t y
    ∃K:ℝ,0≤K ∧ ∀ t∈IntTime,
      Integrable (post (q t) (L t) (B t) (V t) u 0 v 0) (μ₀.map (e t)) ∧
      ‖∫ y,post (q t) (L t) (B t) (V t) u 0 v 0 y ∂μ₀.map (e t)‖≤K := by
  intro μ₀ p q L B V
  let m := vol d n
  let : m.IsAddHaarMeasure := by dsimp [m,vol];infer_instance
  let : IsFiniteMeasure μ₀ := finite_of_moment hm
  let ee := fun i : IntTime=>e i.val
  let b := fun i : IntTime=>vel T i.val
  have hsm (s : ℝ) (hs : s∈IntTime) : ContDiff ℝ 3 (e s) := hc.sm ⟨s,hs⟩
  have hin (s : ℝ) (hs : s∈IntTime) : ContDiff ℝ 3 (e s).symm := hc.invsm ⟨s,hs⟩
  obtain ⟨hFam,hJet⟩ := fields P R hR ee b hc f hf
  have hPre := (VisitRelativePairUniform.product hFam (fun _=>u) (fun _=>0)
    (fun _=>v) (fun _=>0) (Family.const u) (Family.const 0) (Family.const v) (Family.const 0)).2
  have hW : Family (fun i : IntTime=>fun y=>pre (p i.val) (q i.val) (L i.val)
      (B i.val) (V i.val) u 0 v 0 (e i.val y)) := hPre.pull hc.growth.1
  obtain ⟨c,hc₀,k,hprice⟩ := hW.bound
  let G := fun y : E=>c*(1+‖y‖)^k
  have hG (y : E) : 0≤G y := by dsimp [G];positivity
  have hGI : Integrable G μ₀ := poly_int hm ⟨c,hc₀,k,fun y=>by rw [Real.norm_of_nonneg (hG y)]⟩
    (by dsimp [G];fun_prop)
  refine ⟨∫ y,G y ∂μ₀,integral_nonneg hG,?_⟩
  intro t ht
  have hp₀ := positive_C2_density_of_chart m (e t) (hsm t ht) (hin t ht) f hf.smooth hf.pos
  have hDen : μ₀.map (e t)=densityLaw m (p t) := hp₀.1
  have hpC : ContDiff ℝ 1 (p t) := hp₀.2.1.of_le (by norm_num)
  have hq := reference_ratio P (positive (w ⟨t,ht⟩)) (t • R.adjoint)
  have hEq : (fun y=>Real.log (p t y/q t y))=L t :=
    funext (fun y=>Real.log_div (hp₀.2.2 y).ne' (hq.pos y).ne')
  have hObs := priced_observed_score (e t) (hc.price ⟨t,ht⟩).1 (hc.price ⟨t,ht⟩).2
    (hin t ht) f (hf.smooth.differentiable (by norm_num)) hf.pos (ratio_jet hf)
  obtain ⟨J,hJ⟩ := hc.bilip
  have hM : HasMoment (densityLaw m (p t)) := hDen ▸ map_lipschitz (hJ ⟨t,ht⟩).1 hm
  let : IsFiniteMeasure (densityLaw m (p t)) := finite_of_moment hM
  have hT := VisitRelativePairAdjoint.transfer m (p t) (q t) (B t) (V t) hpC hp₀.2.2 hq hObs
    (hJet ⟨t,ht⟩).1 (hJet ⟨t,ht⟩).2.1 (hJet ⟨t,ht⟩).2.2 hM u 0 v 0
  dsimp only at hT
  rw [hEq,←hDen] at hT
  refine ⟨hT.2.1,?_⟩
  rw [←hT.2.2,integral_map ((hsm t ht).continuous.measurable.aemeasurable) hT.1.aestronglyMeasurable]
  have hMi := (integrable_map_measure hT.1.aestronglyMeasurable
    (hsm t ht).continuous.measurable.aemeasurable).mp hT.1
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono_ae hMi.norm hGI (ae_of_all _ (fun y=>hprice ⟨t,ht⟩ y)))

#print axioms actual
end
end ColdStartV13.VisitInitialPhysicalPairPreCap
