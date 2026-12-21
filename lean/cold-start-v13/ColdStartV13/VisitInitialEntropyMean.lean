import ColdStartV13.VisitInitialEntropyIBP
import ColdStartV13.VisitInitialEntropyClosed
import ColdStartV13.VisitFixedMomentDCT
import ColdStartV13.VisitPhysicalTimeFluxPriced
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace ColdStartV13.VisitInitialEntropyMean
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTimeChartJacobi ColdStartV13.VisitChartDivergence ColdStartV13.VisitChartContinuity
open ColdStartV13.VisitInitialReferencePDE ColdStartV13.VisitInitialReferencePrices
open ColdStartV13.VisitInitialPhysicalFields ColdStartV13.VisitActualMovingChartControls
open ColdStartV13.VisitMovingChartControls ColdStartV13.VisitMovingRelativeNativeScore
open ColdStartV13.VisitJetPolyPrice ColdStartV13.VisitFamilyPoly ColdStartV13.VisitRelativePairUniform
open ColdStartV13.VisitNativeObservedMoment ColdStartV13.VisitFixedMomentDCT
open ColdStartV13.VisitMovingDensityScore ColdStartV13.VisitDensityRatioCalculus
open ColdStartV13.VisitTestedScorePrice
open ColdStartV13.VisitFullArrayChart ColdStartV13.VisitPricedObservedScore ColdStartV13.VisitRawLogPrice
open ColdStartV13.VisitInitialEntropyMaterial ColdStartV13.VisitInitialEntropyIBP ColdStartV13.VisitInitialEntropyClosed
open ColdStartV13.VisitPricedGainFlux (tr)
open ColdStartV13.FisherHeatPointwise ColdStartV13.RelativeDeBruijn ColdStartV13.ExponentialSquareMoment
open scoped Topology
noncomputable section

private theorem anchored {E : Type*} [NormedAddCommGroup E] (J W : ℝ→E→ℝ)
    (h₀ : ∀x,J 0 x=0) (hC : ∀x,ContinuousOn (fun t=>J t x) (Icc (0:ℝ) (1/2)))
    (hD : ∀ t∈IntTime,∀x,HasDerivAt (fun s=>J s x) (W t x) t)
    (hW : Family (fun i : IntTime=>W i.val)) : Family (fun i : IntTime=>J i.val) := by
  obtain ⟨g,hg,hW'⟩ := hW
  refine ⟨g,hg,?_⟩
  intro i x
  have hi := i.property
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope (fun s=>J s x) (fun s=>W s x) hi.1
    ((hC x).mono (Icc_subset_Icc_right hi.2.le))
    (fun r hr=>hD r ⟨hr.1,hr.2.trans hi.2⟩ x)
  have h := hW' ⟨r,hr.1,hr.2.trans hi.2⟩ x
  change ‖W r x‖≤g x at h
  rw [h₀ x,sub_zero,sub_zero] at he
  have he' : J (i.val) x=W r x*i.val := ((eq_div_iff hi.1.ne').mp he).symm
  change ‖J i.val x‖≤g x
  rw [he',norm_mul,Real.norm_of_nonneg hi.1.le]
  exact (mul_le_mul_of_nonneg_left (by linarith only [hi.2] : i.val≤1)
    (norm_nonneg (W r x))).trans (by simpa using h)

variable {d n : ℕ}
local notation "X" => Space d
local notation "E" => State d n

set_option maxHeartbeats 850000 in
/-- Actual log defect on the one fixed raw law; original chart and
reference determine the derivative and the noncompact adjoint. The
closed-clock geometric assumption is only invertibility of D_T,
already strict for scheduled charts, never endpoint differentiability. -/
theorem tested_mean (P : Measure X) [IsProbabilityMeasure P]
    (R : X→L[ℝ]ArraySpace n d) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X)
    (T : ℝ×E→E) (hT : ContDiff ℝ 3 T) (h₀ : ∀y,T (0,y)=y)
    (hdet : ∀t∈Icc (0:ℝ) (1/2),∀y,(jac T t y).det≠0)
    (e : ℝ→E≃E) (he : ∀t∈IntTime,∀y,e t y=T (t,y))
    (hc : Controls (fun s : IntTime=>e s.val) (fun s=>vel T s.val))
    (f : E→ℝ) (hf : RatioTwo f) (hm : HasMoment (densityLaw (vol d n) f)) (t : ℝ) (ht : t∈IntTime) :
    let μ₀ := densityLaw (vol d n) f
    let μ := μ₀.map (e t)
    let p := obs (e t) f
    let q := rdens P R t
    let V := fun y=>adv T (e t) t y-initVel (logDensity P (1-t^2)) R t y
    let L := fun y=>Real.log (p y/q y)
    HasDerivAt (fun u=>∫ y,j P R T u y ∂μ₀) (∫ y,fderiv ℝ L y (V y) ∂μ) t := by
  intro μ₀ μ p q V L
  let m := vol d n
  let : m.IsAddHaarMeasure := by dsimp [m,vol]; infer_instance
  let : IsFiniteMeasure μ₀ := finite_of_moment hm
  let B := fun s=>initVel (logDensity P (1-s^2)) R s
  let v := fun s y=>adv T (e s) s y-B s y
  let G := fun s y=> -div (v s) y-fderiv ℝ (Real.log ∘ rdens P R s) y (v s y)
  let W := fun s y=>G s (T (s,y))
  let ee := fun i : IntTime=>e i.val
  let b := fun i : IntTime=>vel T i.val
  have hsm (s : ℝ) (hs : s∈IntTime) : ContDiff ℝ 3 (e s) := hc.sm ⟨s,hs⟩
  have hin (s : ℝ) (hs : s∈IntTime) : ContDiff ℝ 3 (e s).symm := hc.invsm ⟨s,hs⟩
  have hv (s : ℝ) (hs : s∈IntTime) : 0<1-s^2 := positive (w ⟨s,hs⟩)
  have hd (s : ℝ) (hs : s∈IntTime) (y : E) :
      HasDerivAt (fun u=>j P R T u y) (W s y) s := by
    rw [show W s y = G s (e s y) from congrArg (G s) (he s hs y).symm]
    exact derivative P R hR T (hT.of_le (by norm_num)) s (hv s hs) (e s) (he s hs)
      ((hin s hs).of_le (by norm_num)) y
      ((velocity_C2 T hT s (e s) (hin s hs)).differentiable (by norm_num))
      ((ref_field_C2 P R s (hv s hs)).differentiable (by norm_num))
  obtain ⟨hF,hJ⟩ := fields P R hR ee b hc f hf
  have hJq : Family (fun i : IntTime=>fderiv ℝ (Real.log ∘ rdens P R i.val)) :=
    reindex (VisitInitialReferenceLogPrices.fields P R).1 w
  let trL : (E→L[ℝ]E)→L[ℝ]ℝ := tr
  have htr : Grows trL := grows_lip trL.lipschitzWith
  have hdiv : Family (fun i : IntTime=>div (v i.val)) := hF.dV.comp htr
  have hG : Family (fun i : IntTime=>G i.val) := (neg hdiv).sub (hJq.apply hF.relVel)
  have hC : Family (fun i : IntTime=>fun y=>T (i.val,y)) := by
    rw [show (fun i : IntTime=>fun y=>T (i.val,y))=(fun i=>⇑(ee i)) from
      funext (fun i=>(funext (he i.val i.property)).symm)]
    exact hc.growth.1
  have hW : Family (fun i : IntTime=>W i.val) := hG.pull hC
  have hJ₀ := time_zero P R T (hT.differentiable (by norm_num)) h₀
  have hC₀ := time_continuous P R T (hT.of_le (by norm_num)) hdet
  have hJF : Family (fun i : IntTime=>j P R T i.val) := anchored (j P R T) W hJ₀ hC₀ hd hW
  have hJs (s : ℝ) (hs : s∈IntTime) : Continuous (j P R T s) :=
    space_continuous P R T (hT.of_le (by norm_num)) hdet (closed_mem ⟨s,hs⟩)
  have hLaw := (positive_C2_density_of_chart m (e t) (hsm t ht) (hin t ht) f hf.smooth hf.pos)
  have hden : μ=densityLaw m p := hLaw.1
  obtain ⟨Kl,hKl⟩ := hc.bilip
  have hMo : HasMoment μ := map_lipschitz (hKl ⟨t,ht⟩).1 hm
  have hM : HasMoment (densityLaw m p) := hden ▸ hMo
  let : IsFiniteMeasure (densityLaw m p) := finite_of_moment hM
  have hqq : RatioTwo q := reference_ratio P (hv t ht) (t • R.adjoint)
  have hprice := hc.price ⟨t,ht⟩
  have hObs := priced_observed_score (e t) hprice.1 hprice.2 (hin t ht) f
    (hf.smooth.differentiable (by norm_num)) hf.pos (ratio_jet hf)
  have hTest := tested m p q V (hLaw.2.1.of_le (by norm_num)) (hqq.smooth.of_le (by norm_num))
    hLaw.2.2 hqq.pos hObs (ratio_jet hqq) (hJ ⟨t,ht⟩).2.1 hM
  change Integrable (G t) (densityLaw m p) ∧ Integrable (fun y=>fderiv ℝ L y (V y)) (densityLaw m p) ∧
    (∫ y,G t y ∂densityLaw m p)=∫ y,fderiv ℝ L y (V y) ∂densityLaw m p at hTest
  rw [←hden] at hTest
  have hmC : Measurable (e t) := (hsm t ht).continuous.measurable
  have hInt := (integrable_map_measure hTest.1.aestronglyMeasurable hmC.aemeasurable).mp hTest.1
  have hEqW : W t=G t ∘ e t :=
    funext (fun y=>congrArg (G t) (he t ht y).symm)
  have hMeasW : AEStronglyMeasurable (W t) μ₀ := by
    rw [hEqW]; exact hInt.aestronglyMeasurable
  have hOut := pair μ₀ hm t IntTime (isOpen_Ioo.mem_nhds ht) (j P R T) W
    hJs hMeasW hJF hW hd
  apply hOut.congr_deriv
  rw [hEqW]
  exact (integral_map hmC.aemeasurable hTest.1.aestronglyMeasurable).symm.trans hTest.2.2

#print axioms tested_mean
end
end ColdStartV13.VisitInitialEntropyMean
