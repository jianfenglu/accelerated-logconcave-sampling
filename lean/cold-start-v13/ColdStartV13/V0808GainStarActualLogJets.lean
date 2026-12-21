import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarOriginalWindowAnalytic
import ColdStartV13.V0808GainFixedLengthSideAnalytic
import ColdStartV13.V0808GainStarRegularFrames
import ColdStartV13.V0808GainStarHeightCast

/-! Fill the common LogJets of both Regular frames with the original
positive fixed-length likelihood and exact erased-spare disintegration.
The only remaining inputs are literal identities of the chosen
source/lower/high probability laws. -/
namespace ColdStartV13.V0808GainStarActualLogJets
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open VisitNativeTraceRead (atom peek)
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open VisitStackAuxiliaryFullLabels (M)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs physical_mass)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitCoefficientPhysicalPath (mass retained_mass)
open VisitMomentumRegression (absoluteGain)
open VisitSparePrecisionSpeed (spare_observation_bounds)
open VisitRetainedLikelihoodBridge (relativeJointLog)
open V0808GainUpperSideThinRelativeDensity (positionOffset)
open V0808GainUpperSideThinLog (sidePotential conditionalLog)
open V0808GainConditionalHaar.CanonicalFibre (canonicalSpare)
open V0808GainConditionalHaar.NativeConditional (sideTotal)
open V0808GainConditionalHaar.SideObservation (observeKernel)
open V0808GainPhysicalSplitMap (split)
open V0808GainPhysicalSplitHaar (retainedBase spareDensity)
-- Haar mass is used with its qualified name below.
open V0808GainEndpointStarMaterial (StarMaterial)
open V0808PaidGainHessian (prior)
open VisitChartContinuity (obs)
open VisitAmbientGainPDE (raw)
open VisitFiniteGaussianProjection (TameRatio)
open VisitJointPhaseWhite VisitObservedPhaseWhite RelativeDeBruijn
open VisitSparePhysical (precisionGain)
open V0808GainNativeSplitOrigin (unitRaw)
open ScheduledComparisonLaw (phaseLaw)
open ComparisonPhysicalDraws (readBlock)
open scoped ContDiff ENNReal BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "Y" => X×X
local notation "S" C:max => State d (M (Data.p C) h)
local notation "A" C:max => ArraySpace (M (Data.p C) h) d

theorem actual (C : Data d) (H : C.H=h+1) (E : S C≃S C)
    (c₀ : Fin (M C.p h)→ℝ) (hStar : StarMaterial C H E c₀)
    (hist : ℕ→ℝ×ℝ) (step : ℕ)
    (ζ : Reduction C.p (h+1)) {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16))
    (f₁ : S C→ℝ) (hf₁ : TameRatio f₁ 1)
    (ν : Measure (S C)) [IsProbabilityMeasure ν]
    (side : A C) (j : Fin (M C.p h)) (hSide : readBlock j side=0)
    (hRead : ∀y,peek j (E y)=peek j y)
    (hShift : ∀y z,E (y+atom j z)=E y+atom j z)
    (D : A C→L[ℝ]X) (hD : ∀u,D (atom j u).2=0)
    {r : ℝ} (hr : 0<r) (hr₁ : r≤1)
    {a v : ℝ} (ha : 10≤a) (hav : a≤v)
    (k : ℝ→Joint X→ℝ) :
    let η := physicalCoeffs ζ s
    let m := ∑i,(η i)^2
    let ξ := Precision.ξ C.A C.k C.κ
    let Λ := phaseLaw C.frame h ξ hist (step+1)
    let κ := (canonicalSpare j f₁).comap (fun x : X=>(x,side)) (measurable_id.prodMk measurable_const)
    let J := sidePotential (prior C) (r^2) D side
    let U := fun p=>Function.uncurry
      (relativeJointLog κ (positionOffset j side f₁ (sideTotal j side f₁) J) (absoluteGain m p))
    (unitRaw (Λ.map Prod.swap) η).map E=densityLaw (vol d (M C.p h)) f₁ →
    ν=(retainedBase j).withDensity (V0808GainSameLawFibre.mass volume (spareDensity j f₁)) →
    (∀p,10≤p→
      let b := column ζ s p
      let g := obs E (raw (k p) b)
      ContDiff ℝ 2 (k p) ∧ (∀z,0<k p z) ∧
      (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
        (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) (k p) ∧
      TameRatio g 1 ∧
      (densityLaw (vol d (M C.p h)) g).map (split j)=ν ⊗ₘ observeKernel (canonicalSpare j f₁)
        (absoluteGain m p)) →
    V0808GainStarRegularFrames.LogJets J U a v := by
  intro η m ξ Λ κ J U hUnit hν hFinite
  have hξ : 0<ξ := (VisitPostChartClockRank.parameters C.hA (zero_le_one.trans C.hk) C.hku).2.1
  have hm : 0≤m := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hm' : m≤1/128 := by
    change VisitCoefficientPhysicalPath.mass (physicalCoeffs ζ s)≤_
    rw [physical_mass]
    exact (retained_mass C.p1 ζ s).trans
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.1 hs.2 2) (by norm_num : 0≤(2:ℝ))).trans (by norm_num))
  have hr₂ : 0<r^2 := sq_pos_of_pos hr
  have hJ := V0808GainStarUnitJets.chart_jets C H E c₀ hStar
  have hE : ContDiff ℝ 3 E := (hJ 0).1.1.of_le (by simp)
  have hI : ContDiff ℝ 3 E.symm := (hJ 0).2.1.of_le (by simp)
  let ζ₀ : Reduction C.p C.H := H.symm ▸ ζ
  have hζ : (H ▸ ζ₀ : Reduction C.p (h+1))=ζ :=
    V0808GainStarHeightCast.round H ζ
  refine ⟨?_,V0808GainStarOriginalWindowAnalytic.momentum C H E c₀ hStar hξ hist step ζ hs f₁ hf₁
    side j hSide D hr hr₁ ha hav hUnit⟩
  intro p hp
  obtain ⟨hk,hK,hLaw,hT,hNative⟩ := hFinite p hp
  have hGain : (absoluteGain m p)^2<1 := by
    have h := (spare_observation_bounds hm hm' hp).2.2.1
    change 1/(2*p)≤1-(absoluteGain m p)^2 at h
    have hh : 0<1/(2*p) := by positivity
    linarith only [h,hh]
  have hβ : precisionGain p≠0 := (Real.sqrt_pos.mpr
    (div_pos (by linarith : 0<p) (by linarith : 0<1+p))).ne'
  let g := obs E (raw (k p) (column ζ s p))
  have hMatch : U p=conditionalLog (prior C) (r^2) D j side g (sideTotal j side g) :=
    (V0808GainExactUpperSide.actual ν j f₁ hf₁ hν E hE hI hRead hShift
      (k p) hk hK (column ζ s p) hT hGain hβ hNative (prior C) hr₂ D hD side hSide).1
  have hf := V0808GainFixedLengthSideAnalytic.actual C H hist (step+1) ζ₀ hs hp hr hr₁ E hJ (k p) hk hK D j side hLaw
  rw [hMatch]
  simpa only [hζ] using hf.2

end
end ColdStartV13.V0808GainStarActualLogJets
#assert_standard_axioms ColdStartV13.V0808GainStarActualLogJets.actual
#print axioms ColdStartV13.V0808GainStarActualLogJets.actual
