import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarCanonicalUniform
import ColdStartV13.V0808GainStarUnitSlice
import ColdStartV13.V0808GainSideAnalytic

/-! Actual unit-density version uniqueness and uniform original side
window. No unit ratio, marginal jet, or uniform precision bound is
assumed from a replacement source. -/
namespace ColdStartV13.V0808GainStarOriginalWindowAnalytic
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open VisitNativeTraceRead (peek atom)
open VisitStackAuxiliaryFullLabels (M size)
open VisitActualTraceSlots (physicalCount)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs physical_mass)
open VisitCoefficientPhysicalPath (mass retained_mass)
open VisitMomentumRegression (absoluteGain)
open VisitPositionMixedScore (momScore)
open V0808GainEndpointStarMaterial (StarMaterial)
open V0808GainNativeSplitOrigin (unitRaw)
open V0808GainConditionalHaar.CanonicalFibre (canonicalSpare)
open V0808GainConditionalHaar.NativeConditional (sideTotal)
open V0808GainUpperSideThinRelativeDensity (positionOffset)
open V0808GainUpperSideThinLog (sidePotential)
open V0808PaidGainHessian (prior)
open VisitRetainedLikelihoodBridge (relativeJointLog)
open VisitFiniteGaussianProjection (TameRatio)
open VisitTerminalSignedNativeNumerator (Relative)
open ScheduledComparisonLaw (phaseLaw)
open RelativeDeBruijn (densityLaw)
open ComparisonPhysicalDraws (readBlock)
open scoped ContDiff ENNReal BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "Y" => X×X
local notation "S" C:max => State d (M (Data.p C) h)
local notation "A" C:max => ArraySpace (M (Data.p C) h) d

/-- Derive all unit ratios on the very same f₁ used by the canonical
split. The argument called f₁ comes with its actual unit-density
identity, and no derivative property stronger than the already proved
tame density. -/
theorem selected (C : Data d) (H : C.H=h+1) (E : S C≃S C)
    (c : Fin (M C.p h)→ℝ) (hStar : StarMaterial C H E c)
    {ξ : ℝ} (hξ : 0<ξ) (hist : ℕ→ℝ×ℝ) (jstep : ℕ)
    (ζ : Reduction C.p (h+1)) {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16))
    (f₁ : S C→ℝ) (hf₁ : TameRatio f₁ 1) :
    let η := physicalCoeffs ζ s
    let Λ := phaseLaw C.frame h ξ hist (jstep+1)
    (unitRaw (Λ.map Prod.swap) η).map E=densityLaw (vol d (M C.p h)) f₁ →
      ContDiff ℝ ω f₁ ∧ Relative f₁ f₁ := by
  intro η Λ hLaw
  have hm : ∑i,(η i)^2≤1 := by
    change mass (physicalCoeffs ζ s)≤1
    rw [physical_mass]
    exact (retained_mass C.p1 ζ s).trans
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.1 hs.2 2) (by norm_num : 0≤(2:ℝ))).trans (by norm_num))
  obtain ⟨g,hg,hG,hGc,_,hRat,_⟩ := V0808GainStarUnitJets.unit C.frame h hξ hist jstep η hm E
    (V0808GainStarUnitJets.chart_jets C H E c hStar)
  have hP (y : S C) : 0<f₁ y := by
    obtain ⟨_,_,B,_,b,_,_,hB,_,_,_,_,hTail,_⟩ := hf₁
    exact (mul_pos hB (Real.exp_pos _)).trans_le (hTail y)
  let : (vol d (M C.p h)).IsAddHaarMeasure := by unfold vol; infer_instance
  have hEq := V0806InitialAllDensityJets.unique_density (vol d (M C.p h)) f₁ g
    hf₁.1.continuous hGc.continuous (fun z=>(hP z).le) (fun z=>(hG z).le) (hLaw.symm.trans hg)
  rw [hEq]
  refine ⟨hGc,?_⟩
  intro n
  obtain ⟨D,hD,hNum⟩ := hRat n
  exact ⟨D,zero_le_one.trans hD,(n+1)*n,hNum⟩

/-- The precise original canonical log used by both physical Regular
frames therefore has the desired uniform momentum jets. -/
theorem momentum (C : Data d) (H : C.H=h+1) (E : S C≃S C)
    (c : Fin (M C.p h)→ℝ) (hStar : StarMaterial C H E c)
    {ξ : ℝ} (hξ : 0<ξ) (hist : ℕ→ℝ×ℝ) (jstep : ℕ)
    (ζ : Reduction C.p (h+1)) {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16))
    (f₁ : S C→ℝ) (hf₁ : TameRatio f₁ 1)
    (side : A C) (j : Fin (M C.p h)) (hSide : readBlock j side=0)
    (D : A C→L[ℝ]X) {r : ℝ} (hr : 0<r) (hr₁ : r≤1)
    {a v : ℝ} (ha : 10≤a) (hav : a≤v) :
    let η := physicalCoeffs ζ s
    let m := ∑i,(η i)^2
    let Λ := phaseLaw C.frame h ξ hist (jstep+1)
    let κ := (canonicalSpare j f₁).comap (fun x : X=>(x,side)) (measurable_id.prodMk measurable_const)
    let J := sidePotential (prior C) (r^2) D side
    let U := fun p=>Function.uncurry
      (relativeJointLog κ (positionOffset j side f₁ (sideTotal j side f₁) J) (absoluteGain m p))
    (unitRaw (Λ.map Prod.swap) η).map E=densityLaw (vol d (M C.p h)) f₁ →
    ∃k : ℕ,∃P≥1,∀q∈Icc a v,ContDiff ℝ 3 (momScore (U q)) ∧
      ∀i≤3,∀z:Y,‖iteratedFDeriv ℝ i (momScore (U q)) z‖≤P*(1+‖z‖)^k := by
  intro η m Λ κ J U hLaw
  obtain ⟨hF,hRel⟩ := selected C H E c hStar hξ hist jstep ζ hs f₁ hf₁ hLaw
  obtain ⟨hSlice,hSC,hSR⟩ := V0808GainStarUnitSlice.Gaussian_input j side hSide f₁ hF hf₁ hRel
  have hm : 0≤m := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hm' : m≤1/128 := by
    change mass (physicalCoeffs ζ s)≤_
    rw [physical_mass]
    exact (retained_mass C.p1 ζ s).trans
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.1 hs.2 2) (by norm_num : 0≤(2:ℝ))).trans (by norm_num))
  obtain ⟨_,B,L,b,e,_,hB,hL,hb,he,_,hTop,hLow,_⟩ := hf₁
  have hP (z : S C) : 0<f₁ z := (mul_pos hL (Real.exp_pos _)).trans_le (hLow z)
  have hJ : ContDiff ℝ 1 J := (V0808GainSideAnalytic.reference C hr hr₁ D side).1.of_le (by norm_num)
  exact V0808GainStarCanonicalUniform.momentum j side f₁ hF.continuous hP hB hb hTop J hJ
    hm hm' ha hav hSlice hSC hSR

end
end ColdStartV13.V0808GainStarOriginalWindowAnalytic
#assert_standard_axioms ColdStartV13.V0808GainStarOriginalWindowAnalytic.selected
#assert_standard_axioms ColdStartV13.V0808GainStarOriginalWindowAnalytic.momentum
#print axioms ColdStartV13.V0808GainStarOriginalWindowAnalytic.momentum
