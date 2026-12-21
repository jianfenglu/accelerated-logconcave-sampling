import ColdStartV13.VisitInitialActualForceAffine
import ColdStartV13.VisitInitialSourceCoefficients
import ColdStartV13.VisitInitialCotangentJets
import ColdStartV13.VisitTestedScorePrice
import ColdStartV13.VisitInitialActualPairScoreRejoin
import ColdStartV13.VisitObservedPairIntegrable

namespace ColdStartV13.VisitInitialActualRawMarkPrice
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitInitialRawMarkDerivative
open ColdStartV13.VisitActualNativeMomentumEnergy ColdStartV13.VisitInitialCotangentJets
open ColdStartV13.VisitInitialSourceCoefficients ColdStartV13.VisitInitialReferencePDE
open ColdStartV13.VisitPricedObservedScore ColdStartV13.VisitTestedScorePrice
open ColdStartV13.VisitJetPolyPrice ColdStartV13.VisitRawLogPrice ColdStartV13.VisitDensityRatioCalculus
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitOuterArithmetic
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.RelativeDeBruijn
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
noncomputable section
variable {d grid H nw : ℕ}
local notation "X" => Space d

/-- Qualitative Jet of the exact finite-p raw mark and its original
zero-clock position score. The supplied f is the already certified
true ambient RatioTwo density and k was the same normalized read;
no hypothesis on either score's separate growth is introduced. -/
theorem actual (g₁ g₂ : ℝ) (hg : 1≤grid)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1) {p : ℝ} (hp : 10≤p)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hK : ∀y,0<k y)
    (P : Measure X) [IsProbabilityMeasure P] :
    let n := (paddedRows grid H nw g₁ g₂).length
    let R := lift (d:=d) (basis (0:Fin (n+1)))
    let b := observedColumn (spareCompletion (reduced (paddedCoeff grid H nw g₁ g₂) ζ))
      (Fin.last n) (precisionGain p)
    ∀ f : State d (n+1)→ℝ,RatioTwo f →
      densityLaw (vol d (n+1)) f=densityLaw (vol d (n+1)) (raw k b) →
      Jet (rawZ k p b) ∧ Jet (fun y=>fderiv ℝ (Real.log ∘ raw k b) y-
        fderiv ℝ (Real.log ∘ rdens P R 0) y) := by
  intro n R b f hf hLaw
  let m := vol d (n+1)
  let : m.IsAddHaarMeasure := by dsimp [m,vol];infer_instance
  have hraw := raw_jets k hk hK b
  have he := density_unique m f (raw k b) hf.smooth.continuous hraw.1.continuous
    (fun y=>(hf.pos y).le) (fun y=>(hraw.2 y).le) hLaw
  have hJ : Jet (fderiv ℝ (Real.log ∘ raw k b)) := by
    rw [←he]
    exact ratio_jet hf
  have hb : 0<b (Fin.last n) := spare_native_positive grid H nw hg g₁ g₂ hp ζ hζ₀ hζ₁
  have hq : RatioTwo (rdens P R 0) :=
    reference_ratio P (show 0<1-(0:ℝ)^2 by norm_num) ((0:ℝ) • R.adjoint)
  exact ⟨raw_mark_jet k hk hK (precisionGain_bounds hp).1 b (Fin.last n) hb.ne' hJ,
    jet_sub hJ (ratio_jet hq)⟩

#print axioms actual
end
end ColdStartV13.VisitInitialActualRawMarkPrice

namespace ColdStartV13.VisitInitialRawPairIntegrable
open Set Finset MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.GaussianSobolev (basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitChartContinuity ColdStartV13.VisitFullArrayChart
open ColdStartV13.VisitInitialReferencePDE ColdStartV13.VisitObservedPairIntegrable
open ColdStartV13.VisitStackPriceCalculus ColdStartV13.VisitStackThirdCalculus
open ColdStartV13.VisitDensityRatioCalculus ColdStartV13.VisitTestedScorePrice
open ColdStartV13.VisitPricedObservedScore ColdStartV13.VisitRawLogPrice ColdStartV13.VisitNativeObservedMoment
open ColdStartV13.VisitFiniteSparePair ColdStartV13.VisitNativePairAdjoints ColdStartV13.VisitJetPolyPrice
open ColdStartV13.VisitTranslatedPolyIntegral ColdStartV13.ExponentialSquareMoment ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitInitialPositionCotangent ColdStartV13.VisitInitialRawMarkDerivative
open ColdStartV13.VisitAmbientGainPDE (raw)
noncomputable section

variable {d n : ℕ}
local notation "X" => Space d
local notation "E" => State d (n+1)

/-- Moment integrability of the exact native zero-time paired score,
using its two independently certified raw Jets. -/
theorem baseline (μ : Measure E) [IsFiniteMeasure μ] (hm : HasMoment μ)
    (z : E→X) (hz : Jet z) (G : E→E→L[ℝ]ℝ) (hG : Jet G) :
    Integrable (fun y=>∑ i : Fin d,(z y) i*G y (basisDir i,0)) μ := by
  apply integrable_finsetSum
  intro i _
  let proj : X→L[ℝ]ℝ := EuclideanSpace.proj i
  let atDir : (E→L[ℝ]ℝ)→L[ℝ]ℝ := ContinuousLinearMap.apply ℝ ℝ (Xdir n i)
  have ht := hz.linear_after proj
  have hu := hG.linear_after atDir
  exact poly_int hm ((grows_real ht.val).mul (grows_real hu.val))
    (ht.smooth.continuous.mul hu.smooth.continuous)

/-- True moving observed score pair pulled onto its actual raw
input. Only the exact same named nonzero spare score is used,
so the old raw mark remains fixed over all physical time. -/
theorem actual (P : Measure X) [IsProbabilityMeasure P] (R : X→L[ℝ]ArraySpace (n+1) d)
    (t : ℝ) (ht : 0<1-t^2) (C : E≃E) (hC : PricedThird ⇑C) (hi : Priced ⇑C.symm)
    (hI : ContDiff ℝ 3 C.symm) (f : E→ℝ) (hf : RatioTwo f) (hm : HasMoment (densityLaw (vol d (n+1)) f))
    (k : Joint X→ℝ) (b : Fin (n+1)→ℝ) (p α : ℝ)
    (hScore :
      let L := fun y=>Real.log (obs C f y)-Real.log (rdens P R t y)
      ∀ y,Z L α (C y)=rawZ k p b y) :
    let L := fun y=>Real.log (obs C f y)-Real.log (rdens P R t y)
    let μ := densityLaw (vol d (n+1)) f
    Integrable (fun y=>∑i : Fin d,(rawZ k p b y) i*(VisitFiniteSparePair.U L (C y)) i) μ ∧
      (∫ y,inner ℝ (VisitFiniteSparePair.U L y) (Z L α y) ∂μ.map C)=
        ∫ y,inner ℝ (rawZ k p b y) (VisitFiniteSparePair.U L (C y)) ∂μ := by
  intro L
  let m := vol d (n+1)
  intro μ
  let : m.IsAddHaarMeasure := by dsimp [m,vol];infer_instance
  have hq := reference_ratio P ht (t • R.adjoint)
  have hObs := positive_C2_density_of_chart m C hC.smooth hI f hf.smooth hf.pos
  have hL : (fun y=>Real.log (obs C f y/rdens P R t y))=L :=
    funext (fun y=>Real.log_div (hObs.2.2 y).ne' (hq.pos y).ne')
  have hI₁ (i : Fin d) : Integrable (fun y=>dir L (Xdir n i) y*dir L (α • Sdir n i) y)
      (μ.map C) := by
    have h := score_pair m C hC hi hI f (rdens P R t) hf hq hm (Xdir n i) (α • Sdir n i)
    dsimp only at h
    rw [hL] at h
    exact h
  have hSum := integrable_finsetSum Finset.univ (fun i _=>hI₁ i)
  have hI₂ : Integrable (fun y=>∑i : Fin d,dir L (Xdir n i) (C y)*dir L (α • Sdir n i) (C y)) μ :=
    (integrable_map_measure hSum.aestronglyMeasurable hC.smooth.continuous.measurable.aemeasurable).mp hSum
  constructor
  · refine hI₂.congr (ae_of_all _ (fun y=>?_))
    apply Finset.sum_congr rfl
    intro i _
    have hZ : dir L (α • Sdir n i) (C y)=(rawZ k p b y) i :=
      congrArg (fun x : X=>x i) (hScore y)
    change dir L (Xdir n i) (C y)*dir L (α • Sdir n i) (C y)=
      (rawZ k p b y) i*dir L (Xdir n i) (C y)
    rw [hZ]
    exact mul_comm _ _
  · have hObsI : Integrable (fun y=>inner ℝ (VisitFiniteSparePair.U L y) (Z L α y)) (μ.map C) := by
      simpa only [pairing] using hSum
    rw [integral_map hC.smooth.continuous.measurable.aemeasurable hObsI.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with y
    rw [hScore y]
    exact real_inner_comm _ _

#print axioms baseline
#print axioms actual
end
end ColdStartV13.VisitInitialRawPairIntegrable
