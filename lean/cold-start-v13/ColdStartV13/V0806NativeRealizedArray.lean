import ColdStartV13.V0806NativeArrayJoin
import ColdStartV13.V0806OutputScoreOmega
import ColdStartV13.V0806SignedScoreOmega
import ColdStartV13.V0806SignedHistoryFinite

namespace ColdStartV13.V0806NativeRealizedArray
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitAncestralStack ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitController
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackNativeFibreChart
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitLocalReadoutGrowth
open ColdStartV13.VisitStackAuxiliaryFullChronology (fullSlots rows_nodup atNode)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.V0806BookSchedule (clock)
open ColdStartV13.V0806BookOutputRows (rows)
open ColdStartV13.GibbsCurvature ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.GaussianConvolution (smoothedPotential smoothedPotential_contDiff)
open ColdStartV13.VisitStackFullSourceLaw (fitted)
open ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector (rel)
open ColdStartV13.VisitStackAuxiliaryBPActualRootView (rootView)
open ColdStartV13.VisitTerminalActualUpperLaw (pack)
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.GaussianObservationTwo (noiseScale)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.VisitShift (endpoint)
open ColdStartV13.V0806BookScore (factor observedScore)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed wide take measurable_take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitTerminalAllMarkOmega (charge budget)
open ColdStartV13.VisitTerminalNativeTail (Kex)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.VisitCoefficientNativeOmegaTonelli (clipLen clip_eq)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitAmbientGainPDE (raw)
open scoped BigOperators ENNReal ContDiff
noncomputable section

open ColdStartV13.VisitCoefficientLocalPiolaChart (times u01)
open ColdStartV13.VisitFreshLiteralPair (correction)
open ColdStartV13.VisitLocalLagTableEnergy (gain)

theorem physical :
    ∃ Amin : ℕ,∀{d : ℕ} (C : Data d),Amin≤C.A→
    let h := C.H-1
    ∀(height : C.H=h+1) (i j : Clock C.p) (hi : i∈rootIndices C.p)
      (l : List (Clock C.p)) (hl : l.length+1≤h) (term : Bool) (u₀ : Icc (0:ℝ) 1),
    let u := times term u₀
    let w := atNode i hi l (by omega)
    let r := radius C.q i l
    let S := fullSlots i hi (j::l) hl
    let hs := rows_nodup i hi (j::l) hl
    let ρ := r*noiseScale (gain term C.q) 0
    let μ := gibbs (scaledPotential C.U C.a)
    ∃(R : Radii (l.length+1)) (P : Program (Space d) (l.length+1))
      (e : Tape (Space d) (l.length+1)≃Tape (Space d) (l.length+1)),
      let E := fitted S hs e
      (∀a b (z : Input C.p (h+1) d),e (rawTrace a b i z l,actualW w.val z,actualG a b w.val z)=
        (obsTrace C.frame C.p1 a b i z l (Nat.le_of_succ_le hl),actualLocalReadout C.frame a b w.val u z)) ∧
      V0806ScoreSelector.Pinned C h i l u R P e ∧ V0806SignedPathOmega.PathBounds C height E ∧
      V0806SignedChronologicalStack.Geometry C height i j hi l hl R E ∧
      ∀(history : ℕ→ℝ×ℝ) (j step : ℕ),
      let ξ := Precision.ξ C.A C.k C.κ
      let Λ := ScheduledComparisonLaw.phaseLaw C.frame h ξ history j
      let _ : IsProbabilityMeasure Λ := (ScheduledComparisonLaw.phaseLaw_hasMoment C.frame h ξ history j).1
      let ν := HeatTail.heatLaw μ 1
      ∃ k : ℝ→Joint (Space d)→ℝ,
      (∀p,10≤p→ContDiff ℝ 2 (k p) ∧ (∀x,0<k p x) ∧
        (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
          (WithLp.toLp 2)=densityLaw (stdGaussian (Joint (Space d))) (k p)) ∧
      ∀(I : ℝ≥0∞) (ζ : Reduction C.p C.H) (_a _b : ℝ),
      let c := fun s p=>column (height ▸ ζ : Reduction C.p (h+1)) s p
      let N := fun s p=>V0806ObservedNativePath.rawCharge μ R P ρ S hs e Λ (precisionGain p) (c s p) (k p)
      (∀s∈Icc (0:ℝ) (1/16),∀p,10≤p→ observed Λ ζ s p height E=
        densityLaw (vol d (M C.p h)) (obs E (raw (k p) (c s p)))) ∧
      (∫⁻s,∫⁻p,N s (max 10 p) ∂bracketMeasure C.L ∂survivalMeasure d step)≤
        (ENNReal.ofReal (C.q⁻¹^12)*charge C.q)*ENNReal.ofReal C.a*budget C step Λ ν I ∧
      (∀s∈Icc (0:ℝ) (1/16),∀p,10≤p→p≤endPoint C.L+6→
        N s p≤ENNReal.ofReal (C.q⁻¹^579)*(1+Kex Λ ν)) ∧
      V0806ArrayExtras.Combined C height E step Λ ν I ζ k N ((ENNReal.ofReal (C.q⁻¹^12)*charge C.q)) (ENNReal.ofReal (C.q⁻¹^579)) := by
  obtain ⟨A₀,hA⟩ := V0806OutputScoreOmega.actual
  refine ⟨A₀,?_⟩
  intro d C hA₀ h height i j hi l hl term u₀ u w r S hs ρ μ
  obtain ⟨R,P,e,hRead,hPin,hBounds,hGeo,hBranch⟩ := hA C hA₀ height i j hi l hl term u₀
  refine ⟨R,P,e,hRead,hPin,hBounds,hGeo,?_⟩
  intro history j step ξ Λ hΛ ν
  obtain ⟨_,_,_,hE,hI,_⟩ := hBounds
  obtain ⟨hK,k,hk⟩ := V0806NativeArrayJoin.history C h history j
  refine ⟨k,hk,?_⟩
  intro I ζ a b c N
  let : IsProbabilityMeasure μ := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode))
  let : IsProbabilityMeasure ν := HeatEndpoint.isProbabilityMeasure_heatLaw μ 1
  obtain ⟨dens,sharp,rough,whole⟩ := hBranch step Λ ν hK I ζ a b k hk
  obtain ⟨he,hΩ⟩ := V0806ObservedNativePath.on_family step C.L C.p1 height μ R P ρ S hs e
    hE.continuous.measurable hI.continuous.measurable Λ k hk ζ
  refine ⟨dens,hΩ.symm.le.trans sharp,?_,?_⟩
  · intro s hS p hp hTop
    exact (he hS hp).symm.le.trans (rough s hS p hp hTop)
  · exact V0806NativeArrayJoin.transport C height (fitted S hs e) step Λ ν I ζ k _ N _ _ he whole
end
end ColdStartV13.V0806NativeRealizedArray
#assert_standard_axioms ColdStartV13.V0806NativeRealizedArray.physical
#print axioms ColdStartV13.V0806NativeRealizedArray.physical

namespace ColdStartV13.V0806NativeRealizedArray
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitAncestralStack ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitController
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackNativeFibreChart
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitLocalReadoutGrowth
open ColdStartV13.VisitStackAuxiliaryFullChronology (fullSlots rows_nodup atNode)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.V0806BookSchedule (clock)
open ColdStartV13.V0806BookOutputRows (rows)
open ColdStartV13.GibbsCurvature ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.GaussianConvolution (smoothedPotential smoothedPotential_contDiff)
open ColdStartV13.VisitStackFullSourceLaw (fitted)
open ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector (rel)
open ColdStartV13.VisitStackAuxiliaryBPActualRootView (rootView)
open ColdStartV13.VisitTerminalActualUpperLaw (pack)
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.GaussianObservationTwo (noiseScale)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.VisitShift (endpoint)
open ColdStartV13.V0806BookScore (factor observedScore)
open ColdStartV13.VisitStackAuxiliaryBareGridPoint (pairTimes pairG₁ pairG₂ pair_disk)
open ColdStartV13.VisitStackAuxiliaryRefreshRow (zeroTime native_gains)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed wide take measurable_take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitTerminalAllMarkOmega (charge budget)
open ColdStartV13.VisitTerminalNativeTail (Kex)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.VisitCoefficientNativeOmegaTonelli (clipLen clip_eq)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitAmbientGainPDE (raw)
open scoped BigOperators ENNReal ContDiff
noncomputable section

theorem auxiliary :
    ∃ Amin : ℕ,∀{d : ℕ} (C : Data d),Amin≤C.A→
    let h := C.H-1
    ∀(height : C.H=h+1) (i j : Clock C.p) (hi : i∈rootIndices C.p)
      (l : List (Clock C.p)) (hl : l.length+1≤h) (k₀ : Option (Cube C.p)) (u₀ : Icc (0:ℝ) 1),
    let u := pairTimes (zeroTime u₀) k₀
    let w := atNode i hi l (by omega)
    let r := radius C.q i l
    let S := fullSlots i hi (j::l) hl
    let hs := rows_nodup i hi (j::l) hl
    let ρ := r*noiseScale (pairG₁ C.q k₀) (pairG₂ C.q C.L k₀)
    let μ := gibbs (scaledPotential C.U C.a)
    ∃(R : Radii (l.length+1)) (P : Program (Space d) (l.length+1))
      (e : Tape (Space d) (l.length+1)≃Tape (Space d) (l.length+1)),
      let E := fitted S hs e
      (∀a b (z : Input C.p (h+1) d),e (rawTrace a b i z l,actualW w.val z,actualG a b w.val z)=
        (obsTrace C.frame C.p1 a b i z l (Nat.le_of_succ_le hl),actualLocalReadout C.frame a b w.val u z)) ∧
      V0806ScoreSelector.Pinned C h i l u R P e ∧ V0806SignedPathOmega.PathBounds C height E ∧
      V0806SignedChronologicalStack.Geometry C height i j hi l hl R E ∧
      ∀(history : ℕ→ℝ×ℝ) (j step : ℕ),
      let ξ := Precision.ξ C.A C.k C.κ
      let Λ := ScheduledComparisonLaw.phaseLaw C.frame h ξ history j
      let _ : IsProbabilityMeasure Λ := (ScheduledComparisonLaw.phaseLaw_hasMoment C.frame h ξ history j).1
      let ν := HeatTail.heatLaw μ 1
      ∃ k : ℝ→Joint (Space d)→ℝ,
      (∀p,10≤p→ContDiff ℝ 2 (k p) ∧ (∀x,0<k p x) ∧
        (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
          (WithLp.toLp 2)=densityLaw (stdGaussian (Joint (Space d))) (k p)) ∧
      ∀(I : ℝ≥0∞) (ζ : Reduction C.p C.H) (_a _b : ℝ),
      let c := fun s p=>column (height ▸ ζ : Reduction C.p (h+1)) s p
      let N := fun s p=>V0806ObservedNativePath.rawCharge μ R P ρ S hs e Λ (precisionGain p) (c s p) (k p)
      (∀s∈Icc (0:ℝ) (1/16),∀p,10≤p→ observed Λ ζ s p height E=
        densityLaw (vol d (M C.p h)) (obs E (raw (k p) (c s p)))) ∧
      (∫⁻s,∫⁻p,N s (max 10 p) ∂bracketMeasure C.L ∂survivalMeasure d step)≤
        V0806BookSharpCaps.sharp C.q⁻¹*ENNReal.ofReal C.a*budget C step Λ ν I ∧
      (∀s∈Icc (0:ℝ) (1/16),∀p,10≤p→p≤endPoint C.L+6→
        N s p≤V0806BookSharpCaps.rough C.q⁻¹*(1+Kex Λ ν)) ∧
      V0806ArrayExtras.Combined C height E step Λ ν I ζ k N (V0806BookSharpCaps.sharp C.q⁻¹) (V0806BookSharpCaps.rough C.q⁻¹) := by
  obtain ⟨A₀,hA⟩ := V0806SignedScoreOmega.actual
  refine ⟨A₀,?_⟩
  intro d C hA₀ h height i j hi l hl k₀ u₀ u w r S hs ρ μ
  obtain ⟨R,P,e,hRead,hPin,hBounds,hGeo,hBranch⟩ := hA C hA₀ height i j hi l hl k₀ u₀
  refine ⟨R,P,e,hRead,hPin,hBounds,hGeo,?_⟩
  intro history j step ξ Λ hΛ ν
  obtain ⟨_,_,_,hE,hI,_⟩ := hBounds
  obtain ⟨hK,k,hk⟩ := V0806NativeArrayJoin.history C h history j
  refine ⟨k,hk,?_⟩
  intro I ζ a b c N
  let : IsProbabilityMeasure μ := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode))
  let : IsProbabilityMeasure ν := HeatEndpoint.isProbabilityMeasure_heatLaw μ 1
  obtain ⟨dens,sharp,rough,whole⟩ := hBranch step Λ ν hK I ζ a b k hk
  obtain ⟨he,hΩ⟩ := V0806ObservedNativePath.on_family step C.L C.p1 height μ R P ρ S hs e
    hE.continuous.measurable hI.continuous.measurable Λ k hk ζ
  refine ⟨dens,hΩ.symm.le.trans sharp,?_,?_⟩
  · intro s hS p hp hTop
    exact (he hS hp).symm.le.trans (rough s hS p hp hTop)
  · exact V0806NativeArrayJoin.transport C height (fitted S hs e) step Λ ν I ζ k _ N _ _ he whole
end
end ColdStartV13.V0806NativeRealizedArray
#assert_standard_axioms ColdStartV13.V0806NativeRealizedArray.auxiliary
#print axioms ColdStartV13.V0806NativeRealizedArray.auxiliary
