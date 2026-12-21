import ColdStartV13.V0806SeedInput
import ColdStartV13.V0806SignedHistoryFinite
import ColdStartV13.VisitStackAuxiliaryFixedLengthLikelihood
import ColdStartV13.V0806ArrayExtras
import ColdStartV13.V0806ObservedNativePath
namespace ColdStartV13.V0806NativeArrayJoin
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitCoefficientNativeOmegaTonelli (survival_support)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.V0806ArrayExtras (Combined rest)
open scoped ENNReal
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

/-- Replace the score by its own original disintegration. The two extra
terms, the column, chosen chart and measures remain exactly the original ones. -/
theorem transport (C : Data d) (H : C.H=h+1)
    (E : State d (M C.p h)≃State d (M C.p h)) (step : ℕ)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) (I : ℝ≥0∞)
    (ζ : Reduction C.p C.H) (k : ℝ→Joint X→ℝ) (F Q : ℝ→ℝ→ℝ≥0∞) (Sg Rg : ℝ≥0∞)
    (he : ∀{s p : ℝ}, s∈Icc (0:ℝ) (1/16) → 10≤p → F s p=Q s p)
    (hc : Combined C H E step Λ ν I ζ k F Sg Rg) :
    Combined C H E step Λ ν I ζ k Q Sg Rg := by
  intro t ht u T flag v hv G
  obtain ⟨sharp,rough⟩ := hc ht u T flag v hv
  constructor
  · refine le_trans (le_of_eq (lintegral_congr_ae ?_)) sharp
    filter_upwards [survival_support d step] with s hs
    apply lintegral_congr
    intro p
    rw [←he hs (le_max_left (10:ℝ) p)]
  · intro s p hs hp hTop
    rw [←he hs hp]
    exact rough hs hp hTop
open InformationTheory ColdStartV13.VisitObservedPhaseWhite ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitSparePhysical (precisionGain)
/-- For *every* comparison phase, including the actual Gaussian initialization,
choose one original observed likelihood for all reductions. -/
theorem history (C : Data d) (depth : ℕ) (hist : ℕ→ℝ×ℝ) (j : ℕ) :
    let ξ := Precision.ξ C.A C.k C.κ
    let Λ := ScheduledComparisonLaw.phaseLaw C.frame depth ξ hist j
    let ν := HeatTail.heatLaw (GibbsCurvature.gibbs (GibbsCurvature.scaledPotential C.U C.a)) 1
    klDiv Λ (ν.prod (stdGaussian X))≠⊤ ∧
    ∃k : ℝ→Joint X→ℝ,∀p : ℝ,10≤p → ContDiff ℝ 2 (k p) ∧ (∀x,0<k p x) ∧
      (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
        (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) (k p) := by
  cases j with
  | zero =>
    obtain ⟨hK,hk⟩ := V0806SeedInput.actual C depth hist
    exact ⟨hK,fun _ _=>1,fun p hp=>⟨contDiff_const,fun _=>zero_lt_one,hk p hp⟩⟩
  | succ j =>
    have hξ : 0<Precision.ξ C.A C.k C.κ :=
      (VisitPostChartClockRank.parameters C.hA (zero_le_one.trans C.hk) C.hku).2.1
    exact ⟨V0806SignedHistoryFinite.actual C depth hξ hist j,
      VisitStackAuxiliaryFixedLengthLikelihood.actual C.frame depth hξ hist j⟩
end
end ColdStartV13.V0806NativeArrayJoin
#assert_standard_axioms ColdStartV13.V0806NativeArrayJoin.transport
#print axioms ColdStartV13.V0806NativeArrayJoin.transport

#assert_standard_axioms ColdStartV13.V0806NativeArrayJoin.history
