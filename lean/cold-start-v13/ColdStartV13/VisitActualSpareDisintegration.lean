import ColdStartV13.VisitActualRetainedSource
import ColdStartV13.VisitSourceSpareScoreProjection
namespace ColdStartV13.VisitActualSpareDisintegration
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitActualRetainedSource ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitActualPositionSourceLaw
open ColdStartV13.VisitController ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitPhysicalSourceKernels ColdStartV13.VisitSourceSpareScoreProjection
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree ColdStartV13.VisitSparePrecisionSpeed
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitMomentumClock ColdStartV13.OUIntegratedMark
open ColdStartV13.VisitReducedInitialRow
noncomputable section
set_option maxHeartbeats 1200000

/-- For the single literal mixed tape, the retained row and its conditional
latent law can be fixed before varying precision. Refresh Gaussian appears
once and only once. The chart here is the literal observed chart, not an
arbitrary coupling of two precision marginals. -/
theorem actual {grid rows d : ℕ} {q L : ℝ} (F : Frame rows q L (Space d)) (depth : ℕ) (ξ : ℝ)
    (history : ℕ→ℝ×ℝ) (jstep H nw time : ℕ) (hg : 1≤grid) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge grid))
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀ i,0≤ζ i) (hζ₁ : ∀ i,ζ i≤1)
    (C : State d ((paddedRows grid H nw g₁ g₂).length+1)≃State d ((paddedRows grid H nw g₁ g₂).length+1))
    (hC : Continuous C) (hI : Continuous C.symm)
    (hs : ∀ x,peek (Fin.last _) (C x)=peek (Fin.last _) x)
    (ht : ∀ x u,C (x+atom (Fin.last _) u)=C x+atom (Fin.last _) u) :
    let n := (paddedRows grid H nw g₁ g₂).length
    let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
    let c := ∑i,(η i)^2
    let m := contraction η ∘ C.symm
    ∃ ν : Measure (State d (n+1)), ∃ K : Kernel (State d (n+1)) (Space d),
      IsProbabilityMeasure ν ∧ IsMarkovKernel K ∧
      (∀ {p : ℝ}, 10≤p →
        ((rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p).map C).map (split (Fin.last n)) =
          ν ⊗ₘ sourceSpareKernel K (fun _=>c) m p) ∧
      ∀ {p v : ℝ}, 10≤p → p<v → ∀ R (y u : Space d),
        let P := sourceSparePrior K (fun _=>c) m R
        spareCovector P c p y u =
          ouMark (sourceSpareKernel K (fun _=>c) m v R) (fun w=>spareCovector P c v w u)
            (ouPrecisionClock c v p) y := by
  intro n η c m
  let ρ := (phaseLaw F depth ξ history (jstep+1)).map (Prod.swap : Space d×Space d→Space d×Space d)
  let B := taggedArray (d:=d) (actualMixedTags H time g₁ g₂ paths)
  have hB : Measurable B := taggedArray_measurable (d:=d) _
  have hη : ∑i,(η i)^2≤1/128 :=
    (reduced_mass _ ζ hζ₀ hζ₁).trans (paddedCoeff_mass grid H nw hg g₁ g₂)
  have hc₀ : 0≤c := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  let : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  let M := lawSource B η C ρ (baseMeasure d)
  let : IsProbabilityMeasure M := lawSource_prob B hB η C hC ρ (baseMeasure d)
  refine ⟨M.fst,M.condKernel,inferInstance,inferInstance,?_,?_⟩
  · intro p hp
    exact joint B hB η hη C hC hI hs ht ρ (baseMeasure d) hp
  · exact fun hp hpv R y u => actual_spare_kernel_relative_projection M.condKernel measurable_const
      ((contraction η).continuous.measurable.comp hI.measurable) hp hpv R hc₀ hη y u
end
end ColdStartV13.VisitActualSpareDisintegration
#print axioms ColdStartV13.VisitActualSpareDisintegration.actual
