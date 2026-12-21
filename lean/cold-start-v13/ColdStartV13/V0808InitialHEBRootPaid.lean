import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialHEBReadEquality

/-! Pay the original actual hEB Frame point on the original root
source with no read-law premise. Only the native physical U and
weighted Hessian read identities are supplied by the caller. -/
namespace ColdStartV13.V0808InitialHEBRootPaid
open Set Filter MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal NNReal Gradient
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitNativeAncestralDensity (State rawLaw)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.VisitSparePhysical (observedColumn precisionGain)
open ColdStartV13.VisitReducedInitialRow (paddedRows paddedCoeff)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitController (Edge)
open ColdStartV13.ComparisonTableTree (Frame)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.RandomLengthDisintegration (pastLengths)
open ColdStartV13.KineticCanonicalFisherHistory (canonicalFisher)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.V0808InitialRawPhase (rawRead rawRead_meas)
open ColdStartV13.V0808ZeroClockProduct (momentum)
open ColdStartV13.V0808InitialRawMomentumBudget (continuous_momentum)
open ColdStartV13.V0808InitialSourceScoreMatch (score)
open ColdStartV13.VisitRetainedArrayBayes (sourceRetainedJoint)
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.VisitCoefficientPhysicalPath (full retained)
open ColdStartV13.VisitCoefficientReadJets (z normalizedRead)
open ColdStartV13.ClockScheduledRetainedColumn (Total Reduction)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open ColdStartV13.V0808InitialHEBRootProduct (rootOnly zeroLocal pricedRead)
noncomputable section
variable {d grid rows : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "Q" => (Space d×(Space d×Space d))

theorem actual (F : Frame rows q L X) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ) (hist : ℕ→ℝ×ℝ)
    (step H nw time : ℕ) (hg : 1≤grid) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge grid)) (hpaths : Function.Injective paths)
    {p : ℝ} (hp : 10≤p) (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k)
    (hkP : ∀y,0<k y) (V : X→ℝ) {K : NNReal} (hV : LipschitzWith K (gradient V)) :
    let Λ := phaseLaw F depth ξ hist (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ hist (step+1)).1
    let β := precisionGain p
    let ρ := momentumObservedLaw Λ β (√(1-β^2))
    let n := (paddedRows grid H nw g₁ g₂).length
    let ζ : Fin n→ℝ := rootOnly
    let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
    let b := observedColumn (spareCompletion η) (Fin.last n) β
    ρ.map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k →
    ∀ (E : State d (n+1)≃State d (n+1)), Continuous E → Continuous E.symm →
      let Γ := (rawLaw F depth ξ hist step H nw time g₁ g₂ paths ζ p).map E
      let u := score k V ∘ (rawRead b ∘ E.symm)
      let I := ENNReal.ofReal (canonicalFisher F depth ξ V (step+1) (pastLengths (step+1) hist))
      let s := sampleLength (1/16) g₁ g₂
      let Z := momentum k β ∘ (rawRead b ∘ E.symm)
      ∀ (U W : State d (n+1)→X) (lag : Q→X) (weighted : Q→ℝ≥0∞),
        Measurable lag → Measurable weighted →
        let R := fun y : State d (n+1)=>((E.symm y).1,(readBlock 0 (E.symm y).2,Z y))
        (∀ᵐ y ∂Γ,U y=u y+lag (R y)) →
        (∀ᵐ y ∂Γ,ENNReal.ofReal (‖W y‖^2)≤weighted (R y)) →
        MemLp u 2 Γ ∧
        (∫⁻ y,ENNReal.ofReal (‖U y‖^2+‖W y‖^2) ∂Γ)≤
          2*I+(2*pricedRead (grid:=grid) H Λ s p (fun r=>ENNReal.ofReal (‖lag r‖^2))+
            pricedRead (grid:=grid) H Λ s p weighted) := by
  intro Λ β ρ n ζ η b hK E hE hi Γ u I s Z U W lag weighted mLag mW R hU hW
  have hRead := V0808InitialHEBReadEquality.actual F depth hξ hist step H nw time hg
    g₁ g₂ paths hpaths hp k hk hkP hK E hE hi
  exact V0808InitialHEBRootProduct.actual F depth ξ hist step H nw time hg
    g₁ g₂ paths hpaths hp k hk hkP V hV hK E hE hi U W lag weighted mLag mW hRead hU hW

end
end ColdStartV13.V0808InitialHEBRootPaid

#assert_standard_axioms ColdStartV13.V0808InitialHEBRootPaid.actual
#print axioms ColdStartV13.V0808InitialHEBRootPaid.actual
