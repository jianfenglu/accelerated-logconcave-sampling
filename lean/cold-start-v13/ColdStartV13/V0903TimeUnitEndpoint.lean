import ColdStartV13.V0903TimeOriginalFamily
import ColdStartV13.V0903TimePhysicalRead
import ColdStartV13.V0903PhysicalNextLaw
import ColdStartV13.V0903ChartUniqueness

namespace ColdStartV13.V0903TimeUnitEndpoint
open MeasureTheory ProbabilityTheory
open VisitArrayConditioning (Space)
open VisitNativeAncestralDensity (State)
open VisitStackAuxiliaryFullLabels (M slot)
open VisitStackAuxiliaryCompactColumn (reduceAt)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open VisitSubarrayCoordinates (spareCompletion)
open VisitTerminalAllNodeTape (N B)
open VisitTerminalFullArrayPack (native pack)
open VisitNativeTraceRead (peek)
open VisitTerminalRealizeInput (draw)
open VisitTerminalAllVisitChart (zeroGain)
open VisitLocalActualRayEnvelope (actualLocalReadout)
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open ScheduledComparisonLaw (phaseLaw)
open VisitOuterArithmetic (sampleLength)
open V0903TimeOriginalFamily (fill)
open V0903TimePhysicalKL (kept)
open V0903PhysicalNextLaw (coeff rootRow)
open KineticSourcePhaseClock (actualShiftedPhase)
open VisitObservedPhaseWhite (momentumObservedLaw)
open ComparisonMomentStep (noisyPhase)
noncomputable section
variable {d:ℕ}
local notation "X" => Space d
local notation "Wn" => VisitStackAuxiliaryFullLabels.size

def unit (p h:ℕ) : Reduction p (h+1):=fun _=>⟨1,by simp⟩

theorem unit_at (p h:ℕ) (j:Fin (VisitActualTraceSlots.physicalCount p h+Wn p h)):
    reduceAt (unit p h) j=1 := by
  unfold reduceAt unit
  split <;> simp

private theorem kept_eq_draw {m:ℕ}(ν:ℝ→Measure (State d (m+1)))
    (α:ℝ→Fin m→ℝ)(j:Fin m)(β s:ℝ) :
    kept ν α j β s=V0903SampledOU.draw ((ν s).prod (stdGaussian X))
      (V0903PhysicalD2.shear (1/2) ∘ VisitTerminalFrozenSide.side (VisitTerminalPaddedFrame.ncol (α s) j))
      (VisitTerminalFrozenSide.slot (VisitTerminalPaddedFrame.act (α s))) β:=rfl

set_option maxHeartbeats 800000 in
/-- Original all-one tagged old law, before or after the physical chart.
No endpoint identification for unrelated reduced-tag columns is asserted. -/
theorem actual (D:Data d) (hist:ℕ→ℝ×ℝ) (step time:ℕ) (β:ℝ) :
    let h:=D.H-1
    let ξ:=Precision.ξ D.A D.k D.κ
    let a:=hist (step+1)
    let s:=sampleLength (1/16) a.1 a.2
    let ζ:=unit D.p h
    let η:=physicalCoeffs ζ
    let i:=rootRow D.p h
    ∀E:B D.p h d≃B D.p h d,
      (∀x,let z:=draw a.1 a.2 (pack D.p h d x)
        (native E x).1=VisitContinuousReadoutGrowth.rootReadout D.frame a.1 a.2 1 z ∧
        (native E x).1=x.1+(1/2:ℝ) • peek (slot none) (native E x) ∧
        ∀w:N D.p h,(peek (slot (some (.inl w))) (native E x),peek (slot (some (.inr w))) (native E x))=
          actualLocalReadout D.frame a.1 a.2 w.val zeroGain z) →
      let P:=phaseLaw D.frame h ξ hist (step+1)
      let μ:=fun t=>(fill P (spareCompletion (η t))).map (native E)
      kept μ η i β s=momentumObservedLaw (noisyPhase (actualShiftedPhase D.frame h ξ hist (step+1))
        (ScheduledComparisonLaw.length a.1 a.2) 0) β (Real.sqrt (1-β^2)) := by
  intro h ξ a s ζ η i E row P μ
  have hh:h≤D.k:=by dsimp only [h,Data.H];omega
  let e := VisitActualMixedGainTape.paddedRows_length D.p (h+1) (Wn D.p h) a.1 a.2
  let α : Fin (VisitReducedInitialRow.paddedRows D.p (h+1) (Wn D.p h) a.1 a.2).length→ℝ :=
    fun j=>reduceAt ζ (j.cast e)
  have hα : α=(fun _=>1) := funext (fun j=>unit_at D.p h (j.cast e))
  have col : η s=coeff D.p h a.1 a.2:=by
    have eq : η s=fun j=>VisitReducedArrayGainGeometry.reduced
        (VisitReducedInitialRow.paddedCoeff D.p (h+1) (Wn D.p h) a.1 a.2) α (j.cast e.symm) :=
      VisitStackAuxiliaryCompactColumn.literal ζ a.1 a.2
    rw [eq,hα]
    funext j
    exact one_mul _
  have src : VisitEdropNativeLawInput.source (h:=h) D.frame ξ hist step time a.1 a.2 =
      fill P (spareCompletion (η s)) := by
    have eq : VisitNativeAncestralDensity.reindex (congrArg (·+1) e)
        (VisitTerminalUnitTaggedDensity.inputLaw D.frame h ξ hist step (h+1) (Wn D.p h)
          time a.1 a.2 (VisitStackAuxiliaryFullLabels.paths D.p h) α)=
        fill P (spareCompletion (η s)) := V0903TimeOriginalFamily.sampled D hist step time a.1 a.2 ζ
    rw [hα] at eq
    exact eq
  have chart := V0903SelectedChart.actual D.frame D.p1 a.1 a.2 (native E) E rfl row
  have μ₀ : μ s=(VisitEdropNativeLawInput.source (h:=h) D.frame ξ hist step time a.1 a.2).map
      (VisitEdropNativeImpulseMap.chartMap D.frame a.1 a.2) := by
    dsimp only [μ];rw [←src,chart]
  rw [kept_eq_draw μ η i β s,μ₀,col]
  exact V0903PhysicalNextLaw.actual (h:=h) D hh ξ hist step time β

end
end ColdStartV13.V0903TimeUnitEndpoint
#assert_standard_axioms ColdStartV13.V0903TimeUnitEndpoint.actual
