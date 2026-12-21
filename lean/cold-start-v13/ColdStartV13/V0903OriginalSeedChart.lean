import ColdStartV13.V0903OriginalSeedZero
import ColdStartV13.VisitStackAuxiliaryColumnIdentity
import ColdStartV13.VisitCoefficientPhysicalPath
import ColdStartV13.VisitTerminalFullArrayPack
import ColdStartV13.ClockScheduledRetainedColumn
import ColdStartV13.StandardAxiomAudit

namespace ColdStartV13.V0903OriginalSeedChart
open MeasureTheory ProbabilityTheory Real Set
open VisitArrayConditioning (Space)
open ClockScheduledRetainedColumn (Reduction)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open VisitTerminalFullArrayPack (native)
open VisitTerminalAllNodeTape (B)
open VisitSubarrayCoordinates (spareCompletion)
open VisitStackAuxiliaryFullLabels (M)
open VisitNativeAncestralDensity (State vol)
open VisitAmbientGainPDE (raw)
open VisitChartContinuity (obs)
open V0903TimeOriginalFamily (fill)
open RelativeDeBruijn (densityLaw)
open VisitTerminalOriginalPhaseVectors (momentum)
open VisitTerminalPaddedFrame (ldir)
open scoped ENNReal
noncomputable section

/-- The genuine literal physical coefficients (including the all-one unit arm)
on the very same native full-tree chart. In particular no native seed PDE
or substitute density is needed to initialize the upper signed pairing. -/
theorem actual {d p h:ℕ}(hp:1≤p)(E:B p h d≃B p h d)(de:ContDiff ℝ 3 E)(di:ContDiff ℝ 3 E.symm)
    (ζ:Reduction p (h+1)) {s:ℝ}(hs:s∈Icc 0 (1/16:ℝ)) :
    let η:=physicalCoeffs ζ s
    let μ:=(fill (PhysicalLengthReplay.seedLaw d) (spareCompletion η)).map (native E)
    let k:VisitJointPhaseWhite.Joint (Space d)→ℝ:=fun _=>1
    let f:=obs (native E) (raw k (spareCompletion η))
    μ=densityLaw (vol d (M p h)) f ∧ momentum f (ldir η)=0 :=by
  intro η μ k f
  obtain ⟨dc,dc',_,fix_spare,move_spare⟩:=VisitTerminalFullArrayPack.actual E de di
  have sq:= (VisitStackAuxiliaryColumnIdentity.physical_mass ζ s).trans_le
    (VisitCoefficientPhysicalPath.retained_mass hp ζ s)
  have hm:(∑i,(η i)^2)≤1/128:=sq.trans (by
    have hsq: s^2≤(1/16:ℝ)^2:=sq_le_sq₀ hs.1 (by norm_num) |>.2 hs.2
    linarith only [hsq])
  exact V0903OriginalSeedZero.full_row (native E) dc dc' fix_spare move_spare η hm

end
end ColdStartV13.V0903OriginalSeedChart
#assert_standard_axioms ColdStartV13.V0903OriginalSeedChart.actual
#print axioms ColdStartV13.V0903OriginalSeedChart.actual
