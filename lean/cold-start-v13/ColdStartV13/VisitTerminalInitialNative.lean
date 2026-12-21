import ColdStartV13.VisitTerminalLocalNative
import ColdStartV13.VisitCoefficientInitialNativePrice
namespace ColdStartV13.VisitTerminalInitialNative
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses ColdStartV13.VisitCoefficientInitialMaterial
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientSourceAddresses
open ColdStartV13.VisitCoefficientInitialBareRows ColdStartV13.VisitInitialMarkedReadWeights
open ColdStartV13.VisitInitialFibreMarkedEnergy ColdStartV13.VisitInitialOutputMarkedEnergy
open ColdStartV13.VisitInitialSupportedOutput ColdStartV13.VisitInitialLagMarkedEnergy
open ColdStartV13.VisitInitialSupportedLag ColdStartV13.VisitCoefficientScheduledMaterial
open ColdStartV13.ForceMixing ColdStartV13.GibbsCurvature ColdStartV13.VisitCoefficients
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientJointFramePrice ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.OuterTableColumns ColdStartV13.VisitCoefficientRetainedRows
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientInitialBareMotion
open ColdStartV13.VisitCoefficientWeightedTable ColdStartV13.VisitCoefficientTableSelection
open ColdStartV13.VisitCoefficientActiveBudget ColdStartV13.VisitCoefficientSliceBudget
open ColdStartV13.VisitTerminalSourceTable
open scoped ENNReal ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

open ColdStartV13.VisitCoefficientFinitePricing ColdStartV13.VisitCoefficientBlockExtraction


open ColdStartV13.VisitCoefficientInitialNativePrice ColdStartV13.VisitTerminalCorrectedRow
open ColdStartV13.VisitTerminalPhysicalBudget ColdStartV13.VisitCoefficientSplitArray
open ColdStartV13.VisitCoefficientFinitePricing ColdStartV13.VisitTerminalResidual
open ColdStartV13.VisitCoefficientInitialMaterial ColdStartV13.VisitCoefficientNativeTwoFields
set_option maxHeartbeats 800000

theorem elem_retained (C:Data d) (t:ℝ) (x:X) (f:VisitInitialLagMarkedEnergy.Field) (k:Fin d) (y:ArraySpace (Total C.p C.H+1) d) :
    elem C t x f k (ins (keep y))=elem C t x f k y := by
  simp only [elem,zslot,read_ins_keep]
theorem score (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X) (ζ : Reduction C.p C.H) {s p : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    let β := gain p
    let a := retained C.p C.H ζ s
    let e := full β a
    let h := tangent β a (bare C.p C.H ζ)
    let _law := (sourceRetainedJoint μ (axis β e) β).fst
    let T := initialT C.p C.H d x
    let P := initialP C.p C.H d
    Controlled μ p e h (fun k z=>bareScore C t x k (ins z)) (retainedRow T P (VisitCoefficientConcreteInitial.matrix C t))
      (scoreCoeff C p*billRows C t u μ x ζ s p) := by

  intro β a e h law T P
  have Hraw:=VisitCoefficientInitialNativePrice.score C ht u μ x ζ hs hp
  let B:=fun k z=>bareScore C t x k (ins z)
  have hBA : (fun k y=>B k (keep y))=bareScore C t x := funext fun k=>funext fun y=>elem_retained C t x _ _ y
  let N:=VisitCoefficientConcreteInitial.matrix C t
  have heq (y:ArraySpace (Total C.p C.H+1) d) :
      (∑k,(VisitTerminalOneCoefficient.material μ β e h (B k) (retainedRow T P N k) y)^2)=
      ∑k,(VisitCoefficientScheduledMaterial.material μ β e h (bareScore C t x) T P N k y)^2 := by
    apply Finset.sum_congr rfl;intro k _
    rw [material_eq μ β e h T (initial_chart C.p C.H x) P (initial_factor (d:=d) C.p C.H) B N k y,hBA]
  change Priced law (fun y=>∑k,(VisitTerminalOneCoefficient.material μ β e h (B k) (retainedRow T P N k) y)^2) _
  rw [show (fun y=>∑k,(VisitTerminalOneCoefficient.material μ β e h (B k) (retainedRow T P N k) y)^2)=_ from funext heq]
  exact Hraw

theorem delta (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X) (ζ : Reduction C.p C.H) {s p : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    let β := gain p
    let a := retained C.p C.H ζ s
    let e := full β a
    let h := tangent β a (bare C.p C.H ζ)
    let _law := (sourceRetainedJoint μ (axis β e) β).fst
    Controlled μ p e h (fun k z=>bareDelta C t x k (ins z)) (fun _=>fun _=>0)
      (3*ENNReal.ofReal ((coeff C)^2*C.a)*billRows C t u μ x ζ s p) := by

  intro β a e h law
  have Hraw:=VisitCoefficientInitialNativePrice.delta C ht u μ x ζ hs hp
  let B:=fun k z=>bareDelta C t x k (ins z)
  have hBA : (fun k y=>B k (keep y))=bareDelta C t x := funext fun k=>funext fun y=>elem_retained C t x _ _ y
  let T : ArraySpace (Total C.p C.H+1) d→Space d := fun _=>0
  let P : ArraySpace (Total C.p C.H+1) d→L[ℝ]Space d := 0
  let N : Space d→Space d→L[ℝ]Space d := fun _=>0
  have hR (k:Fin d) : retainedRow T P N k=fun _=>0 := by
    funext y;simp [retainedRow,Nrow,N,P]
  have heq (y:ArraySpace (Total C.p C.H+1) d) :
      (∑k,(VisitTerminalOneCoefficient.material μ β e h (B k) (fun _=>0) y)^2)=
      ∑k,(VisitCoefficientScheduledMaterial.motion μ β e h (bareDelta C t x) k y)^2 := by
    apply Finset.sum_congr rfl;intro k _
    rw [←hR k,material_eq μ β e h T (fun _=>rfl) P (by simp [P]) B N k y,hBA]
    exact congrArg (fun t:ℝ=>t^2) (VisitCoefficientZeroMatrix.actual μ β e h (bareDelta C t x) T P k y)
  change Priced law (fun y=>∑k,(VisitTerminalOneCoefficient.material μ β e h (B k) (fun _=>0) y)^2) _
  rw [show (fun y=>∑k,(VisitTerminalOneCoefficient.material μ β e h (B k) (fun _=>0) y)^2)=_ from funext heq]
  exact Hraw
end
end ColdStartV13.VisitTerminalInitialNative
#print axioms ColdStartV13.VisitTerminalInitialNative.score
#print axioms ColdStartV13.VisitTerminalInitialNative.delta

