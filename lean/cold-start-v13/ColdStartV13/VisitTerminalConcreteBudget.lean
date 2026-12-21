import ColdStartV13.VisitCoefficientMaterialBill
import ColdStartV13.VisitTerminalCorrectedRow
namespace ColdStartV13.VisitTerminalConcreteBudget
open ColdStartV13.VisitTerminalCorrectedRow ColdStartV13.VisitCoefficientSplitArray
open ColdStartV13.VisitTerminalPhysicalBudget
open Finset Set MeasureTheory Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitProjectionWeights
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitCoefficientSourceAddresses ColdStartV13.VisitCoefficientQuietDirections
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientCanonicalSkew
open ColdStartV13.VisitCoefficientConcreteMatrices ColdStartV13.VisitCoefficientFreshAxisPrice
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientJointFramePrice ColdStartV13.VisitCoefficientBlockExtraction
open ColdStartV13.ClockPhysicalAxisIntegralPrice ColdStartV13.VisitTerminalSourceTable
open ColdStartV13.ClockActualAxisWeightedWitness ColdStartV13.VisitCoefficientNativeSpeeds
open ColdStartV13.VisitShift ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.OuterTableColumns
open ColdStartV13.VisitCoefficientConcreteInitial ColdStartV13.VisitCoefficientInitialMaterial
open ColdStartV13.VisitCoefficientSliceBudget ColdStartV13.ClockActualHistoryMeanPrice
open ColdStartV13.VisitCoefficientScheduledMaterial ColdStartV13.VisitCoefficientNativeLawCost
open ColdStartV13.VisitCoefficientMaterialLaw ColdStartV13.VisitCoefficientNativeChartData
open ColdStartV13.VisitCoefficientScoreMotion
open ColdStartV13.VisitCoefficientFinitePricing ColdStartV13.VisitCoefficientLocalMatrixMaterial
open ColdStartV13.VisitScoreBlockCoordinates ColdStartV13.VisitScheduledPhysicalScore
open ColdStartV13.VisitCoefficientOrbitMatrix ColdStartV13.ClockActualFittedWeightedBanks
open ColdStartV13.VisitLocalAugmentedClockRows ColdStartV13.VisitInverseScoreBanks
open ColdStartV13.VisitScheduledInverseScore ColdStartV13.VisitCoefficientActiveBudget
open ColdStartV13.VisitCoefficientNativeTwoFields
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "N" => Fin (Module.finrank ℝ X)

theorem score_native (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice) (μ : Measure X) [IsProbabilityMeasure μ]
    (x : X) (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (θ : Icc (0:ℝ) 1)
    {s p : ℝ} (hs : s∈Ioc (0:ℝ) (1/16)) (hp : 10≤p) (terminal : Bool) :
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let j := nodeSlot C i a
    let T := chart C.frame r x i.val l j
    let β := gain p
    let e := full β (localRetained ζ j s θ)
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    let h := tangent β (localRetained ζ j s θ) (localDirection ζ j s)
    let P := localP (d:=d) j
    let F := fittedCorrection terminal C.frame hr.1 hr.2 0 (u i a)
    let N₀ := physicalN none r F
    let ζ' := atReduction ζ j θ
    ∀ (B : Option Bool×Fin d→C.Y→ℝ), (∀ k,ContDiff ℝ 1 (B k)) →
      let bare := ∫⁻ y,ENNReal.ofReal (∑ k,(VisitCoefficientScheduledMaterial.motion μ β e h (fun z y=>B z (keep y)) k y)^2) ∂law
      let rows := ∑ k,rowCost C t u μ x ζ' s p (grid C i a k)
      Controlled μ p e h B (retainedRow T P N₀)
        (3*(bare+ENNReal.ofReal (VisitCoefficientScaledPricing.scale (12*priceC C.q) C.a p (2*s))*rows)) := by
  intro l r hr j T β e law h P F N₀ ζ' B hB bare rows
  let A := fun i (y : ArraySpace (Total C.p C.H+1) d)=>B i (keep y)
  have hA i : ContDiff ℝ 1 (A i) := (hB i).comp keep.contDiff
  have hraw := VisitCoefficientMaterialBill.score C ht u μ x i a ζ θ hs hp terminal A hA
  have heq (y : ArraySpace (Total C.p C.H+1) d) :
      (∑k,(VisitTerminalOneCoefficient.material μ β e h (B k) (retainedRow T P N₀ k) y)^2)=
      ∑k,(VisitCoefficientScheduledMaterial.material μ β e h A T P N₀ k y)^2 := by
    apply Finset.sum_congr rfl;intro k _
    rw [material_eq μ β e h T (local_chart C r x i.val l j) P (local_factor (d:=d) j) B N₀ k y]
  change Priced law (fun y=>∑k,(VisitTerminalOneCoefficient.material μ β e h (B k) (retainedRow T P N₀ k) y)^2) _
  rw [show (fun y=>∑k,(VisitTerminalOneCoefficient.material μ β e h (B k) (retainedRow T P N₀ k) y)^2)=_ from funext heq]
  exact hraw

theorem skew_native (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice) (μ : Measure X) [IsProbabilityMeasure μ]
    (x : X) (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (θ : Icc (0:ℝ) 1)
    {s p : ℝ} (hs : s∈Ioc (0:ℝ) (1/16)) (hp : 10≤p) (terminal : Bool) :
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let j := nodeSlot C i a
    let T := chart C.frame r x i.val l j
    let β := gain p
    let e := full β (localRetained ζ j s θ)
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    let h := tangent β (localRetained ζ j s θ) (localDirection ζ j s)
    let P := localP (d:=d) j
    let F := fittedCorrection terminal C.frame hr.1 hr.2 0 (u i a)
    let S := flow C hr.1 hr.2
    let A := fun v=>S v (endpoint (C.q^2))
    let N₀ := corrected (1/2) F (nativeSkew A r)
    let ζ' := atReduction ζ j θ
    ∀ (B : Option Bool×Fin d→C.Y→ℝ), (∀ k,ContDiff ℝ 1 (B k)) →
      let bare := ∫⁻ y,ENNReal.ofReal (∑ k,(VisitCoefficientScheduledMaterial.motion μ β e h (fun z y=>B z (keep y)) k y)^2) ∂law
      let rows := ∑ k,rowCost C t u μ x ζ' s p (grid C i a k)
      Controlled μ p e h B (retainedRow T P N₀)
        (3*(bare+ENNReal.ofReal (VisitCoefficientScaledPricing.scale (VisitSkewMarkPolynomial.P C.q) C.a p (2*s))*(rows+4*rowCost C t u μ x ζ' s p (prefixAddr C i a)))) := by
  intro l r hr j T β e law h P F S A N₀ ζ' B hB bare rows
  let A := fun i (y : ArraySpace (Total C.p C.H+1) d)=>B i (keep y)
  have hA i : ContDiff ℝ 1 (A i) := (hB i).comp keep.contDiff
  have hraw := VisitCoefficientMaterialBill.skew C ht u μ x i a ζ θ hs hp terminal A hA
  have heq (y : ArraySpace (Total C.p C.H+1) d) :
      (∑k,(VisitTerminalOneCoefficient.material μ β e h (B k) (retainedRow T P N₀ k) y)^2)=
      ∑k,(VisitCoefficientScheduledMaterial.material μ β e h A T P N₀ k y)^2 := by
    apply Finset.sum_congr rfl;intro k _
    rw [material_eq μ β e h T (local_chart C r x i.val l j) P (local_factor (d:=d) j) B N₀ k y]
  change Priced law (fun y=>∑k,(VisitTerminalOneCoefficient.material μ β e h (B k) (retainedRow T P N₀ k) y)^2) _
  rw [show (fun y=>∑k,(VisitTerminalOneCoefficient.material μ β e h (B k) (retainedRow T P N₀ k) y)^2)=_ from funext heq]
  exact hraw

theorem initial_native (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice) (μ : Measure X) [IsProbabilityMeasure μ]
    (x : X) (ζ : Reduction C.p C.H) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    let T := initialT C.p C.H d x
    let β := gain p
    let e := full β (retained C.p C.H ζ s)
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    let h := tangent β (retained C.p C.H ζ s) (bare C.p C.H ζ)
    let P := initialP C.p C.H d
    ∀ (B : Bool×Fin d→C.Y→ℝ), (∀ k,ContDiff ℝ 1 (B k)) →
      let bare := ∫⁻ y,ENNReal.ofReal (∑ k,(VisitCoefficientScheduledMaterial.motion μ β e h (fun z y=>B z (keep y)) k y)^2) ∂law
      let rows := ∑ k,rowCost C t u μ x ζ s p (root C k)
      Controlled μ p e h B (retainedRow T P (VisitCoefficientConcreteInitial.matrix C t))
        (3*(bare+ENNReal.ofReal (VisitCoefficientScaledPricing.scale (12*priceC C.q) C.a p 2)*rows)) := by
  intro T β e law h P B hB bare rows
  let A := fun i (y : ArraySpace (Total C.p C.H+1) d)=>B i (keep y)
  have hA i : ContDiff ℝ 1 (A i) := (hB i).comp keep.contDiff
  have hraw := VisitCoefficientMaterialBill.initial C ht u μ x ζ hs hp A hA
  have heq (y : ArraySpace (Total C.p C.H+1) d) :
      (∑k,(VisitTerminalOneCoefficient.material μ β e h (B k) (retainedRow T P (VisitCoefficientConcreteInitial.matrix C t) k) y)^2)=
      ∑k,(VisitCoefficientScheduledMaterial.material μ β e h A T P (VisitCoefficientConcreteInitial.matrix C t) k y)^2 := by
    apply Finset.sum_congr rfl;intro k _
    rw [material_eq μ β e h T (initial_chart C.p C.H x) P (initial_factor (d:=d) C.p C.H) B (VisitCoefficientConcreteInitial.matrix C t) k y]
  change Priced law (fun y=>∑k,(VisitTerminalOneCoefficient.material μ β e h (B k) (retainedRow T P (VisitCoefficientConcreteInitial.matrix C t) k) y)^2) _
  rw [show (fun y=>∑k,(VisitTerminalOneCoefficient.material μ β e h (B k) (retainedRow T P (VisitCoefficientConcreteInitial.matrix C t) k) y)^2)=_ from funext heq]
  exact hraw

end
end ColdStartV13.VisitTerminalConcreteBudget
#print axioms ColdStartV13.VisitTerminalConcreteBudget.score_native
#print axioms ColdStartV13.VisitTerminalConcreteBudget.skew_native
#print axioms ColdStartV13.VisitTerminalConcreteBudget.initial_native
