import ColdStartV13.VisitTerminalPhysicalPointwise
import ColdStartV13.VisitCoefficientLocalZeroFibre
import ColdStartV13.VisitCoefficientInitialZeroFibre
namespace ColdStartV13.VisitTerminalGaussianPointwise
open ProbabilityTheory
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

open ColdStartV13.VisitCoefficientLocalNativePrice ColdStartV13.VisitCoefficientLocalBareRetained
open ColdStartV13.VisitTerminalPhysicalBudget ColdStartV13.VisitTerminalCorrectedRow
open ColdStartV13.VisitTerminalResidual ColdStartV13.VisitCoefficientScheduledMaterial ColdStartV13.VisitCoefficientSplitArray
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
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
open ColdStartV13.VisitCoefficientLocalBarePoint ColdStartV13.VisitCoefficientTableSelection ColdStartV13.VisitCoefficientWeightedTable
open ColdStartV13.VisitCoefficientPrecisionCeiling


open ColdStartV13.VisitTerminalNativeBudget ColdStartV13.VisitCoefficientWeightedTable ColdStartV13.VisitCoefficientPrecisionCeiling
open ColdStartV13.VisitCoefficientInitialNativePrice ColdStartV13.VisitCoefficientInitialBarePrice ColdStartV13.VisitTerminalSourceTable
open ColdStartV13.VisitPrecisionAverage ColdStartV13.VisitTerminalCharts
open ColdStartV13.VisitTerminalCrudeBill ColdStartV13.VisitTerminalPhysicalPath ColdStartV13.VisitTerminalZero ColdStartV13.VisitTerminalFullRows
open ColdStartV13.VisitTerminalPhaseBudget ColdStartV13.VisitCoefficientInitialBareMotion ColdStartV13.VisitCoefficientInitialNativePrice
open ColdStartV13.VisitCoefficientOmegaPrice ColdStartV13.KineticPhaseEntropyBudget ColdStartV13.TauCetiPort InformationTheory
set_option maxHeartbeats 900000
open ColdStartV13.VisitCoefficientInitialEndpoint ColdStartV13.VisitCoefficientLocalEndpoint ColdStartV13.VisitCoefficientInitialOmega
open ColdStartV13.VisitTerminalNativeOrigin ColdStartV13.VisitCoefficientScheduledBank ColdStartV13.VisitCoefficientQuietDirections
open ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitSparePrecisionSpeed ColdStartV13.VisitMomentumRegression
open ColdStartV13.VisitTerminalScheduled
open ColdStartV13.VisitTerminalOriginIdentification ColdStartV13.VisitSparePhysical ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitActualSpareFibreEntropy
open ColdStartV13.VisitTerminalCharts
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
open ColdStartV13.VisitCoefficientLocalBarePoint ColdStartV13.VisitCoefficientTableSelection ColdStartV13.VisitCoefficientWeightedTable
open ColdStartV13.VisitCoefficientPrecisionCeiling
open ColdStartV13.VisitCoefficientLocalNativePrice ColdStartV13.VisitCoefficientInitialEndpoint
open ColdStartV13.VisitCoefficientMaterialAdjoint ColdStartV13.VisitTerminalPhysicalPath
open ColdStartV13.VisitTerminalCharts ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientArrayCurvature ColdStartV13.VisitCoefficientLieDivergence
open InformationTheory ProbabilityTheory
open ColdStartV13.VisitCoefficientFreshRefresh ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.VisitCoefficientLocalEndpoint
open ColdStartV13.VisitCoefficientInitialBareRows
open ColdStartV13.VisitCoefficientZeroLaw ColdStartV13.VisitCoefficientZeroAdjoint
open ColdStartV13.VisitCoefficientLocalBareDirection
open ColdStartV13.VisitCoefficientLocalZeroFibre ColdStartV13.VisitCoefficientZeroLaw ColdStartV13.VisitCoefficientInitialZeroFibre
theorem zero_fibre (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (x : X) (i : Root C.p) (a : Prefix C.p C.H)
    (term : Bool) (f : Field) (ζ : Reduction C.p C.H) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    let μ := Λ.condKernel x
    let β := gain p
    let j := nodeSlot C i a
    let e := full β (localRetained ζ j s 0)
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    let c := center C.frame x i.val (List.ofFn a.2)
    VisitCoefficientLocalEndpoint.energy C u i a term f Λ ζ 0 s x p =
      ∫⁻ y,∫⁻ w,∫⁻ g,ENNReal.ofReal (∑k,(gaussianE C u i a term f (c y) w g k)^2) ∂stdGaussian X ∂stdGaussian X ∂law := by
  intro μ β j e law c
  let B := nativeBare C u i a term f x
  let N := localN C u x i a term f
  let G := fun y=>ENNReal.ofReal (∑k,(residual μ β e (B k) (N k) y)^2)
  let l := List.ofFn a.2
  let r := radius C.q i.val l
  have hT := (VisitCoefficientNativeChartData.native C x r i.val l j (slot_at C i a) ζ β s 0).1
  have hB := (priced C ht u μ x i a ζ ⟨0,by simp⟩ (s:=1/32) (by constructor <;> norm_num) hp term f).1
  have hN (k) : ContDiff ℝ 2 (N k) := (rowMap (localP (d:=d) j) k).contDiff.comp ((regular C u i a term f).comp (hT.of_le (by simp)))
  have hg : Measurable G := (Finset.measurable_sum _ (fun k _=>
     ((VisitCoefficientResidualMotion.smooth μ (physical_gain hp).2.2 e (B k) (hB k) (N k) (hN k)).continuous.pow 2).measurable)).ennreal_ofReal
  apply (VisitCoefficientZeroLaw.local_zero C μ i a ζ hs hp G hg).trans
  apply lintegral_congr;intro y;apply lintegral_congr;intro w;apply lintegral_congr;intro g
  simp only [G,B,N,e,β,j,c,refreshed C μ x u i a term f ζ hp]
theorem local_energy (C:Data d) {t:ℝ} (ht:t∈Icc (0:ℝ) (1/2)) (u:C.ClockChoice)
    (Λ:Measure (X×X)) [IsProbabilityMeasure Λ] (ν:Measure X) [IsProbabilityMeasure ν]
    (hKL:klDiv Λ (ν.prod (stdGaussian X))≠⊤) (i:Root C.p) (a:Prefix C.p C.H)
    (ζ:Reduction C.p C.H) {s p:ℝ} (hs:s∈Icc (0:ℝ) (1/16)) (hp:10≤p) (hmax:p≤endPoint C.L+6)
    (term:Bool) (f:Field) :
    let E:=VisitCoefficientLocalEndpoint.energy C u i a term f Λ ζ
    (∫⁻x,E 1 s x p ∂Λ.fst) ≤ 2*(∫⁻ x,∫⁻ y,∫⁻ w,∫⁻ g,
        ENNReal.ofReal (∑k,(gaussianE C u i a term f (center C.frame x i.val (List.ofFn a.2) y) w g k)^2)
        ∂stdGaussian X ∂stdGaussian X ∂(sourceRetainedJoint (Λ.condKernel x) (axis (gain p) (full (gain p) (localRetained ζ (nodeSlot C i a) s 0))) (gain p)).fst ∂Λ.fst)+
      4*localCap C f*ENNReal.ofReal ((klDiv Λ (ν.prod (stdGaussian X))).toReal-(klDiv Λ.fst ν).toReal) := by
  intro E
  have H:=VisitTerminalPhysicalPointwise.actual_local C ht u Λ ν hKL i a ζ hs hp hmax term f
  have h (x:X):=zero_fibre C ht u Λ x i a term f ζ hs hp
  simpa only [h] using H
theorem initial_score (C:Data d) {t:ℝ} (ht:t∈Icc (0:ℝ) (1/2)) (u:C.ClockChoice)
    (Λ:Measure (X×X)) [IsProbabilityMeasure Λ] (ν:Measure X) [IsProbabilityMeasure ν]
    (hKL:klDiv Λ (ν.prod (stdGaussian X))≠⊤) (ζ:Reduction C.p C.H) {s p:ℝ}
    (hs:s∈Icc (0:ℝ) (1/16)) (hp:10≤p) (hmax:p≤endPoint C.L+6) :
    (∫⁻x,scoreEnergy C t Λ ζ s x p ∂Λ.fst) ≤ 2*(∫⁻x,∫⁻z,ENNReal.ofReal (∑k,(gaussianScore C t x z k)^2) ∂stdGaussian X ∂Λ.fst)+
      ENNReal.ofReal (4*s^2)*initCap C*ENNReal.ofReal ((klDiv Λ (ν.prod (stdGaussian X))).toReal-(klDiv Λ.fst ν).toReal) := by
  have H:=VisitTerminalPhysicalPointwise.actual_initial_score C ht u Λ ν hKL ζ hs hp hmax
  have h (x:X):=VisitCoefficientInitialZeroFibre.score_eq C ht Λ ζ x hp
  simpa only [h] using H
open ColdStartV13.VisitCoefficientInitialBareMotion ColdStartV13.VisitCoefficientInitialNativePrice
open ColdStartV13.VisitCoefficientInitialEndpoint ColdStartV13.VisitCoefficientInitialOmega
open ColdStartV13.VisitInitialLagMarkedEnergy
theorem initial_delta (C:Data d) {t:ℝ} (ht:t∈Icc (0:ℝ) (1/2)) (u:C.ClockChoice)
    (Λ:Measure (X×X)) [IsProbabilityMeasure Λ] (ν:Measure X) [IsProbabilityMeasure ν]
    (hKL:klDiv Λ (ν.prod (stdGaussian X))≠⊤) (ζ:Reduction C.p C.H) {s p:ℝ}
    (hs:s∈Icc (0:ℝ) (1/16)) (hp:10≤p) (hmax:p≤endPoint C.L+6) :
    (∫⁻x,deltaEnergy C t Λ ζ s x p ∂Λ.fst) ≤ 2*(∫⁻x,∫⁻z,ENNReal.ofReal (‖mark C.frame t x z .delta‖^2) ∂stdGaussian X ∂Λ.fst)+
      ENNReal.ofReal (4*s^2)*deltaCap C*ENNReal.ofReal ((klDiv Λ (ν.prod (stdGaussian X))).toReal-(klDiv Λ.fst ν).toReal) := by
  have H:=VisitTerminalPhysicalPointwise.actual_initial_delta C ht u Λ ν hKL ζ hs hp hmax
  have h (x:X):=VisitCoefficientInitialZeroFibre.delta_eq C ht Λ ζ x hp
  simpa only [h] using H
end
end ColdStartV13.VisitTerminalGaussianPointwise
#print axioms ColdStartV13.VisitTerminalGaussianPointwise.local_energy
#print axioms ColdStartV13.VisitTerminalGaussianPointwise.initial_score
#print axioms ColdStartV13.VisitTerminalGaussianPointwise.initial_delta

