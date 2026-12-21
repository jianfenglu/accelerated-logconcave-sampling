import ColdStartV13.VisitTerminalNativeOrigin
import ColdStartV13.VisitCoefficientLocalZeroFibre
import ColdStartV13.VisitCoefficientInitialZeroFibre
namespace ColdStartV13.VisitTerminalOriginIdentification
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
theorem raw {M:Type*} [Fintype M] (C:Data d) (μ:Measure X) (ζ:Reduction C.p C.H) {s p:ℝ}
    (hs:s∈Icc (0:ℝ) (1/16)) (hp:10≤p)
    (B:M→C.Y→ℝ) (N:M→C.Y→C.Y) :
    fullEnergy μ (dir ζ) (amp ζ s) B N p =
      energyAt μ (gain p) (full (gain p) (retained C.p C.H ζ s)) (fun k y=>B k (keep y)) (fun k=>row (N k)) := by
  unfold fullEnergy energyAt
  rw [← physical_vector C.p1 ζ hs hp]
  apply lintegral_congr
  intro y
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _=>sq_nonneg _)]
  apply Finset.sum_congr rfl;intro i _
  rw [Real.norm_eq_abs,sq_abs];rfl
theorem local_at (C:Data d) (u:C.ClockChoice) (Λ:Measure (X×X)) [IsProbabilityMeasure Λ]
    (x:X) (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) (θ:Icc (0:ℝ) 1) {s p:ℝ}
    (hs:s∈Icc (0:ℝ) (1/16)) (hp:10≤p) (term:Bool) (f:Field) :
    let j:=nodeSlot C i a
    let l:=List.ofFn a.2
    let r:=radius C.q i.val l
    let N:=retainedRow (chart C.frame r x i.val l j) (localP (d:=d) j) (mtx C u i a term f)
    let ζ':=atReduction ζ j θ
    fullEnergy (Λ.condKernel x) (dir ζ') (amp ζ' s) (retainedBare C u i a term f x) N p =
      VisitCoefficientLocalEndpoint.energy C u i a term f Λ ζ θ s x p := by
  intro j l r N ζ'
  rw [raw C _ ζ' hs hp]
  have hn:(fun k=>row (N k))=localN C u x i a term f := funext (fun k=>lifted _ (local_chart C r x i.val l j) _ (local_factor j) _ k)
  have hb:(fun k y=>retainedBare C u i a term f x k (keep y))=nativeBare C u i a term f x := funext (fun k=>funext (bare_reinsert C u i a term f x k))
  unfold VisitCoefficientLocalEndpoint.energy
  rw [hb,hn,local_is_reduction]
theorem score_at (C:Data d) (Λ:Measure (X×X)) [IsProbabilityMeasure Λ] (t:ℝ) (x:X) (ζ:Reduction C.p C.H) {s p:ℝ}
    (hs:s∈Icc (0:ℝ) (1/16)) (hp:10≤p) :
    let B:=fun k y=>bareScore C t x k (ins y)
    let N:=retainedRow (initialT C.p C.H d x) (initialP C.p C.H d) (VisitCoefficientConcreteInitial.matrix C t)
    fullEnergy (Λ.condKernel x) (dir ζ) (amp ζ s) B N p=scoreEnergy C t Λ ζ s x p := by
  intro B N
  rw [raw C _ ζ hs hp]
  have hN:(fun k=>row (N k))=scoreN C t x := funext (fun k=>lifted _ (initial_chart C.p C.H x) _ (initial_factor C.p C.H) _ k)
  have hB:(fun k y=>B k (keep y))=bareScore C t x := funext (fun k=>funext (fun y=>VisitTerminalInitialNative.elem_retained C t x _ _ y))
  rw [hN,hB];rfl
theorem delta_at (C:Data d) (Λ:Measure (X×X)) [IsProbabilityMeasure Λ] (t:ℝ) (x:X) (ζ:Reduction C.p C.H) {s p:ℝ}
    (hs:s∈Icc (0:ℝ) (1/16)) (hp:10≤p) :
    let B:=fun k y=>bareDelta C t x k (ins y)
    let N:=fun (_:Fin d) (_:C.Y)=>(0:C.Y)
    fullEnergy (Λ.condKernel x) (dir ζ) (amp ζ s) B N p=deltaEnergy C t Λ ζ s x p := by
  intro B N
  rw [raw C _ ζ hs hp]
  have hN:(fun k=>row (N k))=(fun (_:Fin d) (_:ArraySpace (Total C.p C.H+1) d)=>0) := by funext k y;apply map_zero
  have hB:(fun k y=>B k (keep y))=bareDelta C t x := funext (fun k=>funext (fun y=>VisitTerminalInitialNative.elem_retained C t x _ _ y))
  rw [hN,hB];rfl
end
end ColdStartV13.VisitTerminalOriginIdentification
#print axioms ColdStartV13.VisitTerminalOriginIdentification.local_at
#print axioms ColdStartV13.VisitTerminalOriginIdentification.score_at
#print axioms ColdStartV13.VisitTerminalOriginIdentification.delta_at

namespace ColdStartV13.VisitTerminalPhysicalPointwise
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
theorem local_zero (C:Data d) {t:ℝ} (ht:t∈Icc (0:ℝ) (1/2)) (u:C.ClockChoice) (Λ:Measure (X×X)) [IsProbabilityMeasure Λ]
    (x:X) (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) {s p:ℝ}
    (hs:s∈Icc (0:ℝ) (1/16)) (hp:10≤p) (term:Bool) (f:Field) :
    let j:=nodeSlot C i a
    let l:=List.ofFn a.2
    let r:=radius C.q i.val l
    let B:=retainedBare C u i a term f x
    let N:=retainedRow (chart C.frame r x i.val l j) (localP (d:=d) j) (mtx C u i a term f)
    zeroEnergy (Λ.condKernel x) (dir (start ζ j)) (amp (start ζ j) s) B N =
      VisitCoefficientLocalEndpoint.energy C u i a term f Λ ζ 0 s x p := by
  intro j l r B N
  have hB:= (VisitTerminalLocalNative.controlled C ht u (Λ.condKernel x) x i a ζ ⟨0,by simp⟩ (s:=1/32) (by constructor <;> norm_num) hp term f).1
  have hN k:ContDiff ℝ 2 (N k):=VisitTerminalCorrectedRow.smooth _ ((VisitCoefficientNativeChartData.native C x r i.val l j (slot_at C i a) ζ (gain p) s 0).1.of_le (by simp)) _ _ (regular C u i a term f) k
  have hh:=zero_eq (Λ.condKernel x) (dir (start ζ j)) (b:=amp (start ζ j) s) (p:=p) (normalized_unit C.p1 _ (start ζ j)) (amplitude_bound (norm_sq_bounds C.p1 C.H (start ζ j)).2 s) hp B N (fun k=>(hB k).continuous.measurable) hN
    (Or.inr (fun k y m=>support_zero ζ j (N k y) (VisitTerminalCorrectedRow.local_support j _ _ k y) m))
  exact hh.symm.trans (local_at C u Λ x i a ζ ⟨0,by simp⟩ hs hp term f)
theorem initial_zero {M:Type*} [Fintype M] (C:Data d) (μ:Measure X) [IsProbabilityMeasure μ] (ζ:Reduction C.p C.H) {p:ℝ} (hp:10≤p)
    (B:M→C.Y→ℝ) (N:M→C.Y→C.Y) (hB:∀i,ContDiff ℝ 1 (B i)) (hN:∀i,ContDiff ℝ 2 (N i)) :
    zeroEnergy μ (dir ζ) 0 B N = fullEnergy μ (dir ζ) (amp ζ 0) B N p := by
  rw [start_amp_zero]
  exact (zero_eq μ (dir ζ) (normalized_unit C.p1 _ _) (by norm_num : (0:ℝ)^2≤1/128) hp B N (fun k=>(hB k).continuous.measurable) hN (Or.inl rfl)).symm

theorem actual_local (C:Data d) {t:ℝ} (ht:t∈Icc (0:ℝ) (1/2)) (u:C.ClockChoice)
    (Λ:Measure (X×X)) [IsProbabilityMeasure Λ] (ν:Measure X) [IsProbabilityMeasure ν]
    (hKL:klDiv Λ (ν.prod (stdGaussian X))≠⊤) (i:Root C.p) (a:Prefix C.p C.H)
    (ζ:Reduction C.p C.H) {s p:ℝ} (hs:s∈Icc (0:ℝ) (1/16)) (hp:10≤p) (hmax:p≤endPoint C.L+6)
    (term:Bool) (f:Field) :
    let E:=VisitCoefficientLocalEndpoint.energy C u i a term f Λ ζ
    (∫⁻x,E 1 s x p ∂Λ.fst) ≤ 2*(∫⁻x,E 0 s x p ∂Λ.fst)+
      4*localCap C f*ENNReal.ofReal ((klDiv Λ (ν.prod (stdGaussian X))).toReal-(klDiv Λ.fst ν).toReal) := by
  intro E
  by_cases h0:s=0
  · subst s
    have he (x:X): E 1 0 x p=E 0 0 x p := by
      have hret (θ:ℝ) : localRetained ζ (nodeSlot C i a) 0 θ=fun _=>0 := by
        funext k;simp [localRetained,VisitCoefficientPhysicalPath.retained]
      dsimp [E,VisitCoefficientLocalEndpoint.energy]; rw [hret,hret]
    rw [funext he]
    exact (le_mul_of_one_le_left zero_le (by norm_num : (1:ℝ≥0∞)≤2)).trans (le_add_of_nonneg_right zero_le)
  · let hs' : s∈Ioc (0:ℝ) (1/16):=⟨lt_of_le_of_ne hs.1 (Ne.symm h0),hs.2⟩
    have hH:=VisitTerminalNativeOrigin.local_bound C ht u Λ ν hKL i a ζ hs' hp hmax term f
    have hi (x:X):=local_at C u Λ x i a ζ ⟨1,by simp⟩ hs hp term f
    simp only [stop_eq] at hi
    have hz (x:X):=local_zero C ht u Λ x i a ζ hs hp term f
    simpa only [hi,hz] using hH
theorem actual_initial_score (C:Data d) {t:ℝ} (ht:t∈Icc (0:ℝ) (1/2)) (u:C.ClockChoice)
    (Λ:Measure (X×X)) [IsProbabilityMeasure Λ] (ν:Measure X) [IsProbabilityMeasure ν]
    (hKL:klDiv Λ (ν.prod (stdGaussian X))≠⊤) (ζ:Reduction C.p C.H) {s p:ℝ}
    (hs:s∈Icc (0:ℝ) (1/16)) (hp:10≤p) (hmax:p≤endPoint C.L+6) :
    (∫⁻x,scoreEnergy C t Λ ζ s x p ∂Λ.fst) ≤ 2*(∫⁻x,scoreEnergy C t Λ ζ 0 x p ∂Λ.fst)+
      ENNReal.ofReal (4*s^2)*initCap C*ENNReal.ofReal ((klDiv Λ (ν.prod (stdGaussian X))).toReal-(klDiv Λ.fst ν).toReal) := by
  let B:=fun x k y=>bareScore C t x k (ins y)
  let N:=fun x=>retainedRow (initialT C.p C.H d x) (initialP C.p C.H d) (VisitCoefficientConcreteInitial.matrix C t)
  have hB x k:ContDiff ℝ 1 (B x k):=(elem_reg C ht x _ _ 1).comp ins.contDiff
  have hN x k:ContDiff ℝ 2 (N x k):=VisitTerminalCorrectedRow.smooth _ (contDiff_const.add (initialP C.p C.H d).contDiff) _ _ ((VisitCoefficientConcreteInitial.native C ht).1.of_le (by simp)) k
  have hi (x:X):=score_at C Λ t x ζ hs hp
  have hz x:zeroEnergy (Λ.condKernel x) (dir ζ) 0 (B x) (N x)=scoreEnergy C t Λ ζ 0 x p :=
    (initial_zero C _ ζ hp (B x) (N x) (hB x) (hN x)).trans (score_at C Λ t x ζ ⟨le_rfl,by norm_num⟩ hp)
  have H:=VisitTerminalNativeOrigin.initial_score C ht u Λ ν hKL ζ hs hp hmax
  dsimp only [B,N] at hz
  simpa only [hi,hz] using H
theorem actual_initial_delta (C:Data d) {t:ℝ} (ht:t∈Icc (0:ℝ) (1/2)) (u:C.ClockChoice)
    (Λ:Measure (X×X)) [IsProbabilityMeasure Λ] (ν:Measure X) [IsProbabilityMeasure ν]
    (hKL:klDiv Λ (ν.prod (stdGaussian X))≠⊤) (ζ:Reduction C.p C.H) {s p:ℝ}
    (hs:s∈Icc (0:ℝ) (1/16)) (hp:10≤p) (hmax:p≤endPoint C.L+6) :
    (∫⁻x,deltaEnergy C t Λ ζ s x p ∂Λ.fst) ≤ 2*(∫⁻x,deltaEnergy C t Λ ζ 0 x p ∂Λ.fst)+
      ENNReal.ofReal (4*s^2)*deltaCap C*ENNReal.ofReal ((klDiv Λ (ν.prod (stdGaussian X))).toReal-(klDiv Λ.fst ν).toReal) := by
  let B:=fun x k y=>bareDelta C t x k (ins y)
  let N:=fun (_:X) (_:Fin d) (_:C.Y)=>(0:C.Y)
  have hB x k:ContDiff ℝ 1 (B x k):=(elem_reg C ht x _ _ 1).comp ins.contDiff
  have hN x k:ContDiff ℝ 2 (N x k):=contDiff_const
  have hi (x:X):=delta_at C Λ t x ζ hs hp
  have hz x:zeroEnergy (Λ.condKernel x) (dir ζ) 0 (B x) (N x)=deltaEnergy C t Λ ζ 0 x p :=
    (initial_zero C _ ζ hp (B x) (N x) (hB x) (hN x)).trans (delta_at C Λ t x ζ ⟨le_rfl,by norm_num⟩ hp)
  have H:=VisitTerminalNativeOrigin.initial_delta C ht u Λ ν hKL ζ hs hp hmax
  dsimp only [B,N] at hz
  simpa only [hi,hz] using H
end
end ColdStartV13.VisitTerminalPhysicalPointwise
#print axioms ColdStartV13.VisitTerminalPhysicalPointwise.actual_local
#print axioms ColdStartV13.VisitTerminalPhysicalPointwise.actual_initial_score
#print axioms ColdStartV13.VisitTerminalPhysicalPointwise.actual_initial_delta

