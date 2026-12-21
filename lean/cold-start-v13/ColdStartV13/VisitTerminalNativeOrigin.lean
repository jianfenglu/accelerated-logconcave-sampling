import ColdStartV13.VisitTerminalLocalNative
import ColdStartV13.VisitTerminalInitialNative
import ColdStartV13.VisitTerminalPhaseBudget
import ColdStartV13.VisitCoefficientPrecisionCeiling
namespace ColdStartV13.VisitTerminalCrudeBill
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

set_option maxHeartbeats 900000
theorem precision (C:Data d) {p:ℝ} (hp:p≤endPoint C.L+7) : p≤cap C := by
  have h:=VisitCoefficientPrecisionCeiling.ceiling C (p:=p-1) (by linarith)
  linarith

def localCap (C:Data d) (f:Field) := mulC C 1 (cap C) f
def initCap (C:Data d) := scoreCoeff C (cap C)
def deltaCap (C:Data d) := 3*ENNReal.ofReal ((VisitCoefficientInitialBareMotion.coeff C)^2*C.a)
theorem finiteL (C:Data d) (f:Field) : localCap C f≠⊤ := by
  cases f <;> unfold localCap mulC bareC <;> finiteness
theorem finiteI (C:Data d) : initCap C≠⊤ := by unfold initCap scoreCoeff;finiteness
theorem finiteD (C:Data d) : deltaCap C≠⊤ := by unfold deltaCap;finiteness

theorem weight_le {J:Type*} [Fintype J] (F:Option J→ℝ≥0∞) {t:ℝ} (ht:t∈Icc (0:ℝ) (1/2)) :
    weighted t F ≤∑j,F j := by
  have h1: ENNReal.ofReal (t^2)≤1 := by
    rw [←ENNReal.ofReal_one];apply ENNReal.ofReal_le_ofReal
    nlinarith only [sq_nonneg (t-1/2),mul_nonneg ht.1 (sub_nonneg.mpr ht.2),ht.1,ht.2]
  rw [weighted,Fintype.sum_option,add_comm]
  exact add_le_add_left ((mul_le_mul_left h1 (F none)).trans_eq (one_mul _)) _
theorem scale_le (C:Data d) (qMark:ℝ) {p χ:ℝ} (hp₀:10≤p) (hmax:p≤endPoint C.L+7) (hχ₀:0≤χ) (hχ:χ≤2) :
    VisitCoefficientScaledPricing.scale qMark C.a p χ≤VisitCoefficientScaledPricing.scale qMark C.a (cap C) 2 := by
  have hpc:=precision C hmax
  have ha:=C.pars.1
  have hcap:0≤cap C :=by linarith
  unfold VisitCoefficientScaledPricing.scale
  gcongr
theorem local_le (C:Data d) (f:Field) {p s:ℝ} (hp₀:10≤p) (hmax:p≤endPoint C.L+7) (hs:s∈Icc (0:ℝ) (1/16)) :
    mulC C s p f≤localCap C f := by
  have hχ₀:0≤2*s:=by linarith only [hs.1]
  have hχ:2*s≤2:=by linarith only [hs.2]
  have ha:=C.pars.1
  have hb:bareC C s≤bareC C 1 := by
    unfold bareC;apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hχ₀ (by linarith : 2*s≤2*1) 2) (mul_nonneg (sq_nonneg _) ha.le)
  have hS (k:ℝ) : ENNReal.ofReal (VisitCoefficientScaledPricing.scale k C.a p (2*s))≤
      ENNReal.ofReal (VisitCoefficientScaledPricing.scale k C.a (cap C) (2*1)) :=
    ENNReal.ofReal_le_ofReal (by simpa only [mul_one] using scale_le C k hp₀ hmax hχ₀ hχ)
  cases f with
  | lag => exact mul_le_mul_right (add_le_add hb (hS _)) _
  | vel => exact mul_le_mul_right (add_le_add hb (mul_le_mul_right (hS _) _)) _
  | residual => exact hb
theorem init_le (C:Data d) {p:ℝ} (hp₀:10≤p) (hmax:p≤endPoint C.L+7) :
    scoreCoeff C p≤ initCap C :=
  mul_le_mul_right (add_le_add_right (ENNReal.ofReal_le_ofReal (scale_le C _ hp₀ hmax (by norm_num) le_rfl)) _) _
theorem increase {M:Type*} [Fintype M] {m:ℕ} (μ:Measure X) (p:ℝ) (e h:Fin (m+1)→ℝ)
    (B:M→ArraySpace m d→ℝ) (N:M→ArraySpace m d→ArraySpace m d) {G H:ℝ≥0∞}
    (h₀:Controlled μ p e h B N G) (h₁:G≤H) : Controlled μ p e h B N H := by
  intro hH
  obtain ⟨hi,hb⟩:=h₀ (lt_of_le_of_lt h₁ (lt_top_iff_ne_top.2 hH)).ne
  exact ⟨hi,hb.trans h₁⟩
theorem test (C:Data d) {t:ℝ} (ht:t∈Icc (0:ℝ) (1/2)) (u:C.ClockChoice) (μ:Measure X) (x:X)
    (ζ:Reduction C.p C.H) (s p:ℝ) {a D:ℝ≥0∞} (h:a≤D) :
    a*billRows C t u μ x ζ s p≤testCost C t u μ x ζ s p D :=
  mul_le_mul' h (weight_le _ ht)
end
end ColdStartV13.VisitTerminalCrudeBill
#print axioms ColdStartV13.VisitTerminalCrudeBill.test
#print axioms ColdStartV13.VisitTerminalCrudeBill.local_le
#print axioms ColdStartV13.VisitTerminalCrudeBill.init_le

namespace ColdStartV13.VisitTerminalNativeOrigin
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
theorem local_bound (C:Data d) {t:ℝ} (ht:t∈Icc (0:ℝ) (1/2)) (u:C.ClockChoice)
    (Λ:Measure (X×X)) [IsProbabilityMeasure Λ] (ν:Measure X) [IsProbabilityMeasure ν]
    (hKL:klDiv Λ (ν.prod (stdGaussian X))≠⊤) (i:Root C.p) (a:Prefix C.p C.H)
    (ζ:Reduction C.p C.H) {s p₀:ℝ} (hs:s∈Ioc (0:ℝ) (1/16)) (hp:10≤p₀) (hmax:p₀≤endPoint C.L+6)
    (term:Bool) (f:Field) :
    let j:=nodeSlot C i a
    let l:=List.ofFn a.2
    let r:=radius C.q i.val l
    let B:=retainedBare C u i a term f
    let N:=fun x=>retainedRow (chart C.frame r x i.val l j) (localP (d:=d) j) (mtx C u i a term f)
    (∫⁻x,fullEnergy (Λ.condKernel x) (dir ζ) (amp ζ s) (B x) (N x) p₀ ∂Λ.fst) ≤
      2*(∫⁻x,zeroEnergy (Λ.condKernel x) (dir (start ζ j)) (amp (start ζ j) s) (B x) (N x) ∂Λ.fst)+
      (4*localCap C f)*ENNReal.ofReal ((klDiv Λ (ν.prod (stdGaussian X))).toReal-(klDiv Λ.fst ν).toReal) := by
  intro j l r B N
  have hs':s∈Icc (0:ℝ) (1/16):=⟨hs.1.le,hs.2⟩
  have hB x := (VisitTerminalLocalNative.controlled C ht u (Λ.condKernel x) x i a ζ ⟨0,by simp⟩ hs hp term f).1
  have hN x k:ContDiff ℝ 2 (N x k):=VisitTerminalCorrectedRow.smooth _ ((VisitCoefficientNativeChartData.native C x r i.val l j (slot_at C i a) ζ (gain p₀) s 0).1.of_le (by simp)) _ _ (regular C u i a term f) k
  apply local_phase C ht u Λ ν hKL ζ j hs' hp hmax B N hB hN (fun x k y=>VisitTerminalCorrectedRow.local_support j _ _ k y) (localCap C f) (finiteL C f)
  filter_upwards [] with x
  intro _
  filter_upwards [ae_restrict_mem measurableSet_Icc] with p hpp
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  let θ' : Icc (0:ℝ) 1:=⟨θ,hθ.1.le,hθ.2⟩
  have hθ' : localChart ζ j θ=atReduction ζ j θ' := by unfold localChart;congr 1;apply Subtype.ext;exact clip_eq θ'.property
  rw [hθ']
  have H := (VisitTerminalLocalNative.controlled C ht u (Λ.condKernel x) x i a ζ θ' hs (hp.trans hpp.1) term f).2
  exact increase _ _ _ _ _ _ H (test C ht u _ _ _ _ _ (local_le C f (hp.trans hpp.1) (by linarith only [hmax,hpp.2]) hs'))

theorem initial_score (C:Data d) {t:ℝ} (ht:t∈Icc (0:ℝ) (1/2)) (u:C.ClockChoice)
    (Λ:Measure (X×X)) [IsProbabilityMeasure Λ] (ν:Measure X) [IsProbabilityMeasure ν]
    (hKL:klDiv Λ (ν.prod (stdGaussian X))≠⊤) (ζ:Reduction C.p C.H) {s p₀:ℝ}
    (hs:s∈Icc (0:ℝ) (1/16)) (hp:10≤p₀) (hmax:p₀≤endPoint C.L+6) :
    let B:=fun x k y=>bareScore C t x k (ins y)
    let N:=fun x=>retainedRow (initialT C.p C.H d x) (initialP C.p C.H d) (VisitCoefficientConcreteInitial.matrix C t)
    (∫⁻x,fullEnergy (Λ.condKernel x) (dir ζ) (amp ζ s) (B x) (N x) p₀ ∂Λ.fst) ≤
      2*(∫⁻x,zeroEnergy (Λ.condKernel x) (dir ζ) 0 (B x) (N x) ∂Λ.fst)+
      (ENNReal.ofReal (4*s^2)*initCap C)*ENNReal.ofReal ((klDiv Λ (ν.prod (stdGaussian X))).toReal-(klDiv Λ.fst ν).toReal) := by
  intro B N
  have hB x k:ContDiff ℝ 1 (B x k):=(elem_reg C ht x _ _ 1).comp ins.contDiff
  have hN x k:ContDiff ℝ 2 (N x k):=VisitTerminalCorrectedRow.smooth _ (contDiff_const.add (initialP C.p C.H d).contDiff) _ _ ((VisitCoefficientConcreteInitial.native C ht).1.of_le (by simp)) k
  apply initial_phase C ht u Λ ν hKL ζ hs hp hmax B N hB hN (initCap C) (finiteI C)
  filter_upwards [] with x
  intro _
  filter_upwards [ae_restrict_mem measurableSet_Icc] with p hpp
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  have H:=VisitTerminalInitialNative.score C ht u (Λ.condKernel x) x ζ ⟨hθ.1.le,hθ.2.trans hs.2⟩ (hp.trans hpp.1)
  exact increase _ _ _ _ _ _ H (test C ht u _ _ _ _ _ (init_le C (hp.trans hpp.1) (by linarith only [hmax,hpp.2])))

theorem initial_delta (C:Data d) {t:ℝ} (ht:t∈Icc (0:ℝ) (1/2)) (u:C.ClockChoice)
    (Λ:Measure (X×X)) [IsProbabilityMeasure Λ] (ν:Measure X) [IsProbabilityMeasure ν]
    (hKL:klDiv Λ (ν.prod (stdGaussian X))≠⊤) (ζ:Reduction C.p C.H) {s p₀:ℝ}
    (hs:s∈Icc (0:ℝ) (1/16)) (hp:10≤p₀) (hmax:p₀≤endPoint C.L+6) :
    let B:=fun x k y=>bareDelta C t x k (ins y)
    let N:=fun (_ : X) (_:Fin d) (_:C.Y)=>(0:C.Y)
    (∫⁻x,fullEnergy (Λ.condKernel x) (dir ζ) (amp ζ s) (B x) (N x) p₀ ∂Λ.fst) ≤
      2*(∫⁻x,zeroEnergy (Λ.condKernel x) (dir ζ) 0 (B x) (N x) ∂Λ.fst)+
      (ENNReal.ofReal (4*s^2)*deltaCap C)*ENNReal.ofReal ((klDiv Λ (ν.prod (stdGaussian X))).toReal-(klDiv Λ.fst ν).toReal) := by
  intro B N
  have hB x k:ContDiff ℝ 1 (B x k):=(elem_reg C ht x _ _ 1).comp ins.contDiff
  apply initial_phase C ht u Λ ν hKL ζ hs hp hmax B N hB (fun _ _=>contDiff_const) (deltaCap C) (finiteD C)
  filter_upwards [] with x
  intro _
  filter_upwards [ae_restrict_mem measurableSet_Icc] with p hpp
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  have H:=VisitTerminalInitialNative.delta C ht u (Λ.condKernel x) x ζ ⟨hθ.1.le,hθ.2.trans hs.2⟩ (hp.trans hpp.1)
  exact increase _ _ _ _ _ _ H (test C ht u _ _ _ _ _ le_rfl)
end
end ColdStartV13.VisitTerminalNativeOrigin
#print axioms ColdStartV13.VisitTerminalNativeOrigin.local_bound
#print axioms ColdStartV13.VisitTerminalNativeOrigin.initial_score
#print axioms ColdStartV13.VisitTerminalNativeOrigin.initial_delta

