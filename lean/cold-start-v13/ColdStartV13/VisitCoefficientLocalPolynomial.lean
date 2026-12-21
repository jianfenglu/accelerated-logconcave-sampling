import ColdStartV13.VisitCoefficientLocalNativePrice
import ColdStartV13.VisitCoefficientZeroMatrix
import ColdStartV13.VisitCoefficientTableSelection
import ColdStartV13.VisitCoefficientPrecisionCeiling
import ColdStartV13.VisitCoefficientScaledPricing
namespace ColdStartV13.VisitCoefficientLocalPolynomial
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
open ColdStartV13.VisitCoefficientLocalBarePoint ColdStartV13.VisitCoefficientTableSelection ColdStartV13.VisitCoefficientWeightedTable
open ColdStartV13.VisitCoefficientPrecisionCeiling
variable {d : ℕ}
local notation "X" => Space d
local notation "W" => V (Option Bool×Fin d)

open ColdStartV13.VisitCoefficientLocalNativePrice ColdStartV13.VisitPrecisionAverage

def bareP (C : Data d) := (10000*C.q⁻¹^8)^2
def matrixP (C : Data d) (qMark : ℝ) := 4*qMark^2*cap C
def poly (C : Data d) := 3*(bareP C+5*(matrixP C (12*priceC C.q)+matrixP C (VisitSkewMarkPolynomial.P C.q)))

theorem nn (C : Data d) (Q : ℝ) : 0≤matrixP C Q := by
  have hq := C.frame.q_pos
  unfold matrixP cap
  positivity

theorem scalar (C : Data d) {p s : ℝ} (hp : p≤endPoint C.L+6) (hs : s∈Icc (0:ℝ) (1/16)) (Q : ℝ) :
    VisitCoefficientScaledPricing.scale Q C.a p (2*s)≤matrixP C Q*C.a := by
  have hl : (2*s)^2≤1 := by nlinarith [hs.1,hs.2,mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
  apply (scaled (χ:=2*s) C hp Q).trans
  apply mul_le_mul_of_nonneg_right _ C.pars.1.le
  exact mul_le_of_le_one_right (nn C Q) hl

theorem ceiling (C : Data d) {p s : ℝ} (hp : p≤endPoint C.L+6) (hs : s∈Icc (0:ℝ) (1/16)) (f : Field) :
    mulC C s p f≤ENNReal.ofReal (poly C*C.a) := by
  have hl : (2*s)^2≤1 := by nlinarith [hs.1,hs.2,mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
  let B := ENNReal.ofReal (bareP C*C.a)
  let F := ENNReal.ofReal (matrixP C (12*priceC C.q)*C.a)
  let S := ENNReal.ofReal (matrixP C (VisitSkewMarkPolynomial.P C.q)*C.a)
  have ha := C.pars.1.le
  have hB : bareC C s≤B := ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) ha) hl)
  have hF := ENNReal.ofReal_le_ofReal (scalar C hp hs (12*priceC C.q))
  have hS := ENNReal.ofReal_le_ofReal (scalar C hp hs (VisitSkewMarkPolynomial.P C.q))
  have hFP : F≤5*(F+S) := (self_le_add_right F S).trans ((le_of_eq (one_mul _).symm).trans (mul_le_mul_left (by norm_num : (1:ℝ≥0∞)≤5) _))
  have hSP : 5*S≤5*(F+S) := mul_le_mul_right (self_le_add_left _ _) _
  have hh : mulC C s p f≤3*(B+5*(F+S)) := by
    cases f with
    | lag => exact mul_le_mul_right (add_le_add hB (hF.trans hFP)) _
    | vel => exact mul_le_mul_right (add_le_add hB ((mul_le_mul_right hS 5).trans hSP)) _
    | residual =>
      exact (hB.trans (self_le_add_right _ _)).trans ((le_of_eq (one_mul _).symm).trans (mul_le_mul_left (by norm_num : (1:ℝ≥0∞)≤3) _))
  apply hh.trans_eq
  simp only [B,F,S]
  have hB0 : 0≤bareP C*C.a := mul_nonneg (sq_nonneg _) ha
  have hF0 (q : ℝ) : 0≤matrixP C q*C.a := mul_nonneg (nn C q) ha
  rw [show (3:ℝ≥0∞)=ENNReal.ofReal (3:ℝ) by norm_num,show (5:ℝ≥0∞)=ENNReal.ofReal (5:ℝ) by norm_num,
    ←ENNReal.ofReal_add (hF0 _) (hF0 _),←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤5),
    ←ENNReal.ofReal_add hB0 (mul_nonneg (by norm_num) (add_nonneg (hF0 _) (hF0 _))),←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3)]
  congr 1
  unfold poly
  ring
end
end ColdStartV13.VisitCoefficientLocalPolynomial
#print axioms ColdStartV13.VisitCoefficientLocalPolynomial.ceiling
