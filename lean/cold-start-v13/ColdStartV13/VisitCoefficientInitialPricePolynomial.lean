import ColdStartV13.VisitCoefficientInitialNativePrice
import ColdStartV13.VisitCoefficientPrecisionCeiling
import ColdStartV13.VisitCoefficientZeroMatrix
namespace ColdStartV13.VisitCoefficientInitialPricePolynomial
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

open ColdStartV13.VisitCoefficientInitialNativePrice ColdStartV13.VisitCoefficientPrecisionCeiling
open ColdStartV13.VisitScheduledInverseScore ColdStartV13.VisitPrecisionAverage

def poly (C : Data d) := 3*(6*(coeff C)^2+16*(12*priceC C.q)^2*cap C)

theorem poly_nonneg (C : Data d) : 0≤poly C := by
  have hq : 0<C.q := C.frame.q_pos
  unfold poly cap
  positivity

theorem score_le (C : Data d) {p : ℝ} (hp : p≤endPoint C.L+6) :
    scoreCoeff C p≤ENNReal.ofReal (poly C*C.a) := by
  have h₁ : 0≤(coeff C)^2*C.a := mul_nonneg (sq_nonneg _) C.pars.1.le
  have hq : 0<C.q := C.frame.q_pos
  have ha := C.pars.1
  have h₂ : 0≤4*(12*priceC C.q)^2*cap C*(2:ℝ)^2*C.a := by unfold cap;positivity
  have hh := ENNReal.ofReal_le_ofReal (scaled (χ:=2) C hp (12*priceC C.q))
  calc
    _ ≤ 3*(6*ENNReal.ofReal ((coeff C)^2*C.a)+ENNReal.ofReal (4*(12*priceC C.q)^2*cap C*(2:ℝ)^2*C.a)) :=
      mul_le_mul_right (add_le_add le_rfl hh) _
    _ = _ := by
      rw [show (3:ℝ≥0∞)=ENNReal.ofReal (3:ℝ) by norm_num,show (6:ℝ≥0∞)=ENNReal.ofReal (6:ℝ) by norm_num,
        ←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤6),←ENNReal.ofReal_add (mul_nonneg (by norm_num) h₁) h₂,
        ←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3)]
      congr 1
      unfold poly
      ring

theorem delta_le (C : Data d) : 3*ENNReal.ofReal ((coeff C)^2*C.a)≤ENNReal.ofReal (poly C*C.a) := by
  rw [show (3:ℝ≥0∞)=ENNReal.ofReal (3:ℝ) by norm_num,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3)]
  apply ENNReal.ofReal_le_ofReal
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ C.pars.1.le
  have hq : 0<C.q := C.frame.q_pos
  have hh : 0≤16*(12*priceC C.q)^2*cap C := by unfold cap;positivity
  unfold poly
  nlinarith [sq_nonneg (coeff C)]
end
end ColdStartV13.VisitCoefficientInitialPricePolynomial
#print axioms ColdStartV13.VisitCoefficientInitialPricePolynomial.score_le
#print axioms ColdStartV13.VisitCoefficientInitialPricePolynomial.delta_le
