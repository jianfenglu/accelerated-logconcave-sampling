import ColdStartV13.VisitCoefficientLocalBareBill
import ColdStartV13.VisitCoefficientZeroMatrix
import ColdStartV13.VisitCoefficientTableSelection
import ColdStartV13.VisitCoefficientPrecisionCeiling
import ColdStartV13.VisitCoefficientScaledPricing
namespace ColdStartV13.VisitCoefficientLocalNativePrice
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

def mtx (C : Data d) (u : C.ClockChoice) (i : Root C.p) (a : Prefix C.p C.H) (term : Bool) (f : Field) : W→W→L[ℝ]W :=
  let l := List.ofFn a.2
  let r := radius C.q i.val l
  let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  let F := fittedCorrection term C.frame hr.1 hr.2 0 (u i a)
  match f with
  | .lag => physicalN none r F
  | .vel => corrected (1/2) F (nativeSkew (fun z=>flow C hr.1 hr.2 z (endpoint (C.q^2))) r)
  | .residual => fun _=>0

theorem regular (C : Data d) (u : C.ClockChoice) (i : Root C.p) (a : Prefix C.p C.H) (term : Bool) (f : Field) :
    ContDiff ℝ 2 (mtx C u i a term f) := by
  let l := List.ofFn a.2
  let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  cases f with
  | lag => exact (VisitCoefficientConcreteMatrices.score C hr.1 hr.2 term (u i a).property).1.of_le (by simp)
  | vel => exact (((VisitCoefficientConcreteMatrices.orbit C hr.1 hr.2).choose_spec.2 term (u i a).property).1).of_le (by simp)
  | residual => exact contDiff_const

def bareC (C : Data d) (s : ℝ) := ENNReal.ofReal ((10000*C.q⁻¹^8)^2*C.a*(2*s)^2)
def mulC (C : Data d) (s p : ℝ) : Field→ℝ≥0∞
  | .lag => 3*(bareC C s+ENNReal.ofReal (VisitCoefficientScaledPricing.scale (12*priceC C.q) C.a p (2*s)))
  | .vel => 3*(bareC C s+5*ENNReal.ofReal (VisitCoefficientScaledPricing.scale (VisitSkewMarkPolynomial.P C.q) C.a p (2*s)))
  | .residual => bareC C s

theorem priced (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice) (μ : Measure X) [IsProbabilityMeasure μ]
    (x : X) (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (θ : Icc (0:ℝ) 1)
    {s p : ℝ} (hs : s∈Ioc (0:ℝ) (1/16)) (hp : 10≤p) (term : Bool) (f : Field) :
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let j := nodeSlot C i a
    let T := chart C.frame r x i.val l j
    let β := gain p
    let e := full β (localRetained ζ j s θ)
    let h := tangent β (localRetained ζ j s θ) (localDirection ζ j s)
    let P := localP (d:=d) j
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    let B := nativeBare C u i a term f x
    let F := mtx C u i a term f
    (∀k,ContDiff ℝ 1 (B k)) ∧ Priced law (fun y=>∑ k,(material μ β e h B T P F k y)^2)
       (mulC C s p f*billRows C t u μ x (atReduction ζ j θ) s p) := by
  intro l r j T β e h P law B F
  obtain ⟨hb,hc⟩ := VisitCoefficientLocalBareBill.actual C ht u μ x i a ζ θ hs hp term f
  refine ⟨hb,?_⟩
  cases f with
  | lag =>
    have HH := VisitCoefficientMaterialBill.score C ht u μ x i a ζ θ hs hp term (nativeBare C u i a term .lag x) hb
    apply HH.mono
    have hh := add_le_add hc (mul_le_mul_right (grid_le C t (rowCost C t u μ x (atReduction ζ j θ) s p) i a) (ENNReal.ofReal (VisitCoefficientScaledPricing.scale (12*priceC C.q) C.a p (2*s))))
    exact (mul_le_mul_right hh 3).trans_eq (by unfold mulC bareC billRows;ring)
  | vel =>
    have HH := VisitCoefficientMaterialBill.skew C ht u μ x i a ζ θ hs hp term (nativeBare C u i a term .vel x) hb
    apply HH.mono
    have hh := add_le_add hc (mul_le_mul_right (local_four C t (rowCost C t u μ x (atReduction ζ j θ) s p) i a) (ENNReal.ofReal (VisitCoefficientScaledPricing.scale (VisitSkewMarkPolynomial.P C.q) C.a p (2*s))))
    exact (mul_le_mul_right hh 3).trans_eq (by unfold mulC bareC billRows;ring)
  | residual =>
    exact (VisitCoefficientZeroMatrix.priced μ (physical_gain hp).2.2 e h (nativeBare C u i a term .residual x) hb T P law).mono hc
end
end ColdStartV13.VisitCoefficientLocalNativePrice
#print axioms ColdStartV13.VisitCoefficientLocalNativePrice.priced
#print axioms ColdStartV13.VisitCoefficientLocalNativePrice.regular
