import ColdStartV13.VisitCoefficientInitialBarePrice
import ColdStartV13.VisitCoefficientZeroMatrix
namespace ColdStartV13.VisitCoefficientInitialNativePrice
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

def which : Bool→Field | false=>.position | true=>.array
def bareScore (C : Data d) (t : ℝ) (x : X) (k : Bool×Fin d) :=
  elem C t x (which k.1) k.2
def bareDelta (C : Data d) (t : ℝ) (x : X) := elem C t x .delta

theorem pair (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X) (ζ : Reduction C.p C.H) {s p : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    let β := gain p
    let a := retained C.p C.H ζ s
    let e := full β a
    let h := tangent β a (bare C.p C.H ζ)
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    (∫⁻ y,ENNReal.ofReal (∑ k,(motion μ β e h (bareScore C t x) k y)^2) ∂law)≤
      6*ENNReal.ofReal ((coeff C)^2*C.a)*billRows C t u μ x ζ s p := by
  intro β a e h law
  let G := fun f y=>∑ k,(motion μ β e h (elem C t x f) k y)^2
  have hm (f) : Measurable (G f) := motion_meas μ (physical_gain hp).2.2 e h (elem C t x f) (fun k=>elem_reg C ht x f k 1)
  have h₀ (f y) : 0≤G f y := sum_nonneg (fun k _=>sq_nonneg _)
  have hc (y) : (∑ k,(motion μ β e h (bareScore C t x) k y)^2)=G .position y+G .array y := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    exact add_comm _ _
  calc
    _ = (∫⁻ y,ENNReal.ofReal (G .position y) ∂law)+(∫⁻ y,ENNReal.ofReal (G .array y) ∂law) := by
      simp_rw [hc,ENNReal.ofReal_add (h₀ _ _) (h₀ _ _)]
      exact lintegral_add_left (hm _).ennreal_ofReal _
    _ ≤ _ := (add_le_add (VisitCoefficientInitialBarePrice.raw C ht u .position μ x ζ hs hp)
      (VisitCoefficientInitialBarePrice.raw C ht u .array μ x ζ hs hp)).trans_eq (by ring)

def scoreCoeff (C : Data d) (p : ℝ) : ℝ≥0∞ :=
  3*(6*ENNReal.ofReal ((coeff C)^2*C.a)+ENNReal.ofReal (VisitCoefficientScaledPricing.scale (12*VisitScheduledInverseScore.priceC C.q) C.a p 2))

theorem score (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X) (ζ : Reduction C.p C.H) {s p : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    let β := gain p
    let a := retained C.p C.H ζ s
    let e := full β a
    let h := tangent β a (bare C.p C.H ζ)
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    let T := initialT C.p C.H d x
    let P := initialP C.p C.H d
    Priced law (fun y=>∑k,(material μ β e h (bareScore C t x) T P (VisitCoefficientConcreteInitial.matrix C t) k y)^2)
      (scoreCoeff C p*billRows C t u μ x ζ s p) := by
  intro β a e h law T P
  exact (VisitCoefficientMaterialBill.initial C ht u μ x ζ hs hp (bareScore C t x) (fun k=>elem_reg C ht x _ _ 1)).mono <|
    (mul_le_mul_right (add_le_add (pair C ht u μ x ζ hs hp) (mul_le_mul_right (root_le C t _) _)) 3).trans_eq (by unfold scoreCoeff billRows;ring)

theorem delta (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X) (ζ : Reduction C.p C.H) {s p : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    let β := gain p
    let a := retained C.p C.H ζ s
    let e := full β a
    let h := tangent β a (bare C.p C.H ζ)
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    Priced law (fun y=>∑ k,(motion μ β e h (bareDelta C t x) k y)^2)
      (3*ENNReal.ofReal ((coeff C)^2*C.a)*billRows C t u μ x ζ s p) := by
  intro β a e h law
  have h := VisitCoefficientZeroMatrix.priced μ (physical_gain hp).2.2 e h (bareDelta C t x)
    (fun k=>elem_reg C ht x _ _ 1) (fun _=>0) 0 law
  simp only [VisitCoefficientZeroMatrix.actual] at h
  exact h.mono ((VisitCoefficientInitialBarePrice.raw C ht u .delta μ x ζ hs hp).trans_eq (by ring))
end
end ColdStartV13.VisitCoefficientInitialNativePrice
#print axioms ColdStartV13.VisitCoefficientInitialNativePrice.score
#print axioms ColdStartV13.VisitCoefficientInitialNativePrice.delta
