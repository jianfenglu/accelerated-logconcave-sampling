import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808DirectPhysicalSquarePrice
import ColdStartV13.V0808InitialHEBRootProduct

/-! Literal mixed velocity square on its conditional native measurement,
including positive sampled lengths. This leaf uses the strict endpoint
transport directly; the unremovable zero-length physical energy stays
explicit, rather than being replaced by a moment premise. -/
namespace ColdStartV13.V0808MixedEarnedDelta
open Set MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Total)
open ColdStartV13.V0808DirectLeafAverage (actualAvg)
open ColdStartV13.V0808DirectPhysicalSquarePrice (deltaEnergy poly)
open ColdStartV13.VisitCoefficientOmegaPrice (bill)
open ColdStartV13.V0808InitialHEBRootProduct (zeroLocal pricedRead)
open ColdStartV13.VisitInitialLagMarkedEnergy (mark)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.VisitCoefficientPhysicalPath (full retained)
open ColdStartV13.VisitRetainedArrayBayes (sourceRetainedJoint)
open ColdStartV13.VisitCoefficientInitialEndpoint (energyAt)
open ColdStartV13.VisitCoefficientInitialNativePrice (bareDelta)
open ColdStartV13.VisitCoefficientInitialBareMotion (elem)
open ColdStartV13.VisitCoefficientInitialBareRows (zslot)
open ColdStartV13.VisitCoefficientMaterialAdjoint (residual)
open ColdStartV13.VisitCoefficientLieDivergence (rowAdjoint)
variable {d : ℕ}
noncomputable section
local notation "X" => Space d

def original (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (t s : ℝ) (x : X) (p : ℝ) : ℝ≥0∞ :=
  let b := precisionGain p
  let e := full b (retained C.p C.H (zeroLocal C.p C.H) s)
  ∫⁻y,ENNReal.ofReal (‖mark C.frame t x (readBlock (0:Fin (Total C.p C.H+1)) y) .delta‖^2)
    ∂(sourceRetainedJoint (Λ.condKernel x) (axis b e) b).fst

theorem fixed (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (t s : ℝ) (x : X) (p : ℝ) :
    original C Λ t s x p=deltaEnergy C t Λ (zeroLocal C.p C.H) s x p := by
  unfold original deltaEnergy energyAt
  apply lintegral_congr
  intro y
  rw [EuclideanSpace.real_norm_sq_eq]
  apply congrArg ENNReal.ofReal
  apply Finset.sum_congr rfl
  intro i _
  have hr : (0:Fin (Total C.p C.H)).castSucc=(0:Fin (Total C.p C.H+1)) := Fin.ext rfl
  unfold VisitCoefficientMaterialAdjoint.residual bareDelta elem rowAdjoint ClockWeightedDivergence.divergence zslot
  rw [hr]
  simp

theorem literal (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (t s p : ℝ) :
    pricedRead (grid:=C.p) C.H Λ s p (fun y=>ENNReal.ofReal (‖mark C.frame t y.1 y.2.1 .delta‖^2))
      =∫⁻x,original C Λ t s x p ∂Λ.fst := rfl

theorem actual (C : Data d) (step : ℕ) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞) :
    actualAvg C step Λ (original C Λ t)≤2*actualAvg C step Λ (fun _=>original C Λ t 0)+
      ENNReal.ofReal (poly C*C.a)*bill C step Λ ν Ipos := by
  have h : original C Λ t=deltaEnergy C t Λ (zeroLocal C.p C.H) :=
    funext fun s=>funext fun x=>funext fun p=>fixed C Λ t s x p
  rw [h]
  exact V0808DirectPhysicalSquarePrice.delta C step ht u Λ ν hKL Ipos (zeroLocal C.p C.H)
end
end ColdStartV13.V0808MixedEarnedDelta
#assert_standard_axioms ColdStartV13.V0808MixedEarnedDelta.fixed
#assert_standard_axioms ColdStartV13.V0808MixedEarnedDelta.actual
#print axioms ColdStartV13.V0808MixedEarnedDelta.actual
