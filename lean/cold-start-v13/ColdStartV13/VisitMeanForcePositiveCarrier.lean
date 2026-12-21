import ColdStartV13.VisitMeanForceNativeLeafAction

/-! Original positive table horizon, without making (C.H) syntactically
a successor in downstream conditional or bracket laws. The carrier does
not gain or lose an observation; only its natural index is eliminated. -/
namespace ColdStartV13.VisitMeanForcePositiveCarrier
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.VisitMeanForceSourceWeak (rawLaw)
open ColdStartV13.VisitMeanForcePaddedRead (paddedRead leaf_force_smooth)
open ColdStartV13.VisitMeanForceTraceRestriction (traceLift)
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.ClockScheduledRetainedColumn (Reduction bare Total)
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.VisitGrid
open scoped ENNReal
noncomputable section
variable {d p H : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace (Total p H+1) d

def paddedReadPositive (hH : 0<H) (i : Root p) (l : List (Clock p))
    (hl : l.length≤H-1) (P : Program X l.length) (Q : X→X) (ξ : ℝ) (x : X) : Y→X := by
  cases H with
  | zero => omega
  | succ h => exact paddedRead i l (by simpa using hl) P Q ξ x

theorem actual (hH : 0<H) (hp : 1≤p) (ζ : Reduction p H) (μ : Measure X) [IsProbabilityMeasure μ]
    {prec S : ℝ} (hv : 10≤prec) (hS : S∈Icc (0:ℝ) (1/16))
    (i : Root p) (l : List (Clock p)) (hl : l.length≤H-1)
    (P : Program X l.length) (hP : smooth 1 P) (Q : X→X) (hQ : ContDiff ℝ 1 Q) (ξ : ℝ) (x : X) :
    let β := gain prec
    let e := fun s=>full β (retained p H ζ s)
    let b := fun s=>tangent β (retained p H ζ s) (bare p H ζ)
    let ρ := fun s=>rawLaw μ β (e s)
    let G := paddedReadPositive hH i l hl P Q ξ x
    ∃ T : Y≃Y, Measurable T ∧ Measure.map T (ρ 0)=ρ S ∧
      (∫⁻y,ENNReal.ofReal (‖G (T y)-G y‖^2) ∂(ρ 0)) ≤ ENNReal.ofReal S*
        (∫⁻ t in Ioc 0 S,∫⁻ y,ENNReal.ofReal
          (‖fderiv ℝ G y (velocity μ β (e t) (b t) y)‖^2) ∂(ρ t)) := by
  cases H with
  | zero => omega
  | succ h =>
    have hl' : l.length≤h := by simpa using hl
    exact VisitMeanForceNativeLeafAction.actual hp ζ μ hv hS i l hl' P hP Q hQ ξ x

end
end ColdStartV13.VisitMeanForcePositiveCarrier
#print axioms ColdStartV13.VisitMeanForcePositiveCarrier.actual
