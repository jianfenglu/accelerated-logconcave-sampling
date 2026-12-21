import ColdStartV13.VisitGainTimeInitialTableScoreRead

/-! Pull the actual fixed length into the same score-only read before
taking the original sampled length and time expectation. -/
namespace ColdStartV13.VisitGainTimeInitialWeightedScorePoint
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitInitialEntropyProductParams (Param β e s)
open ColdStartV13.VisitGainTimeInitialWindowFields (render)
open ColdStartV13.VisitGainTimeInitialWindowCurvature (score lengthSq)
open ColdStartV13.VisitGainTimeInitialTableScoreRead (point)
open ColdStartV13.VisitTerminalCharts (clip_eq)
open ColdStartV13.OuterTableColumns
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem weightedPoint (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    {r : ℝ} (hr : r∈Icc (0:ℝ) (1/16)) :
    (∫⁻ x,∫⁻ p,let q : Param d := ((r,x),p)
      ∫⁻ y,lengthSq C (render C Λ ζ ((t,q),y))
        ∂(sourceRetainedJoint (Λ.condKernel x) (axis (β q) (e C ζ q)) (β q)).fst
      ∂bracketMeasure C.L ∂Λ.fst) = ENNReal.ofReal r*(C.Z ht u Λ ζ none r) := by
  let Y := ArraySpace (Total C.p C.H+1) d
  let qp : X→ℝ→Param d := fun x p=>((r,x),p)
  let K : X→ℝ→Measure Y := fun x p=>
    (sourceRetainedJoint (Λ.condKernel x) (axis (β (qp x p)) (e C ζ (qp x p))) (β (qp x p))).fst
  let R : X→ℝ→Y→VisitGainTimeInitialDirectBorel.TestParam d :=
    fun x p y=>render C Λ ζ ((t,qp x p),y)
  let W : X→ℝ→Y→ℝ≥0∞ := fun x p y=>ENNReal.ofReal (‖score C (R x p y)‖^2)
  let ℓ : ℝ≥0∞ := ENNReal.ofReal r
  have hℓ : ℓ≠⊤ := ENNReal.ofReal_ne_top
  have hRead : (∫⁻ x,∫⁻ p,∫⁻ y,W x p y ∂K x p ∂bracketMeasure C.L ∂Λ.fst)=
      C.Z ht u Λ ζ none r := point C ht u Λ ζ hr
  change (∫⁻ x,∫⁻ p,∫⁻ y,lengthSq C (R x p y) ∂K x p ∂bracketMeasure C.L ∂Λ.fst)=ℓ*(C.Z ht u Λ ζ none r)
  calc
    _ = ℓ*(∫⁻ x,∫⁻ p,∫⁻ y,W x p y ∂K x p ∂bracketMeasure C.L ∂Λ.fst) := by
      rw [←lintegral_const_mul' ℓ _ hℓ]
      apply lintegral_congr
      intro x
      rw [←lintegral_const_mul' ℓ _ hℓ]
      apply lintegral_congr
      intro p
      rw [←lintegral_const_mul' ℓ _ hℓ]
      apply lintegral_congr
      intro y
      have hlen : (R x p y).2.1.1=r := clip_eq hr
      change ENNReal.ofReal ((R x p y).2.1.1*‖score C (R x p y)‖^2)=
          ENNReal.ofReal r*ENNReal.ofReal (‖score C (R x p y)‖^2)
      rw [hlen,ENNReal.ofReal_mul hr.1]
    _ = _ := congrArg (fun q : ℝ≥0∞=>ℓ*q) hRead

#print axioms weightedPoint
end
end ColdStartV13.VisitGainTimeInitialWeightedScorePoint
