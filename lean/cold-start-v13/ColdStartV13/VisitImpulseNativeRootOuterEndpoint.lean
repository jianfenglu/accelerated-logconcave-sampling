import ColdStartV13.VisitImpulseNativeRootFixedMean
import ColdStartV13.VisitImpulseNativeSampleOuterL1

namespace ColdStartV13.VisitImpulseNativeRootOuterEndpoint
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedInitialRow
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitImpulseNativeRootAvLog ColdStartV13.VisitImpulseNativeTrueAvSource
open ColdStartV13.VisitImpulseNativeTypedCovector ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitInitialEntropyMaterial ColdStartV13.VisitLiteralTimeVelocity
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitLengthDensity ColdStartV13.VisitGaussianDirection ColdStartV13.VisitOuterArithmetic
open ColdStartV13.OuterTableColumns ColdStartV13.ScheduledComparisonLaw
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "Wn" => VisitTerminalAllLabels.size

def endpoint (C : Data d) (ξ : ℝ) (history : ℕ→ℝ×ℝ) (jstep time step : ℕ)
    (v : Realization d×ℝ) : ℝ :=
  let g₁ := readScalar v.1 step 0
  let g₂ := readScalar v.1 step 1
  let nw := Wn C.p h
  let n := (paddedRows C.p (h+1) nw g₁ g₂).length
  let ζ : Fin n→ℝ := fun _=>1
  let μ := rawLaw C.frame h ξ history jstep (h+1) nw time g₁ g₂ (paths C.p h) ζ (max 10 v.2)
  let R := lift (d:=d) (basis (0:Fin (n+1)))
  ∫ y,j (ref C) R (chartT C.frame C.p1 R) (1/2) y ∂μ

/-- True outer L¹ of the literal original sampled initial endpoint,
without re-drawing or conditioning the original root Z. -/
theorem actual (C : Data d) (hh : h+1=C.H) (ξ : ℝ) (history : ℕ→ℝ×ℝ)
    (jstep time step : ℕ) :
    Integrable (endpoint (h:=h) C ξ history jstep time step)
      ((baseMeasure d).prod (bracketMeasure (C.L:ℝ))) := by
  let Λ := phaseLaw C.frame h ξ history (jstep+1)
  have hΛ := phaseLaw_hasMoment C.frame h ξ history (jstep+1)
  let : IsProbabilityMeasure Λ := hΛ.1
  let ζ : Reduction C.p C.H := fun _=>⟨1,by norm_num⟩
  let K := tape C Λ ζ
  let f : Param d×Raw C→ℝ := fun z=>row C (VisitImpulseNativeRootAvLog.read C z)
  have hRead : Measurable (VisitImpulseNativeRootAvLog.read C) := by unfold VisitImpulseNativeRootAvLog.read; fun_prop
  have hf : Measurable f := (row_meas C).comp hRead
  have hI : Integrable f (joint C step Λ ζ) :=
    VisitImpulseNativeRootAvLog.actual C step Λ hΛ.2 ζ
  have hM := VisitImpulseNativeSampleOuterL1.actual C step Λ ζ f hf hI
  refine hM.congr (ae_of_all _ fun v=>?_ )
  let s := sample step v.1
  let g₁ := readScalar v.1 step 0
  let g₂ := readScalar v.1 step 1
  let w := max 10 v.2
  have hs : s∈Icc (0:ℝ) (1/16) := sampleLength_small g₁ g₂
  have hE := VisitImpulseNativeRootFixedMean.actual C hh ξ history jstep time g₁ g₂ w (le_max_left _ _)
  change (∫ x,∫ y,row C (x,y) ∂K ((s,x),v.2) ∂Λ.fst)=endpoint (h:=h) C ξ history jstep time step v
  rw [show endpoint (h:=h) C ξ history jstep time step v=_ from hE]
  apply integral_congr_ae (ae_of_all _ fun x=>?_ )
  have hs' : sRead ((s,x),v.2)=s := sRead_eq _ hs
  change (∫ y,row C (x,y) ∂tape C Λ ζ ((s,x),v.2))=
    ∫ y,row C (x,y) ∂VisitImpulseNativeTypedCovector.law C (Λ.condKernel x) ζ s w
  rw [tape_apply,hs']
  rfl

end
end ColdStartV13.VisitImpulseNativeRootOuterEndpoint
#print axioms ColdStartV13.VisitImpulseNativeRootOuterEndpoint.actual
