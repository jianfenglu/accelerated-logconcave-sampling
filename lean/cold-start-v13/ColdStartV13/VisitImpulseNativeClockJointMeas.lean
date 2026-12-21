import ColdStartV13.VisitImpulseNativeFullLog

namespace ColdStartV13.VisitImpulseNativeClockJointMeas
open Set MeasureTheory ContinuousLinearMap Finset
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitImpulseFullArrayPair ColdStartV13.VisitImpulseNativeFullLog
open ColdStartV13.VisitImpulsePhysicalFibreDefect ColdStartV13.VisitImpulsePhi0Frozen
open ColdStartV13.VisitImpulseJointLagContinuity ColdStartV13.VisitImpulseCompactLagMeas
open ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalZeroGainRN
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "Z" => X×B

/-- Time, raw centre and physical pair are jointly measurable, with
the actual fibre determinant. No chosen inverse enters the log. -/
theorem full (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1) :
    Measurable (fun z : ℝ×Z=>defect C.frame hr hr₁ z.1 z.2) := by
  let A := fun i (z : Z)=>injections C.frame hr hr₁ i z.1 z.2
  let B₀ := fun i z=>(fderiv ℝ (A i) z).comp (ContinuousLinearMap.inr ℝ X B)
  let Θ := fun z : ℝ×Z=>phi0 C.frame hr hr₁ z.1 z.2
  let J := fun z : ℝ×Z=>(1 : B→L[ℝ]B)+∑ i,weights C.p C.q C.L r z.1 i • B₀ i z.2
  have hF (t : ℝ) (ht : 0<t) (_ : t≤1) : ContDiff ℝ 1 (C.frame.force t) :=
    (scheduled_force_two C t ht).of_le (by norm_num)
  have hA (i : Bool×Cube C.p) : ContDiff ℝ 1 (A i) := by
    obtain ⟨b,k⟩ := i
    have h := actualForce_contDiff C.frame hr hr₁ hF one_ne_zero k
    cases b
    · exact h.prodMk contDiff_const
    · exact contDiff_const.prodMk h
  have hW (i : Bool×Cube C.p) : Continuous (fun t=>weights C.p C.q C.L r t i) :=
    (show Differentiable ℝ _ from fun t=>(weight_deriv t i).differentiableAt).continuous
  have hB (i : Bool×Cube C.p) : Continuous (B₀ i) :=
    ((hA i).continuous_fderiv (by norm_num)).clm_comp continuous_const
  have hΘ : Continuous Θ := by
    have h : Θ=fun z=>z.2.2+∑ i,weights C.p C.q C.L r z.1 i • A i z.2 :=
      funext (fun z=>(literal C.frame hr hr₁ z.1 z.2.1 z.2.2).symm)
    rw [h]
    exact (continuous_snd.comp continuous_snd).add (continuous_finsetSum _ fun i _=>
      ((hW i).comp continuous_fst).smul ((hA i).continuous.comp continuous_snd))
  have hJ : Continuous J := continuous_const.add (continuous_finsetSum _ fun i _=>
    ((hW i).comp continuous_fst).smul ((hB i).comp continuous_snd))
  have hJac (z : ℝ×Z) : jac C.frame hr hr₁ z.1 z.2=J z := by
    have hθ : Differentiable ℝ (phi0 C.frame hr hr₁ z.1) :=
      (contDiff_snd.sub (correction_contDiff C.frame hr hr₁ z.1 hF one_ne_zero)).differentiable one_ne_zero
    obtain ⟨t,x,w⟩ := z
    rw [jac_slice C.frame hr hr₁ t hθ]
    have he : (fun y=>phi0 C.frame hr hr₁ t (x,y))=
        fun y=>y+∑ i,weights C.p C.q C.L r t i • A i (x,y) :=
      funext (fun y=>(literal C.frame hr hr₁ t x y).symm)
    rw [he]
    have hd (i : Bool×Cube C.p) : HasFDerivAt (fun y=>A i (x,y)) (B₀ i (x,w)) w := by
      exact (((hA i).differentiable one_ne_zero (x,w)).hasFDerivAt.comp w
        ((hasFDerivAt_const (x:=w) x).prodMk (hasFDerivAt_id w)))
    exact ((hasFDerivAt_id w).add
      (HasFDerivAt.fun_sum fun i _=>(hd i).const_smul (weights C.p C.q C.L r t i))).fderiv
  have hRef : Continuous (referenceDensity (E:=X)) := by
    unfold referenceDensity EntropyJacobian.normalizedDensity ExactLMCMixing.quadratic
    fun_prop
  have h : (fun z : ℝ×Z=>defect C.frame hr hr₁ z.1 z.2)=
      fun z=>Real.log (referenceDensity z.2.2)-Real.log (referenceDensity (Θ z))-Real.log (J z).det := by
    funext z
    unfold defect
    rw [hJac z]
  rw [h]
  exact ((hRef.comp (continuous_snd.comp continuous_snd)).measurable.log.sub
    (hRef.comp hΘ).measurable.log).sub ((ContinuousLinearMap.continuous_det.comp hJ).measurable.log)

end
end ColdStartV13.VisitImpulseNativeClockJointMeas
#print axioms ColdStartV13.VisitImpulseNativeClockJointMeas.full
