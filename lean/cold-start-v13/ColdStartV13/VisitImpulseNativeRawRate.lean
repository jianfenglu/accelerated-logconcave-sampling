import ColdStartV13.VisitImpulseNativeFullLog
import ColdStartV13.VisitImpulseNativeFibreTrace

namespace ColdStartV13.VisitImpulseNativeRawRate
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientArrayCurvature
open ColdStartV13.VisitCoefficientActiveBudget
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitImpulseFullArrayPair
open ColdStartV13.VisitImpulseNativeNonzeroAdjoint ColdStartV13.VisitImpulseNativeFullLog
open ColdStartV13.VisitImpulseCompactLagMeas ColdStartV13.VisitImpulsePhysicalFibreDefect
open ColdStartV13.VisitImpulsePhi0Frozen ColdStartV13.ClockWeightedDivergence
open ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalZeroGainLag
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X

def W (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1) (t : ℝ)
    (a : X) (w : B) : B :=
  ∑ k,rates C.p C.q C.L r t k • injections C.frame hr hr₁ k a w

def v (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1) (t : ℝ)
    (x : X) (i : Clock C.p) (l : List (Clock C.p)) (j : Fin (size C.p C.H)) (y : Tape C) : B :=
  let a := center C.frame x i l y
  let w := pair j y
  let Θ := fun z=>phi0 C.frame hr hr₁ t (a,z)
  Ring.inverse (fderiv ℝ Θ w) (W C hr hr₁ t a w)

/-- Pull the genuine pointwise relative-entropy time derivative up to
the actual full input Gibbs array. The three signed terms use its
own raw potential, original frozen ancestor and physical velocity.
Only the ordinary full field differentiability used by the divergence
identity is displayed; there is no product-fibre assumption. -/
theorem pointwise (C : Data d) (u : C.ClockChoice) (μ : Measure X) [IsProbabilityMeasure μ]
    (x : X) (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H)
    {s p : ℝ} (hp : 10≤p) (y : Tape C) :
    let l := List.ofFn a.2
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let j := nodeSlot C i a
    let t := u i a
    let β := gain p
    let U := arrayV μ β (full β (retained C.p C.H ζ s))
    let φ := test C hr.1 hr.2 t x i.val l j U
    let V := v C hr.1 hr.2 t x i.val l j
    let J := fun τ=>defect C.frame hr.1 hr.2 τ (center C.frame x i.val l y,pair j y)
    DifferentiableAt ℝ V y →
      HasDerivAt J (fderiv ℝ φ y (putPair j (V y))+fderiv ℝ U y (putPair j (V y))-
        divergence (fun y=>putPair j (V y)) y) t := by
  intro l hr j t β U φ V J hV
  let α := center C.frame x i.val l y
  let w := pair j y
  let Θ := fun z=>phi0 C.frame hr.1 hr.2 t (α,z)
  let U₀ := U ∘ fibre j y
  let φ₀ := fun z=>referencePotential (Θ z)-U₀ z-Real.log (fderiv ℝ Θ z).det
  let V₀ := fun z=>Ring.inverse (fderiv ℝ Θ z) (W C hr.1 hr.2 t α z)
  have hY : β^2<1 := (physical_gain hp).2.2
  have hφ : DifferentiableAt ℝ φ y :=
    ((smooth C hr.1 hr.2 t x i.val l j μ hY _).differentiable (by norm_num)) y
  have hU : DifferentiableAt ℝ U y := ((actual_C2 μ hY _).differentiable (by norm_num)) y
  have hU₀ : DifferentiableAt ℝ U₀ w := by
    have h := VisitImpulseNativeDeltaFibre.pullback_score μ hY (full β (retained C.p C.H ζ s)) j y
    exact h.differentiableAt
  have hφ₀ : φ ∘ fibre j y=φ₀ :=
    fibre_eq C hr.1 hr.2 t x i.val l j (slot_at C i a) U y
  have hV₀ : V ∘ fibre j y=V₀ := by
    funext z
    change Ring.inverse (fderiv ℝ (fun b=>phi0 C.frame hr.1 hr.2 t
      (center C.frame x i.val l (fibre j y z),b)) (pair j (fibre j y z)))
      (W C hr.1 hr.2 t (center C.frame x i.val l (fibre j y z)) (pair j (fibre j y z)))=_
    rw [show center C.frame x i.val l (fibre j y z)=α from
      center_const C.frame x i.val l j (slot_at C i a) y _,fibre_pair]
  have hVw : V₀ w=V y := by
    rw [←hV₀,Function.comp_apply,fibre_self]
  have hdiv : divergence (fun z=>putPair j (V z)) y=divergence V₀ w := by
    rw [VisitImpulseNativeFibreTrace.flow (putPair j) V y w hV,←hV₀]
    rfl
  have hφv : fderiv ℝ φ₀ w (V₀ w)=fderiv ℝ φ y (putPair j (V y)) := by
    rw [←hφ₀,hVw,VisitImpulseNativeDeltaFibre.put_eq]
    exact fibre_fderiv (j:=j) hφ (V y)
  have hUv : fderiv ℝ U₀ w (V₀ w)=fderiv ℝ U y (putPair j (V y)) := by
    rw [hVw,VisitImpulseNativeDeltaFibre.put_eq]
    exact fibre_fderiv (j:=j) hU (V y)
  obtain ⟨k,hk,hLip⟩ := scheduled_correction C hr.1 hr.2 t
  obtain ⟨hΘ,A,hA,_,hPos⟩ := VisitImpulseFibreInverse.native_local C.frame hr.1 hr.2 t
    hLip hk (fun τ hτ _=>scheduled_force_two C τ hτ) α w
  have hτ := VisitImpulseLocalClockRate.pointwise C.frame hr.1 hr.2 α t w U₀ hU₀
    (fun τ hτ _=>(scheduled_force_two C τ hτ).of_le (by norm_num)) A hΘ.contDiffAt hA.symm hPos
  change HasDerivAt J (fderiv ℝ φ₀ w (V₀ w)+fderiv ℝ U₀ w (V₀ w)-divergence V₀ w) t at hτ
  rwa [hφv,hUv,←hdiv] at hτ

end
end ColdStartV13.VisitImpulseNativeRawRate
#print axioms ColdStartV13.VisitImpulseNativeRawRate.pointwise
