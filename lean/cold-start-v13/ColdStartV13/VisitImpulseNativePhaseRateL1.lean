import ColdStartV13.VisitImpulseNativePhaseMoment
import ColdStartV13.VisitImpulseLocalCompactRate
import ColdStartV13.VisitImpulseNativeClockJointMeas

namespace ColdStartV13.VisitImpulseNativePhaseRateL1
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitImpulseFullArrayPair ColdStartV13.VisitImpulseLocalSkewTest
open ColdStartV13.VisitImpulseNativePhaseSource ColdStartV13.ExponentialSquareMoment
open ColdStartV13.VisitImpulseCompactLagMeas ColdStartV13.VisitImpulseScheduledFibrePrice
open ColdStartV13.VisitImpulsePhysicalFibreDefect ColdStartV13.VisitImpulseClockMeasurable
open ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalZeroGainRN
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X × X
local notation "Z" => X × B

/-- The literal initial clock is the identity on the physical pair. -/
theorem zero (C : Data d) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (z : Z) :
    defect C.frame hr hr₁ 0 z = 0 := by
  have h₀ : phi0 C.frame hr hr₁ 0 = (Prod.snd : Z → B) :=
    funext (phi0_zero C.frame hr hr₁)
  have h₁ : Differentiable ℝ (phi0 C.frame hr hr₁ 0) := h₀.symm ▸ differentiable_snd
  rcases z with ⟨x,b⟩
  unfold defect
  rw [jac_slice C.frame hr hr₁ 0 h₁ x b,h₀]
  change Real.log (referenceDensity b)-Real.log (referenceDensity b)-
    Real.log (fderiv ℝ (id : B → B) b).det = 0
  rw [(hasFDerivAt_id b).fderiv]
  simp [ContinuousLinearMap.det]

/-- Measurability of the genuine signed clock rate on the active
interval and the same quadratic envelope, before any phase average.
The derivative is selected at each time, not via exceptional fibres. -/
theorem port (C : Data d) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    let j := fun z : ℝ × Z => defect C.frame hr hr₁ z.1 z.2
    let j' := fun z : ℝ × Z => deriv (fun t => j (t,z.2)) z.1
    let I := Icc (0 : ℝ) 1
    Measurable ((Prod.fst ⁻¹' I).indicator j') ∧
      (∀ t ∈ I, ∀ z, HasDerivAt (fun v => j (v,z)) (j' (t,z)) t) ∧
      ∃ M ≥ (0 : ℝ), ∀ t ∈ I, ∀ z : Z, ‖j' (t,z)‖ ≤ M*(1+‖z‖)^2 := by
  intro j j' I
  have h₂ (s : ℝ) (hs : 0 < s) (_ : s ≤ 1) : ContDiff ℝ 2 (C.frame.force s) :=
    scheduled_force_two C s hs
  have h₁ (s : ℝ) (hs : 0 < s) (hs₁ : s ≤ 1) : ContDiff ℝ 1 (C.frame.force s) :=
    (h₂ s hs hs₁).of_le (by norm_num)
  have hAA : 90 ≤ C.A := by have := C.hA; omega
  have hSch := scheduled hAA C.k16 rfl C.cut C.hk hr hr₁ C.hU C.hsc C.hlip C.x₀ C.hmode
  have hD (t : ℝ) (ht : t ∈ I) (z : Z) : HasDerivAt (fun v => j (v,z)) (j' (t,z)) t := by
    obtain ⟨hΘ,A,hA,_,hJ⟩ := VisitImpulseFibreInverse.native_local C.frame hr hr₁ t
      (hSch.2.2 t ht) hSch.1 h₂ z.1 z.2
    have h := VisitImpulseLocalClockRate.pointwise C.frame hr hr₁ z.1 t z.2
      (fun _ : B => (0 : ℝ)) (differentiableAt_const _) h₁ A hΘ.contDiffAt hA.symm hJ
    change HasDerivAt (fun v => defect C.frame hr hr₁ v (z.1,z.2))
      (deriv (fun v => defect C.frame hr hr₁ v (z.1,z.2)) t) t
    rw [h.deriv]
    exact h
  exact ⟨joint j (VisitImpulseNativeClockJointMeas.full C hr hr₁) I measurableSet_Icc j' hD,hD,
    VisitImpulseLocalCompactRate.actual C.frame hr hr₁ hSch.1 hSch.2.2 h₂⟩

end
end ColdStartV13.VisitImpulseNativePhaseRateL1
#print axioms ColdStartV13.VisitImpulseNativePhaseRateL1.zero
#print axioms ColdStartV13.VisitImpulseNativePhaseRateL1.port
