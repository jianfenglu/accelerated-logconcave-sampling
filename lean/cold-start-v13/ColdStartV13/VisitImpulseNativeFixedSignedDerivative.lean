import ColdStartV13.VisitImpulseNativeTypedSignedClock
import ColdStartV13.VisitImpulseNativeFixedFibreRead
import ColdStartV13.VisitImpulseNativePhaseRateL1
import ColdStartV13.VisitImpulseClockEnvelopeTransport
import ColdStartV13.VisitImpulseClockFiniteMeanFTC

namespace ColdStartV13.VisitImpulseNativeFixedSignedDerivative
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitImpulseFullArrayPair ColdStartV13.VisitImpulseNativeNonzeroAdjoint
open ColdStartV13.VisitImpulsePhysicalFibreDefect ColdStartV13.VisitImpulseNativeTypedCovector
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Z" => X × (X × X)

/-- For one original conditional tape, differentiate its genuine
log-defect mean, with the very same two signed native covectors and
corrected displacement as the fixed-clock cutoff calculation. -/
theorem actual (C : Data d) (u : C.ClockChoice) (Λ : Measure (X × X)) [IsProbabilityMeasure Λ]
    (x : X) (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H)
    {s w : ℝ} (hs : s ∈ Icc (0 : ℝ) (1/16)) (hw : 10 ≤ w)
    (hu : (u i a : ℝ) ∈ Ioo (0 : ℝ) 1)
    (hKL : klDiv (Λ.condKernel x) (stdGaussian X) ≠ ⊤)
    (hFin : VisitCoefficientLocalEndpoint.energy C u i a false .lag Λ ζ 1 s x w ≠ ⊤) :
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
    let μ := Λ.condKernel x
    let L := law C μ ζ s w
    let R := VisitImpulseNativeFixedFibreRead.render C x i a
    let log := fun z : ℝ × Raw C => defect C.frame hr.1 hr.2 z.1 (R z.2)
    let Pay := fun y : Raw C =>
      let D := WithLp.ofLp (VisitImpulseNativeDeltaEnergy.delta C u μ x i a false ζ s w y)
      input C μ ζ s w (nodeSlot C i a) y D + lag C u μ x i a ζ s w y D
    (∫ y, log (0,y) ∂L) = 0 ∧
      HasDerivAt (fun t => ∫ y, log (t,y) ∂L) (∫ y, Pay y ∂L) (u i a : ℝ) := by
  intro hr μ L R log Pay
  obtain ⟨hProb,hR,h₂⟩ := VisitImpulseNativeFixedFibreRead.actual C μ hKL x i a ζ s w
  let : IsProbabilityMeasure L := hProb
  let j₀ := fun z : ℝ × Z => defect C.frame hr.1 hr.2 z.1 z.2
  let k₀ := fun z : ℝ × Z => deriv (fun t => j₀ (t,z.2)) z.1
  let k := fun z : ℝ × Raw C => deriv (fun t => log (t,z.2)) z.1
  have hj₀ : Measurable j₀ := VisitImpulseNativeClockJointMeas.full C hr.1 hr.2
  obtain ⟨_,hd,N,hN,hB⟩ := VisitImpulseNativePhaseRateL1.port C hr.1 hr.2
  have h₀ : ∀ z, j₀ (0,z)=0 := VisitImpulseNativePhaseRateL1.zero C hr.1 hr.2
  obtain ⟨hj,hk,hz,D,hD,hD₀,hBound⟩ :=
    VisitImpulseClockEnvelopeTransport.actual L R hR h₂ j₀ k₀ hj₀ hd h₀ N hN hB
  have hSign : (∫ y, k ((u i a : ℝ),y) ∂L) = ∫ y, Pay y ∂L :=
    VisitImpulseNativeTypedSignedClock.actual C u Λ x i a ζ hs hw hu hKL hFin
  refine ⟨?_,?_⟩
  · simpa only [integral_zero] using
      (integral_congr_ae (ae_of_all L hz) : (∫ y, log (0,y) ∂L) = ∫ _ : Raw C, (0 : ℝ) ∂L)
  · rw [← hSign]
    exact VisitImpulseClockFiniteMeanFTC.interior L log k hj hk D hD hD₀ hBound hz hu

end
end ColdStartV13.VisitImpulseNativeFixedSignedDerivative
#print axioms ColdStartV13.VisitImpulseNativeFixedSignedDerivative.actual
