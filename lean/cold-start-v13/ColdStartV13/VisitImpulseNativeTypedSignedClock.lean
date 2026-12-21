import ColdStartV13.VisitImpulseNativeTypedLogTests
import ColdStartV13.VisitImpulseNativeVelocityDomain
import ColdStartV13.VisitImpulseNativeSignedClock

namespace ColdStartV13.VisitImpulseNativeTypedSignedClock
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitImpulseFullArrayPair ColdStartV13.VisitImpulseNativeNonzeroAdjoint
open ColdStartV13.VisitImpulseNativeLagBill ColdStartV13.VisitImpulsePhysicalFibreDefect
open ColdStartV13.VisitImpulseNativeRawRate ColdStartV13.VisitImpulseNativeSignedAlgebra
open ColdStartV13.VisitImpulseNativeTypedCovector ColdStartV13.VisitImpulseNativeTypedLogPort
open ColdStartV13.LocalZeroGainBlock
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X × X

/-- The original fixed-clock signed log-defect mean on the original
raw finite-p law. Both noncompact cutoff tests are supplied by the
literal native pair, so the final statement only needs the original
conditional Gaussian KL and finite original lag row. -/
theorem actual (C : Data d) (u : C.ClockChoice) (Λ : Measure (X × X)) [IsProbabilityMeasure Λ]
    (x : X) (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H)
    {s w : ℝ} (hs : s ∈ Icc (0 : ℝ) (1/16)) (hw : 10 ≤ w)
    (hu : (u i a : ℝ) ∈ Ioo (0 : ℝ) 1)
    (hKL : klDiv (Λ.condKernel x) (stdGaussian X) ≠ ⊤)
    (hFin : VisitCoefficientLocalEndpoint.energy C u i a false .lag Λ ζ 1 s x w ≠ ⊤) :
    let l := List.ofFn a.2
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let j := nodeSlot C i a
    let μ := Λ.condKernel x
    let L := law C μ ζ s w
    let R := fun y : Raw C => (center C.frame x i.val l y, pair j y)
    let Pay := fun y : Raw C =>
      let D := WithLp.ofLp (VisitImpulseNativeDeltaEnergy.delta C u μ x i a false ζ s w y)
      input C μ ζ s w j y D + lag C u μ x i a ζ s w y D
    (∫ y, deriv (fun τ => defect C.frame hr.1 hr.2 τ (R y)) (u i a) ∂L) = ∫ y, Pay y ∂L := by
  intro l hr j μ L R Pay
  let Q : B →L[ℝ] Raw C := putPair j
  let φ : Raw C → ℝ := loss C u μ x i a ζ s w
  let V : Raw C → B := v C hr.1 hr.2 (u i a) x i.val l j
  let S : Raw C → B := skewPair C hr.1 hr.2 x i.val l j μ (gain w) ζ s
  obtain ⟨hV,hW,hU,hDW,hDiv,hUV⟩ :=
    VisitImpulseNativeVelocityDomain.actual C u μ hKL x i a ζ (s:=s) (p:=w) hs hw
  have hP := VisitImpulseNativeTypedLogTests.rate_products C u Λ x i a ζ (s:=s) (w:=w)
    hs hw hKL hFin (show MemLp V 2 L from hV)
  have hEq (y : Raw C) : fderiv ℝ φ y (Q (V y-S y)) = Pay y :=
    VisitImpulseNativeSignedAlgebra.payoff C u μ x i a ζ (s:=s) (p:=w) hw hu y
  have hA : Integrable (fun y => fderiv ℝ φ y (Q (V y-S y))) L := hP.1
  have hPay : Integrable Pay L := hA.congr (ae_of_all _ hEq)
  have hS : Integrable (fun y => fderiv ℝ φ y (Q (S y))) L := hP.2
  have hEntry (b c : Bool × Fin d) : Integrable (fun y =>
      fderiv ℝ φ y (VisitImpulseFullArrayCurrent.basis C j b) *
        VisitImpulseFullArrayCurrent.field C hr.1 hr.2 x i.val l j b c y) L :=
    VisitImpulseNativeTypedLogTests.entry_product C u Λ x i a ζ (s:=s) (w:=w) hs hw hKL hFin b c
  exact VisitImpulseNativeSignedClock.at_clock C u μ x i a ζ (s:=s) (p:=w) hs hw hu
    hU hW hDW hDiv hUV hPay hS hEntry

end
end ColdStartV13.VisitImpulseNativeTypedSignedClock
#print axioms ColdStartV13.VisitImpulseNativeTypedSignedClock.actual
