import ColdStartV13.VisitImpulseNativeSignedAlgebra
import ColdStartV13.VisitImpulseNativeRawVelocity

namespace ColdStartV13.VisitImpulseNativeSignedClock
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientArrayCurvature
open ColdStartV13.VisitCoefficientActiveBudget
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitImpulseFullArrayPair
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitImpulseNativeNonzeroAdjoint
open ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitImpulseNativeLagBill ColdStartV13.VisitImpulseNativeFullLog
open ColdStartV13.VisitImpulseNativeRawRate ColdStartV13.VisitImpulseNativeSignedAlgebra
open ColdStartV13.VisitImpulsePhysicalFibreDefect ColdStartV13.VisitImpulseRawClockIBP
open ColdStartV13.VisitImpulseClockWeightedSkew ColdStartV13.ClockWeightedDivergence
open ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalZeroGainLag
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- Exact one-time signed log-loss integration on the original
finite-precision law. The individually displayed premises are the
actual cutoff products and ordinary divergence-domain integrals,
not replacement probability/regularity or a tail budget.
Finite moments and averaging are discharged by separate modules. -/
theorem at_clock (C : Data d) (u : C.ClockChoice) (μ : Measure X) [IsProbabilityMeasure μ]
    (x : X) (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H)
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) (hu : (u i a:ℝ)∈Ioo (0:ℝ) 1) :
    let l := List.ofFn a.2
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let j := nodeSlot C i a
    let t := u i a
    let β := gain p
    let e := full β (retained C.p C.H ζ s)
    let U := arrayV μ β e
    let φ := test C hr.1 hr.2 t x i.val l j U
    let L := (sourceRetainedJoint μ (axis β e) β).fst
    let V := v C hr.1 hr.2 t x i.val l j
    let W := fun y=>putPair j (V y)
    let S := skewPair C hr.1 hr.2 x i.val l j μ β ζ s
    let S₀ := fun y=>putPair j (S y)
    let _V₀ := fun y=>putPair j (V y-S y)
    let K := VisitImpulseFullArrayCurrent.field C hr.1 hr.2 x i.val l j
    let read := VisitImpulseFullArrayCurrent.basis C j
    let J := fun τ y=>defect C.frame hr.1 hr.2 τ (center C.frame x i.val l y,pair j y)
    let D := fun y=>WithLp.ofLp (VisitImpulseNativeDeltaEnergy.delta C u μ x i a false ζ s p y)
    let Pay := fun y=>
      let P := pA μ β e j y
      let Θ := fun z=>phi0 C.frame hr.1 hr.2 t (center C.frame x i.val l y,z)
      P (D y)+hhatCLM Θ P (pair j y) (D y)
    MemLp (fderiv ℝ U) 2 L →
    MemLp W 2 L →
    Integrable (fun y=>‖fderiv ℝ W y‖) L →
    Integrable (divergence W) L →
    Integrable (fun y=>fderiv ℝ U y (W y)) L →
    Integrable Pay L →
    Integrable (fun y=>fderiv ℝ φ y (S₀ y)) L →
    (∀ b c,Integrable (fun y=>fderiv ℝ φ y (read b)*K b c y) L) →
      (∫ y,deriv (fun τ=>J τ y) t ∂L)=∫ y,Pay y ∂L := by
  intro l hr j t β e U φ L V W S S₀ V₀ K read J D Pay hU₂ hW₂ hDW hDiv hUW hPay hS hK
  have hβ : β^2<1 := (physical_gain hp).2.2
  have hU : ContDiff ℝ 2 U := actual_C2 μ hβ e
  have hφ : ContDiff ℝ 2 φ :=
    VisitImpulseNativeFullLog.smooth C hr.1 hr.2 t x i.val l j μ hβ e
  have hV : ContDiff ℝ 1 V :=
    VisitImpulseNativeRawVelocity.smooth C hr.1 hr.2 t x i.val l j
  have hW : Differentiable ℝ W :=
    (putPair j).differentiable.comp (hV.differentiable one_ne_zero)
  obtain ⟨hLaw,hZ⟩ := VisitImpulseNativeDeltaFibre.full_raw_source μ C.p1 ζ hs hp
  change L=law (volume : Measure (Tape C)) U at hLaw
  change Integrable (fun y=>Real.exp (-U y)) (volume : Measure (Tape C)) at hZ
  have hPay₀ (y : Tape C) : fderiv ℝ φ y (V₀ y)=Pay y :=
    VisitImpulseNativeSignedAlgebra.payoff C u μ x i a ζ (s:=s) hp hu y
  have hI₀ : Integrable (fun y=>fderiv ℝ φ y (V₀ y)) L :=
    hPay.congr (ae_of_all _ fun y=>(hPay₀ y).symm)
  have hS₀ (y : Tape C) : velocity read U K y=S₀ y :=
    VisitImpulseNativeSignedAlgebra.lifted_skew C hr.1 hr.2 x i a μ hβ ζ s y
  have hS' : Integrable (fun y=>fderiv ℝ φ y (velocity read U K y)) L :=
    hS.congr (ae_of_all _ fun y=>congrArg (fderiv ℝ φ y) (hS₀ y).symm)
  have hSplit (y : Tape C) : V₀ y+S₀ y=W y := by
    change putPair j (V y-S y)+putPair j (S y)=putPair j (V y)
    rw [←map_add,sub_add_cancel]
  have hD (y : Tape C) : deriv (fun τ=>J τ y) t=
      fderiv ℝ φ y (V₀ y+S₀ y)+fderiv ℝ U y (W y)-divergence W y := by
    rw [hSplit]
    exact (VisitImpulseNativeRawRate.pointwise C u μ x i a ζ (s:=s) hp y
      (hV.differentiable one_ne_zero y)).deriv
  rw [hLaw] at hU₂ hW₂ hDW hDiv hUW hS' hI₀ hK
  have hCut := cancels (volume : Measure (Tape C)) read U φ K
    (hU.of_le (by norm_num)) hφ (VisitImpulseFullArrayCurrent.smooth C hr.1 hr.2 x i.val l j)
    (VisitImpulseFullArrayCurrent.antisym C hr.1 hr.2 x i.val l j) hZ hS' hK
  have hCut' : (∫ y,fderiv ℝ φ y (S₀ y) ∂law (volume : Measure (Tape C)) U)=0 := by
    simpa only [hS₀] using hCut
  have hSL : Integrable (fun y=>fderiv ℝ φ y (S₀ y)) (law (volume : Measure (Tape C)) U) := hLaw ▸ hS
  have hMean := mean_conversion (volume : Measure (Tape C)) U φ (hU.differentiable (by norm_num))
    W V₀ S₀ hW (fun y=>deriv (fun τ=>J τ y) t) hZ hU₂ hW₂ hDW hDiv hUW hI₀ hSL hCut'
    (ae_of_all _ hD)
  rw [hLaw,←integral_congr_ae (ae_of_all _ hPay₀)]
  exact hMean

end
end ColdStartV13.VisitImpulseNativeSignedClock
#print axioms ColdStartV13.VisitImpulseNativeSignedClock.at_clock
