import ColdStartV13.VisitTerminalRoughRowPrice
import ColdStartV13.VisitTerminalRoughBPPull

namespace ColdStartV13.VisitTerminalRoughBPRowPull
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitCoefficientMaterialAdjoint (residual)
open ColdStartV13.VisitCoefficientLocalBarePoint (nativeBare)
open ColdStartV13.VisitCoefficientLocalEndpoint (localN)
open ColdStartV13.VisitCoefficientInitialEndpoint (scoreN)
open ColdStartV13.VisitCoefficientInitialNativePrice (bareScore)
open ColdStartV13.VisitCoefficientInitialOmega (scoreEnergy)
open ColdStartV13.VisitTerminalNativeTail
open ColdStartV13.VisitTerminalActualUpperLaw
open ColdStartV13.VisitTerminalCalibratedDirect
open scoped ENNReal
noncomputable section

variable {d m : ℕ}
local notation "X" => Space d

/-- Exact numerical row mark on the actual B_p law: the first input is
RoughBPPull on the selected-chart test G (and the literal dimension cast,
if needed); the second connects precisely its native coordinates to the
lag adjoint. This step identifies the old coefficient-theorem integral,
not just an integral on an auxiliary fitted row with a matching norm. -/
theorem local_lag (C:Data d) (u:C.ClockChoice) (Λ:Measure (X×X)) [IsProbabilityMeasure Λ]
    (a:Choice C) (ζ:Reduction C.p C.H) (s p:ℝ)
    (old:Measure (State d (m+1))) (η:Fin m→ℝ)
    {W:Type*}[NormedAddCommGroup W] (M:Block d m→W)
    (view:X→ArraySpace (Total C.p C.H+1) d→State d (m+1)) :
    let β:=precisionGain p
    let b:=full β (retained C.p C.H ζ s)
    let O:=hi (fun x:State d (m+1)=>x.1) (fun x i=>peek i.castSucc x) (peek (Fin.last m)) η p
    let rhs:=fun x=>(sourceRetainedJoint (Λ.condKernel x) (axis β b) β).fst
    (∫⁻ z,ENNReal.ofReal (‖M (O z)‖^2) ∂old.prod (stdGaussian X))=
       (∫⁻ x,∫⁻ y,ENNReal.ofReal (‖M (pack (view x y))‖^2) ∂rhs x ∂Λ.fst) →
    (∀ᵐ x ∂Λ.fst, ∀ᵐ y ∂rhs x, ‖M (pack (view x y))‖^2=∑i,(residual (Λ.condKernel x) β b
        (nativeBare C u a.root a.address a.output .lag x i)
        (localN C u x a.root a.address a.output .lag i) y)^2) →
    (∫⁻ z,ENNReal.ofReal (‖M (O z)‖^2) ∂old.prod (stdGaussian X))=
      actualLocal C u Λ a ζ s p .lag := by
  intro β b O rhs pull nativeRow
  rw [pull,←VisitTerminalRoughRowPrice.local_full_cost C u Λ a ζ s p]
  apply lintegral_congr_ae
  filter_upwards [nativeRow] with x hx
  exact lintegral_congr_ae (hx.mono (fun _ hy=>congrArg ENNReal.ofReal hy))

/-- The identical pull for the original initial row on the same B_p. -/
theorem initial_lag (C:Data d) (t:ℝ) (Λ:Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ:Reduction C.p C.H) (s p:ℝ)
    (old:Measure (State d (m+1))) (η:Fin m→ℝ)
    {W:Type*}[NormedAddCommGroup W] (M:Block d m→W)
    (view:X→ArraySpace (Total C.p C.H+1) d→State d (m+1)) :
    let β:=precisionGain p
    let b:=full β (retained C.p C.H ζ s)
    let O:=hi (fun x:State d (m+1)=>x.1) (fun x i=>peek i.castSucc x) (peek (Fin.last m)) η p
    let rhs:=fun x=>(sourceRetainedJoint (Λ.condKernel x) (axis β b) β).fst
    (∫⁻ z,ENNReal.ofReal (‖M (O z)‖^2) ∂old.prod (stdGaussian X))=
       (∫⁻ x,∫⁻ y,ENNReal.ofReal (‖M (pack (view x y))‖^2) ∂rhs x ∂Λ.fst) →
    (∀ᵐ x ∂Λ.fst, ∀ᵐ y ∂rhs x, ‖M (pack (view x y))‖^2=∑i,(residual (Λ.condKernel x) β b
        (bareScore C t x i) (scoreN C t x i) y)^2) →
    (∫⁻ z,ENNReal.ofReal (‖M (O z)‖^2) ∂old.prod (stdGaussian X))=
      ∫⁻ x,scoreEnergy C t Λ ζ s x p ∂Λ.fst := by
  intro β b O rhs pull nativeRow
  rw [pull,←VisitTerminalRoughRowPrice.initial_full_cost C t Λ ζ s p]
  apply lintegral_congr_ae
  filter_upwards [nativeRow] with x hx
  exact lintegral_congr_ae (hx.mono (fun _ hy=>congrArg ENNReal.ofReal hy))
end
end ColdStartV13.VisitTerminalRoughBPRowPull
#print axioms ColdStartV13.VisitTerminalRoughBPRowPull.local_lag
#print axioms ColdStartV13.VisitTerminalRoughBPRowPull.initial_lag

