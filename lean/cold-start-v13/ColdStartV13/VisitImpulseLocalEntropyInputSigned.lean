import ColdStartV13.VisitImpulseLocalObservedContribution
import ColdStartV13.VisitImpulseLocalDeltaGMeas
import ColdStartV13.VisitImpulseLocalEntropyInputPrimitive

/-! Exact fibre primitive in terms of separate named score and trajectory, with the original conditional tape. -/
namespace ColdStartV13.VisitImpulseLocalEntropyInputBridge
open Set MeasureTheory InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientZeroSkewOrbit ColdStartV13.VisitImpulseNativeDeltaColumn
open ColdStartV13.VisitImpulseLocalLeadingClock ColdStartV13.VisitImpulseLocalSkewTest
open ColdStartV13.VisitImpulseNativeTypedCovector ColdStartV13.VisitImpulseNativeDeltaFibre
open ColdStartV13.VisitImpulseLocalClockContributionBorel ColdStartV13.VisitFreshFittedClock
open ColdStartV13.VisitTerminalCharts
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E

def nativeScore (C:Data d) (μ:Measure E) (ζ:Reduction C.p C.H) (s p:ℝ)
    (j:Fin (size C.p C.H)) (y:Tape C):E :=
  let β:=gain p
  let e:=full β (retained C.p C.H ζ s)
  (s*reduced C.p C.H ζ j) • z μ β (normalizedRead β e y)

def trajectory (C:Data d) (μ:Measure E) (x:E)
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) (s p:ℝ)
    (y:Tape C) (t:ℝ):E :=
  let l:=List.ofFn a.2
  let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  let j:=nodeSlot C i a
  let X:=center C.frame x i.val l y
  let W:=VisitImpulseFullArrayPair.pair (d:=d) j y
  let S:=nativeScore C μ ζ s p j y
  let J:=velocity C X hr.1 hr.2 W-skewScore C hr.1 hr.2 X W S
  delta C hr.1 hr.2 X true t W J

theorem time_cont (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (X:E) (W J:Z):
    Continuous (fun t:ℝ=>delta C hr hr1 X true t W J):=by
  let B:ℝ→(ℝ×(E×Z))×Z:=fun t=>((t,X,W),J)
  have h₁:Continuous (fun t:ℝ=>t):=continuous_id
  have h₂:Continuous (fun _:ℝ=>(X,W)):=continuous_const
  have h₃:Continuous (fun _:ℝ=>J):=continuous_const
  have hB:Continuous B:=(h₁.prodMk h₂).prodMk h₃
  let D:((ℝ×(E×Z))×Z)→E:=fun y=>delta C hr hr1 y.1.2.1 true y.1.1 y.1.2.2 y.2
  have hD:Continuous D:=VisitImpulseLocalDeltaGMeas.delta_cont C hr hr1
  have hDB:Continuous (D ∘ B):=hD.comp hB
  exact hDB.congr (fun _=>rfl)

theorem trajectory_cont (C:Data d) (μ:Measure E) (x:E)
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) (s p:ℝ) (y:Tape C):
    Continuous (trajectory C μ x i a ζ s p y):=by
  let l:=List.ofFn a.2
  let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  let j:=nodeSlot C i a
  let X:=center C.frame x i.val l y
  let W:=VisitImpulseFullArrayPair.pair (d:=d) j y
  let S:=nativeScore C μ ζ s p j y
  let J:=velocity C X hr.1 hr.2 W-skewScore C hr.1 hr.2 X W S
  exact time_cont C hr.1 hr.2 X W J

theorem pointwise_named (C:Data d) (μ:Measure E) (x:E)
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) (s p:ℝ) (y:Tape C)
    (t:ℝ) (ht:t∈Icc (0:ℝ) 1):
    payoff C μ x i a ζ s p t y=
      inner ℝ (nativeScore C μ ζ s p (nodeSlot C i a) y) (trajectory C μ x i a ζ s p y t):=
  pointwise_time C μ x i a ζ s p y t ht

theorem prefix_eq (C:Data d) (μ:Measure E) (x:E)
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) (s p:ℝ) (y:Tape C):
    (∫t in (0:ℝ)..1,payoff C μ x i a ζ s p t y)=
      inner ℝ (nativeScore C μ ζ s p (nodeSlot C i a) y) (∫t in (0:ℝ)..1,trajectory C μ x i a ζ s p y t) :=by
  let q:E→L[ℝ] ℝ:=innerSL ℝ (nativeScore C μ ζ s p (nodeSlot C i a) y)
  let F:ℝ→E:=trajectory C μ x i a ζ s p y
  let P:ℝ→ℝ:=fun t=>payoff C μ x i a ζ s p t y
  have hF:Continuous F:=trajectory_cont C μ x i a ζ s p y
  have hP:∀t∈Icc (0:ℝ) 1,P t=q (F t):=pointwise_named C μ x i a ζ s p y
  change (∫t in (0:ℝ)..1,P t)=q (∫t in (0:ℝ)..1,F t)
  exact interval_pair q F P hF hP

theorem signed_repack (C:Data d) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ]
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) (s:ℝ) (x:E) (p:ℝ):
    signedRead C Λ i a ζ s x p =
      ∫y,inner ℝ (nativeScore C (Λ.condKernel x) ζ s p (nodeSlot C i a) y)
        (∫t in (0:ℝ)..1,trajectory C (Λ.condKernel x) x i a ζ s p y t)
        ∂VisitImpulseNativeTypedCovector.law C (Λ.condKernel x) ζ s p:=rfl

theorem signed_eq (C:Data d) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ]
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) (s:ℝ) (x:E) (p:ℝ):
    signedRead C Λ i a ζ s x p =
      ∫y,(∫t in (0:ℝ)..1,payoff C (Λ.condKernel x) x i a ζ s p t y)
        ∂VisitImpulseNativeTypedCovector.law C (Λ.condKernel x) ζ s p:=by
  rw [signed_repack]
  apply integral_congr_ae
  exact ae_of_all _ (fun y=>(prefix_eq C (Λ.condKernel x) x i a ζ s p y).symm)

end
end ColdStartV13.VisitImpulseLocalEntropyInputBridge
#print axioms ColdStartV13.VisitImpulseLocalEntropyInputBridge.time_cont
#print axioms ColdStartV13.VisitImpulseLocalEntropyInputBridge.pointwise_named
#print axioms ColdStartV13.VisitImpulseLocalEntropyInputBridge.prefix_eq
#print axioms ColdStartV13.VisitImpulseLocalEntropyInputBridge.signed_eq
