import ColdStartV13.VisitImpulseNativeDeltaEnergy
import ColdStartV13.VisitImpulseNativeTrueAvSource
import ColdStartV13.VisitTerminalCharts
import ColdStartV13.VisitImpulseLocalSelectedBudget

open Set MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitImpulseNativeTypedCovector
open ColdStartV13.VisitImpulseNativeTrueAvSource ColdStartV13.VisitTerminalCharts
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "E" => V (Fin d)
local notation "Tape" => Raw

namespace ColdStartV13.VisitImpulseNativeTrueAvSignedClock
def payoff (C : Data d) (u : C.ClockChoice) (Λ : Measure (X × X)) [IsProbabilityMeasure Λ]
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (z : Param d × Raw C) : ℝ :=
  let x := z.1.1.2
  let μ := Λ.condKernel x
  let s := sRead z.1
  let p := pRead z.1
  let j := nodeSlot C i a
  let y := z.2
  let D := WithLp.ofLp (VisitImpulseNativeDeltaEnergy.delta C u μ x i a false ζ s p y)
  input C μ ζ s p j y D + lag C u μ x i a ζ s p y D

end ColdStartV13.VisitImpulseNativeTrueAvSignedClock

namespace ColdStartV13.VisitImpulseLocalEntropyInputBridge
def clockChoice (C:Data d) (t:ℝ):C.ClockChoice :=
  fun _ _=>⟨clip 1 t,clip_mem (by norm_num) t⟩

def payoff (C:Data d) (μ:Measure E) (x:E)
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) (s p t:ℝ) (y:Tape C):ℝ :=
  input C μ ζ s p (nodeSlot C i a) y
    (WithLp.ofLp (VisitImpulseNativeDeltaEnergy.delta C (clockChoice C t) μ x i a false ζ s p y))
end ColdStartV13.VisitImpulseLocalEntropyInputBridge

namespace ColdStartV13.VisitImpulseLocalEntropyInputSelected
open ColdStartV13.VisitImpulseLocalClockSelectedSum ColdStartV13.VisitImpulseLocalEntropyInputBridge
def tested (C:Data d) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ]
    (ζ:Reduction C.p C.H) (s:ℝ) (x:E) (p:ℝ):ℝ :=
  ∑ j:Selected C, ∫ t in Ioc (0:ℝ) 1,
    ∫ y,payoff C (Λ.condKernel x) x j.1 j.2 ζ s p t y
      ∂VisitImpulseNativeTypedCovector.law C (Λ.condKernel x) ζ s p

end ColdStartV13.VisitImpulseLocalEntropyInputSelected
end
#print axioms ColdStartV13.VisitImpulseNativeTrueAvSignedClock.payoff
#print axioms ColdStartV13.VisitImpulseLocalEntropyInputBridge.clockChoice
#print axioms ColdStartV13.VisitImpulseLocalEntropyInputBridge.payoff
#print axioms ColdStartV13.VisitImpulseLocalEntropyInputSelected.tested
