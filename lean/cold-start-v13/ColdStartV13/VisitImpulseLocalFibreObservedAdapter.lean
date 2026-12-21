import ColdStartV13.VisitImpulseLocalClockRawFields

/-! Small typed coordinate adapters for the genuine local observed
fibre. These pass continuous clock/force maps to the actual chart and
move a tested output derivative to its exact adjoint. -/
namespace ColdStartV13.VisitImpulseLocalFibreObservedAdapter
open MeasureTheory InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitImpulseLocalLeadingClock
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E
local notation "T"=>ℝ×(E×Z)

theorem output {X:Type*} [TopologicalSpace X] (C:Data d)
    {r:ℝ} (hr:0<r) (hr1:r≤1) (t:ℝ) (XW:X→E×Z) (hX:Continuous XW):
    Continuous (fun y=>fderiv ℝ (out C r (XW y).1) (clockRow C hr hr1 (XW y).1 false t (XW y).2)) :=by
  let O:T→(E→L[ℝ]E):=fun b=>fderiv ℝ (out C r b.2.1) (clockRow C hr hr1 b.2.1 false b.1 b.2.2)
  let B:X→T:=fun y=>(t,XW y)
  have hO:Continuous O:=(VisitImpulseLocalClockRawFields.actual C hr hr1).2.1
  have hB:Continuous B:=continuous_const.prodMk hX
  change Continuous (O ∘ B)
  exact hO.comp hB

theorem velocity {X:Type*} [MeasurableSpace X] (C:Data d)
    {r:ℝ} (hr:0<r) (hr1:r≤1) (t:ℝ) (ρ:Measure X) (XW:X→E×Z)
    (hX:AEStronglyMeasurable XW ρ) (J:X→Z) (hJ:AEStronglyMeasurable J ρ):
    AEStronglyMeasurable (fun y=>delta C hr hr1 (XW y).1 false t (XW y).2 (J y)) ρ :=by
  let B:X→T×Z:=fun y=>((t,XW y),J y)
  let D:T×Z→E:=fun b=>delta C hr hr1 b.1.2.1 false b.1.1 b.1.2.2 b.2
  have hD:Continuous D:=(VisitImpulseLocalClockRawFields.actual C hr hr1).2.2
  have hT:AEStronglyMeasurable (fun y:X=>(t,XW y)) ρ:=aestronglyMeasurable_const.prodMk hX
  have hB:AEStronglyMeasurable B ρ:=hT.prodMk hJ
  change AEStronglyMeasurable (D ∘ B) ρ
  exact hD.comp_aestronglyMeasurable hB

theorem scalar_test {X₀:Type*} [NormedAddCommGroup X₀] [InnerProductSpace ℝ X₀] [CompleteSpace X₀]
    (g:ℝ) (z f w:X₀) (Q:X₀→L[ℝ]X₀):
    inner ℝ (g • z) (f-(1/2:ℝ) • Q w)=
      inner ℝ (g • z) f-(1/2:ℝ)*inner ℝ (g • Q.adjoint z) w:=by
  simp only [inner_sub_right,real_inner_smul_right,real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left]

end
end ColdStartV13.VisitImpulseLocalFibreObservedAdapter
#print axioms ColdStartV13.VisitImpulseLocalFibreObservedAdapter.output
#print axioms ColdStartV13.VisitImpulseLocalFibreObservedAdapter.velocity
#print axioms ColdStartV13.VisitImpulseLocalFibreObservedAdapter.scalar_test
