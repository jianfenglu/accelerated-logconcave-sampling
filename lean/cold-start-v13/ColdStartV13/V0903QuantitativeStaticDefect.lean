import ColdStartV13.VisitImpulseNativeCompactDefectRead

namespace ColdStartV13.V0903QuantitativeStaticDefect
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity ComparisonTableTree
open VisitImpulseNativeCompactDefectRead VisitTerminalFullArrayPack VisitSubarrayCoordinates
open VisitTerminalAllNodeTape VisitImpulseTreeRestriction VisitImpulseCompactClockReads
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
/-- The local static defect is independent of the two length addresses once
the physical row values are fixed. Extend the compact state by inserting
zeros in all omitted padded rows and use the exact restriction theorem. -/
theorem raw_defect_no_length {p : ℕ} {q L : ℝ} (F : Frame p q L X)
    (g₁ g₂ t : ℝ) (w : N p h) (z : State d (M p h)) :
    rawDefect F g₁ g₂ t w z = rawDefect F 0 0 t w z := by
  let i := select (p:=p) (h:=h)
  let y := (keep (d:=d) i).adjoint z.2
  have hk : keep i y=z.2 :=
    DFunLike.congr_fun (keep_coisometry (d:=d) i) z.2
  have hz : compactState (h:=h) (p:=p) z.1 y=z := Prod.ext rfl hk
  have h₁ := VisitImpulseNativeCompactDefectRead.pointwise F g₁ g₂ z.1 t w y
  have h₂ := VisitImpulseNativeCompactDefectRead.pointwise F 0 0 z.1 t w y
  rw [hz] at h₁ h₂
  exact h₁.trans h₂.symm

end
end ColdStartV13.V0903QuantitativeStaticDefect
#assert_standard_axioms ColdStartV13.V0903QuantitativeStaticDefect.raw_defect_no_length
