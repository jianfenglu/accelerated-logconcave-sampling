import ColdStartV13.VisitImpulseLocalSignedObservables
import ColdStartV13.VisitImpulseNativeMixedBill

namespace ColdStartV13.VisitEdropLocalClockPayoff
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitImpulseNativeTypedCovector ColdStartV13.VisitImpulseNativeTrueAvSource
open ColdStartV13.VisitCoefficientRetainedRows
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def inp (C : Data d) (u : C.ClockChoice) (μ : Measure X) (x : X)
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (s p : ℝ) (y : Raw C) : ℝ :=
  input C μ ζ s p (nodeSlot C i a) y
    (WithLp.ofLp (VisitImpulseNativeDeltaEnergy.delta C u μ x i a false ζ s p y))

def lagTerm (C : Data d) (u : C.ClockChoice) (μ : Measure X) (x : X)
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (s p : ℝ) (y : Raw C) : ℝ :=
  lag C u μ x i a ζ s p y
    (WithLp.ofLp (VisitImpulseNativeDeltaEnergy.delta C u μ x i a false ζ s p y))

/-- Both covectors act on exactly the same physical Δ at the same
unrefreshed observation. Only the outside-support length is totalized. -/
theorem pointwise (C : Data d) (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (x : X) (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H)
    {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (w : ℝ) (y : Raw C) :
    VisitImpulseNativeTrueAvSignedClock.payoff C u Λ i a ζ (((s,x),w),y) =
      inp C u (Λ.condKernel x) x i a ζ s (max 10 w) y+
      lagTerm C u (Λ.condKernel x) x i a ζ s (max 10 w) y := by
  unfold VisitImpulseNativeTrueAvSignedClock.payoff inp lagTerm
  dsimp only
  rw [sRead_eq ((s,x),w) hs]
  rfl

/-- Absolute lag is the exact same native cross tested and paid by the
quantitative all-clocks lemma. No pointwise conditional upper price is
substituted for the measure defining the cross. -/
theorem lag_abs (C : Data d) (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (x : X) (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (s p : ℝ) :
    (∫⁻ y,ENNReal.ofReal |lagTerm C u (Λ.condKernel x) x i a ζ s p y|
      ∂law C (Λ.condKernel x) ζ s p)=
      VisitImpulseNativeMixedBill.cross C u Λ x i a ζ s p := by
  rfl

end
end ColdStartV13.VisitEdropLocalClockPayoff
#print axioms ColdStartV13.VisitEdropLocalClockPayoff.pointwise
#print axioms ColdStartV13.VisitEdropLocalClockPayoff.lag_abs
