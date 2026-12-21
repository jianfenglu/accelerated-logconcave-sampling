import ColdStartV13.VisitCoefficientLocalNativeLag
import ColdStartV13.VisitFreshLiteralPair
import ColdStartV13.VisitCoefficientInitialNativeLagRow
import ColdStartV13.VisitTerminalAllVisitChart

namespace ColdStartV13.VisitStackAuxiliaryBPDeckFits
open Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.VisitRootMomentumInverse
open ColdStartV13.VisitController ColdStartV13.Quadrature
open ColdStartV13.VisitTerminalAllVisitChart (zeroGain)
open ColdStartV13.VisitCoefficientLocalPiolaChart (times)
open ColdStartV13.VisitFreshLiteralPair (correction)
open ColdStartV13.VisitGrid ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree
open ColdStartV13.GainActualForwardClock ColdStartV13.ComparisonTableBounds
open scoped BigOperators
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def measurableFibre {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (e : X→E≃E)
    (he : Continuous (fun z : X×E=>e z.1 z.2))
    (hi : Continuous (fun z : X×E=>(e z.1).symm z.2)) (x : X) : E≃ᵐE where
  toEquiv := e x
  measurable_toFun := (he.comp (continuous_const.prodMk continuous_id)).measurable
  measurable_invFun := (hi.comp (continuous_const.prodMk continuous_id)).measurable

def oneClock (C : Data d) : C.ClockChoice := fun _ _=>⟨1,by norm_num⟩

/-- The exact all-node final Φ¹⁰ leaves are the original time-one
false-flag coefficient rows. This equips the identical smooth fibre
with measurability, without selecting another transport or center. -/
theorem at_local (C : Data d) {r : ℝ} (hr : 0<r) (hr1 : r≤1)
    (f : X→(X×X)≃(X×X))
    (hf : Continuous (fun z : X×(X×X)=>f z.1 z.2))
    (hi : Continuous (fun z : X×(X×X)=>(f z.1).symm z.2))
    (hform : ∀x z,f x z=z+correction C.frame hr hr1 zeroGain x z)
    (i : Root C.p) (a : Prefix C.p C.H) :
    VisitCoefficientLocalNativeLag.Matches C hr hr1 false (oneClock C i a)
      (measurableFibre f hf hi) := by
  intro x z
  change f x z=z+correction C.frame hr hr1 (times false (oneClock C i a)) x z
  have he : times false (oneClock C i a)=zeroGain := rfl
  rw [he,hform]

/-- Precisely the same thermal B_c fibre of the full-tree chart, at
v=1 and physical t=1/2, is the matched initial coefficient row. -/
theorem root (C : Data d) (f : X→X≃X)
    (hf : Continuous (fun z : X×X=>f z.1 z.2))
    (hi : Continuous (fun z : X×X=>(f z.1).symm z.2))
    (hform : ∀x z,f x z=z-∑j,primitiveWeight C.p C.p1 1 j •
      C.frame.force (rootRadius C.p j) (C.frame.rootSolve x z j)) :
    VisitCoefficientInitialNativeLag.Matches C (1/2)
      (measurableFibre f hf hi) := by
  intro x z
  change f x z=z-∑j,primitiveWeight C.p C.p1 (2*(1/2:ℝ)) j •
    C.frame.force (rootRadius C.p j) (C.frame.rootSolve x z j)
  rw [show (2*(1/2:ℝ))=1 by norm_num]
  exact hform x z

end
end ColdStartV13.VisitStackAuxiliaryBPDeckFits
#print axioms ColdStartV13.VisitStackAuxiliaryBPDeckFits.at_local
#print axioms ColdStartV13.VisitStackAuxiliaryBPDeckFits.root
