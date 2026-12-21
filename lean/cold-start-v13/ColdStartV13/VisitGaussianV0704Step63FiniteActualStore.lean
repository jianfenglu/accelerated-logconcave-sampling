import ColdStartV13.VisitGaussianV0704Step35FixedHistoryIndex
import ColdStartV13.VisitGaussianV0704NativeStoreAddress
import ColdStartV13.VisitGaussianV0704NativeOutputOrdinal

open private ColdStartV13.VisitGaussianV0704Step34CursorTrace.native_layout
  from ColdStartV13.VisitGaussianV0704Step34CursorTrace
open private ColdStartV13.VisitGaussianV0704Step35FixedHistoryIndex.unique_by_path
  from ColdStartV13.VisitGaussianV0704Step35FixedHistoryIndex
namespace ColdStartV13.VisitGaussianV0704Step63FiniteActualStore
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitNoisePathTrace
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeLayout
open ColdStartV13.VisitGaussianOffTreeLive (Ready)
open ColdStartV13.VisitGaussianV0704Step14CoupledImpulse
open ColdStartV13.VisitGaussianV0704Step20WeightedIndex
open ColdStartV13.VisitGaussianV0704Step17FixedTrace (Entry)
open ColdStartV13.VisitGaussianV0704Step34CursorTrace (Tracked)
open ColdStartV13.VisitGaussianV0704Step62ActualSavedForce (used)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianSupply
noncomputable section
variable {d : ℕ}
local notation "E" => Space d

/-- Any actual tracked call present throughout the original forest
has one fixed index. It is enough to use the temporary zero-realization
layout as a deterministic key because both layouts agree pointwise.
This lemma does not turn any state/noise into the zero realization. -/
theorem locate (C : Data d) (B : ClockBank d) (g : Vec d→Vec d)
    (X P : E) (t : ℕ) (g₁ g₂ : ℝ) {b k : ℕ}
    (V : Tracked C P t g₁ g₂ b k)
    (h : ∀ w, (⟨k,b,V.run w⟩ : Entry C)∈
      forest C B g (CNoise C P t g₁ g₂ w) X (CRoot C P t g₁ g₂ w)) :
    ∃ j : I C B,∀ w,entryAt C B g (CNoise C P t g₁ g₂ w) X (CRoot C P t g₁ g₂ w) j=
      ⟨k,b,V.run w⟩ := by
  let w₀ : Realization d := fun _=>0
  let n := CNoise C P t g₁ g₂
  let z := CRoot C P t g₁ g₂
  obtain ⟨j,h₀⟩:=VisitGaussianV0704Step38FixedChildIndex.index_of_mem C B g (n w₀) X (z w₀) (h w₀)
  refine ⟨j,?_⟩
  intro w
  have A := at_label C B g (n w) X (z w) j
  have B₀ := at_label C B g (n w₀) X (z w₀) j
  rw [h₀] at B₀
  have he : label (entryAt C B g (n w) X (z w) j)=label ⟨k,b,V.run w⟩ :=
    A.trans (B₀.symm.trans ((ColdStartV13.VisitGaussianV0704Step34CursorTrace.native_layout V w₀).trans
      (ColdStartV13.VisitGaussianV0704Step34CursorTrace.native_layout V w).symm))
  exact ColdStartV13.VisitGaussianV0704Step35FixedHistoryIndex.unique_by_path C B g (n w) X (z w) (List.get_mem _ _) (h w) (congrArg Layout.path he)

end
end ColdStartV13.VisitGaussianV0704Step63FiniteActualStore
#print axioms ColdStartV13.VisitGaussianV0704Step63FiniteActualStore.locate
