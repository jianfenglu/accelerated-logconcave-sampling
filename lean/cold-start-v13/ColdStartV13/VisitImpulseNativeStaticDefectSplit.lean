import ColdStartV13.VisitImpulseNativeCompactDefectRead

namespace ColdStartV13.VisitImpulseNativeStaticDefectSplit
open Finset MeasureTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitActualTraceSlots ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitImpulseNativeCompactDefectRead ColdStartV13.VisitImpulseRawDefectOrder
open scoped BigOperators
noncomputable section

variable {d p h : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "A" => State d (M p h)
local notation "N₀" => N p h
local notation "Wn" => VisitTerminalAllLabels.size

/-- The same original full-tree list, without reference to order after
the signed local defects have each been evaluated on their own input. -/
theorem descending_sum (f : N₀→ℝ) :
    ((descending (I:=N₀) level).map f).sum = ∑ v : N₀,f v := by
  classical
  let l := descending (I:=N₀) level
  obtain ⟨h_nodup,_,h_all⟩ := descending_correct (I:=N₀) level
  let s : Finset N₀ := ⟨(l : Multiset N₀),h_nodup⟩
  have hs : s=univ := by
    ext v
    constructor
    · intro _; exact mem_univ v
    · intro _
      change v∈l
      exact h_all v
  rw [←hs]
  rfl

theorem pack_spare (z : A) (v : X) :
    pack p h d (z+atom (Fin.last (physicalCount p h+Wn p h)) v)=pack p h d z := by
  let j := Fin.last (physicalCount p h+Wn p h)
  have hRow (w : Ix p h) : getRow w (atom j v)=0 := by
    rw [getRow,peek_atom]
    simp only [show slot w≠j from not_spare w,ite_false]
  have hAtom : pack p h d (atom j v)=0 := by
    refine Prod.ext (Prod.ext rfl (hRow none)) ?_
    funext w
    exact Prod.ext (hRow (some (.inl w))) (hRow (some (.inr w)))
  change pack p h d (z+atom j v)=pack p h d z
  rw [map_add,hAtom,add_zero]

theorem local_spare (F : Frame p q L X) (g₁ g₂ t : ℝ) (w : N₀) (z : A) (v : X) :
    rawDefect F g₁ g₂ t w (z+atom (Fin.last (physicalCount p h+Wn p h)) v)=
      rawDefect F g₁ g₂ t w z := by
  dsimp only [rawDefect]
  rw [pack_spare]

theorem rootRead (z : A) :
    (lift (d:=d) (basis (slot (p:=p) (h:=h) none))).adjoint z.2=
      peek (slot (p:=p) (h:=h) none) z := by
  change (lift (d:=d) (basis (slot (p:=p) (h:=h) none))).adjoint z.2=readBlock _ z.2
  ext a
  rw [basis_adjoint,readBlock_apply]

/-- The root scalar reads only the same old position and original Z,
so the original spare does not affect it either. -/
theorem root_spare (R : X×X→ℝ) (z : A) (v : X) :
    let J := lift (d:=d) (basis (slot (p:=p) (h:=h) none))
    let z' := z+atom (Fin.last (physicalCount p h+Wn p h)) v
    R (z'.1,J.adjoint z'.2)=R (z.1,J.adjoint z.2) := by
  intro J z'
  have hPack : pack p h d z'=pack p h d z := pack_spare z v
  have hx : z'.1=z.1 := congrArg (fun y : B p h d=>y.1.1) hPack
  have hZ : J.adjoint z'.2=J.adjoint z.2 := by
    rw [rootRead z',rootRead z]
    exact congrArg (fun y : B p h d=>y.1.2) hPack
  rw [hx,hZ]

/-- Exact expectation split on the true original static law. Each
local signed defect is evaluated in its recorded tree input before
summing. The hypotheses are literally the native witness output. -/
theorem actual (μ : Measure A) (F : Frame p q L X) (g₁ g₂ : ℝ)
    (D R : A→ℝ) (hD : ∀ z,D z=((descending (I:=N₀) level).map
      (fun w=>rawDefect F g₁ g₂ 1 w z)).sum)
    (hI : ∀ w,Integrable (rawDefect F g₁ g₂ 1 w) μ) (hR : Integrable R μ) :
    (∫ z,D z+R z ∂μ) =
      (∑ w : N₀,∫ z,rawDefect F g₁ g₂ 1 w z ∂μ)+∫ z,R z ∂μ := by
  classical
  have hEq : (fun z=>D z+R z) =
      fun z=>(∑ w : N₀,rawDefect F g₁ g₂ 1 w z)+R z := by
    funext z
    exact congrArg (·+R z) ((hD z).trans (descending_sum _))
  rw [hEq,integral_add (integrable_finsetSum _ (fun w _=>hI w)) hR,
    integral_finsetSum _ (fun w _=>hI w)]

end
end ColdStartV13.VisitImpulseNativeStaticDefectSplit
#print axioms ColdStartV13.VisitImpulseNativeStaticDefectSplit.actual
#print axioms ColdStartV13.VisitImpulseNativeStaticDefectSplit.local_spare
