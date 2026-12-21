import ColdStartV13.VisitImpulseNativeExactClockInput

namespace ColdStartV13.VisitEdropActualPhysicalColumn
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitActualTraceSlots ColdStartV13.VisitProjectionWeights
open ColdStartV13.VisitNativeTraceSlots
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitSpareAttenuation
open ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitOuterArithmetic ColdStartV13.ComparisonPhysicalDraws
noncomputable section
variable {p h : ℕ}

/-- The literal padded coordinate at each original physical list index
still has coefficient s times the named comparison weight (even though
only its e-coordinate, not the auxiliary or spare bank, is read). -/
theorem coefficient (g₁ g₂ : ℝ) (j : Fin (physicalWeights p (h+1)).length) :
    let ws := physicalWeights p (h+1)
    let k : Fin (paddedRows p (h+1) (size p h) g₁ g₂).length :=
      ⟨j.val+1,by simp only [paddedRows,List.length_cons,List.length_append,List.length_map,List.length_replicate]; omega⟩
    paddedCoeff p (h+1) (size p h) g₁ g₂ k =
      sampleLength (1/16) g₁ g₂*(ws.get j).2 := by
  intro ws k
  let s := sampleLength (1/16) g₁ g₂
  have hGet : (paddedRows p (h+1) (size p h) g₁ g₂)[j.val+1]? =
      some (paddedCoeff p (h+1) (size p h) g₁ g₂ k) :=
    List.getElem?_eq_getElem k.isLt
  have hWeight : (paddedRows p (h+1) (size p h) g₁ g₂)[j.val+1]? =
      some (s*(ws.get j).2) := by
    let xs := s :: (ws.map fun a=>s*a.2)
    have hLt : j.val+1<xs.length := by
      simp only [xs,List.length_cons,List.length_map]
      exact Nat.add_lt_add_right j.isLt 1
    change (xs++List.replicate (size p h) 0)[j.val+1]?=_
    rw [List.getElem?_append_left hLt]
    change (ws.map fun a=>s*a.2)[j.val]?=_
    have hAt : ws[j.val]?=some (ws.get j) :=
      List.getElem?_eq_getElem (show j.val<ws.length from j.isLt)
    rw [List.getElem?_map,hAt]
    exact Option.map_some (ws.get j) (fun a : WeightedPath p=>s*a.2)
  exact Option.some.inj (hGet.symm.trans hWeight)

/-- Exact original full e axis at a real internal G node. The returned
index is the original physical label in the actual comparison list. -/
theorem actual (g₁ g₂ : ℝ) (w : N p h) :
    let ws := physicalWeights p (h+1)
    let A := (paddedRows p (h+1) (size p h) g₁ g₂).length
    let ζ : Fin A→ℝ := fun _=>1
    let eqn : A+1=M p h := congrArg (·+1) (paddedRows_length p (h+1) (size p h) g₁ g₂)
    let e := fun a : Fin (M p h)=>spareCompletion
      (reduced (paddedCoeff p (h+1) (size p h) g₁ g₂) ζ) (a.cast eqn.symm)
    ∃ j : Fin ws.length,(ws.get j).1=key w ∧ e (slot (some (.inr w))) =
      sampleLength (1/16) g₁ g₂*(ws.get j).2 := by
  intro ws A ζ eqn e
  obtain ⟨hj,hName⟩ := pickSlot_exact (present w)
  let j : Fin ws.length := ⟨(pickSlot (h+1) (key w)).val-1,hj⟩
  let k : Fin A := ⟨j.val+1,by
    have lin := j.isLt
    change j.val+1 < (paddedRows p (h+1) (size p h) g₁ g₂).length
    rw [paddedRows_length]
    change j.val < (physicalWeights p (h+1)).length at lin
    omega⟩
  have hpos := picked_val_pos (H:=h+1) (key w)
  have hk : (slot (some (.inr w))).cast eqn.symm=k.castSucc := by
    apply Fin.ext
    change (pickSlot (h+1) (key w)).val=(pickSlot (h+1) (key w)).val-1+1
    omega
  refine ⟨j,hName,?_⟩
  change spareCompletion (reduced (paddedCoeff p (h+1) (size p h) g₁ g₂) ζ)
    ((slot (some (.inr w))).cast eqn.symm)=_
  rw [hk,show spareCompletion (reduced (paddedCoeff p (h+1) (size p h) g₁ g₂) ζ) k.castSucc =
    reduced (paddedCoeff p (h+1) (size p h) g₁ g₂) ζ k from Fin.snoc_castSucc _ _ k]
  change 1*paddedCoeff p (h+1) (size p h) g₁ g₂ k=_
  rw [one_mul]
  exact coefficient g₁ g₂ j

end
end ColdStartV13.VisitEdropActualPhysicalColumn
#print axioms ColdStartV13.VisitEdropActualPhysicalColumn.coefficient
#print axioms ColdStartV13.VisitEdropActualPhysicalColumn.actual
