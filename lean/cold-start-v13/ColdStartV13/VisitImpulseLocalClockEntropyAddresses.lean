import ColdStartV13.VisitImpulseNativeLagOmega
import ColdStartV13.VisitImpulseLocalSelectedBudget

/-! Identify the selected momentum-clock order with the exact internal
node enumeration used on the original entropy tape. The root and
ancestral prefix are retained literally. -/
namespace ColdStartV13.VisitImpulseLocalClockEntropyAddresses
open Set Finset
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitImpulseLocalClockSelectedSum ColdStartV13.VisitTerminalAllNodeTape
open scoped ENNReal
noncomputable section
variable {d:ℕ}

def asNode (C:Data d) (v:Selected C) : N C.p (C.H-1) :=
  ⟨⟨⟨v.2.1.val,Nat.lt_succ_of_lt v.2.1.isLt⟩,v.1.val,v.2.2⟩,v.2.1.isLt,v.1.property⟩

def asSelected (C:Data d) (v:N C.p (C.H-1)) : Selected C :=
  (VisitImpulseNativeLagOmega.root C v,VisitImpulseNativeLagOmega.address C v)

def equiv (C:Data d) : Selected C ≃ N C.p (C.H-1) where
  toFun := asNode C
  invFun := asSelected C
  left_inv v := by rcases v with ⟨⟨i,hi⟩,⟨⟨k,hk⟩,l⟩⟩; rfl
  right_inv v := by rcases v with ⟨⟨⟨k,hk⟩,i,l⟩,hki,hi⟩; rfl

theorem sum_eq (C:Data d) {R:Type*} [AddCommMonoid R] (F:Selected C→R):
    (∑v,F v)=∑v:N C.p (C.H-1),F (asSelected C v) :=
  (equiv C).symm.sum_comp F |>.symm

theorem card_price (C:Data d) : (Fintype.card (Selected C):ℝ≥0∞)≤ENNReal.ofReal C.q⁻¹ :=by
  rw [Fintype.card_congr (equiv C)]
  exact VisitImpulseNativeLagOmega.card_price C

end
end ColdStartV13.VisitImpulseLocalClockEntropyAddresses
#print axioms ColdStartV13.VisitImpulseLocalClockEntropyAddresses.equiv
#print axioms ColdStartV13.VisitImpulseLocalClockEntropyAddresses.sum_eq
#print axioms ColdStartV13.VisitImpulseLocalClockEntropyAddresses.card_price
