import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitStackAuxiliaryFullLabels
import ColdStartV13.VisitFullArithmeticCore
import ColdStartV13.ClockScheduledDataCore

namespace ColdStartV13.V0808GainFullCount
open ColdStartV13.VisitStackAuxiliaryFullLabels ColdStartV13.VisitActualTraceSlots
open ColdStartV13.VisitNativeTraceSlots ColdStartV13.VisitProjectionWeights
open ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ClockScheduledHstarPrice (Data)
open private preparationBudget from ColdStartV13.VisitFullArithmeticCore
noncomputable section
private theorem physical_card (p h : ℕ) : size p h≤physicalCount p h := by
  let R : N p h→Fin (physicalCount p h) := fun w=>
    ⟨(pickSlot (h+1) (key w)).val,picked_val_lt (present w)⟩
  have hi : Function.Injective R := fun x y he=>
    key_injective (picked_val_inj (present x) (present y)
      (congrArg (fun t : Fin (physicalCount p h)=>t.val) he))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective R hi

/-- The exact complete physical array has at most q⁻¹ coordinates.
Use the native chronological labels directly, without importing the
probability/entropy graph of the independent coarse-tail receiver. -/
private theorem ambient_card {A K s : ℕ} (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K) :
    (M (s*A) (K/2-1):ℝ)≤(Precision.q A K)⁻¹ := by
  have hcnt := preparationBudget (d:=1) hA hK hdy hcut (by decide)
  have hh := physical_card (s*A) (K/2-1)
  have hk : K/2-1+1=K/2 := by omega
  change size (s*A) (K/2-1)≤(physicalWeights (s*A) (K/2-1+1)).length+1 at hh
  rw [hk] at hh
  have hM : M (s*A) (K/2-1)≤Precision.n A K^K := by
    change (physicalWeights (s*A) (K/2-1+1)).length+1+size (s*A) (K/2-1)+1≤_
    rw [hk]
    dsimp only at hcnt
    omega
  rw [Precision.q,inv_inv]
  exact_mod_cast hM



theorem actual {d : ℕ} (D : Data d) : (M D.p (D.H-1):ℝ)≤D.q⁻¹ := by
  have hA : 90≤D.A := by have h:=D.hA;omega
  exact ambient_card hA D.k16 rfl D.cut

#print axioms actual
#assert_standard_axioms ColdStartV13.V0808GainFullCount.actual
end
end ColdStartV13.V0808GainFullCount
