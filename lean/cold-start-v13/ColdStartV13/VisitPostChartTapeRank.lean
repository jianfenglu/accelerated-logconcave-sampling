import ColdStartV13.VisitTerminalFullArrayPack
import ColdStartV13.VisitFullArithmeticCore
namespace ColdStartV13.VisitPostChartTapeRank
open ColdStartV13.VisitActualTraceSlots ColdStartV13.VisitNativeTraceSlots
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.VisitProjectionWeights
open ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.Precision
open private preparationBudget from ColdStartV13.VisitFullArithmeticCore
noncomputable section
theorem card (p h:ℕ) : VisitTerminalAllLabels.size p h≤physicalCount p h := by
  let R : N p h→Fin (physicalCount p h) := fun w=>⟨(pickSlot (h+1) (key w)).val,picked_val_lt (present w)⟩
  have hi : Function.Injective R := fun x y he=>key_injective (picked_val_inj (present x) (present y) (congrArg (fun t : Fin (physicalCount p h)=>t.val) he))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective R hi
theorem scheduled {A K s:ℕ} (hA:90≤A) (hK:16≤K) (hdy:K=2^s) (hcut:A^2≤K) :
    (M (s*A) (K/2-1):ℝ)≤(2:ℝ)^bits A K s := by
  have hcnt:=preparationBudget (d:=1) hA hK hdy hcut (by decide)
  have hh:=card (s*A) (K/2-1)
  have hk:K/2-1+1=K/2:=by omega
  change VisitTerminalAllLabels.size (s*A) (K/2-1)≤(physicalWeights (s*A) (K/2-1+1)).length+1 at hh
  rw [hk] at hh
  have hM : M (s*A) (K/2-1)≤n A K^K := by
    change (physicalWeights (s*A) (K/2-1+1)).length+1+VisitTerminalAllLabels.size (s*A) (K/2-1)+1≤_
    rw [hk];dsimp only at hcnt;omega
  have hn:1≤n A K := by unfold n M₀;exact Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega))
  have hpow:1≤(n A K:ℝ)^K := one_le_pow₀ (by exact_mod_cast hn)
  have hq : (n A K:ℝ)^K≤((n A K:ℝ)^K)^(K/4) := le_self_pow₀ hpow (by omega)
  have he:=congrArg Inv.inv (ε₀_dyadic (A:=A) hK hdy)
  simp only [ε₀,q,inv_pow,inv_inv] at he
  exact (show (M (s*A) (K/2-1):ℝ)≤(n A K:ℝ)^K by exact_mod_cast hM).trans (hq.trans_eq he)
end
end ColdStartV13.VisitPostChartTapeRank
#print axioms ColdStartV13.VisitPostChartTapeRank.scheduled



