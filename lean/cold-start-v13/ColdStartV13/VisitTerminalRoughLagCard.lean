import ColdStartV13.VisitPostChartTapeRank
import ColdStartV13.VisitTerminalRoughLagPolynomial

namespace ColdStartV13.VisitTerminalRoughLagCard
open ColdStartV13.VisitActualTraceSlots ColdStartV13.VisitNativeTraceSlots
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.VisitProjectionWeights
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.Precision
open ColdStartV13.ClockScheduledHstarPrice (Data)
open private preparationBudget from ColdStartV13.VisitFullArithmeticCore
noncomputable section

/-- Before converting to the common dyadic scale, the original full tagged
tape has at most q⁻¹ slots. In particular both selected local rows and the
literal root row are covered without a radius/minimum-edge penalty. -/
theorem scheduled {A K s:ℕ} (hA:90≤A) (hK:16≤K) (hdy:K=2^s) (hcut:A^2≤K) :
    (M (s*A) (K/2-1):ℝ)≤(q A K)⁻¹ := by
  have hcnt:=preparationBudget (d:=1) hA hK hdy hcut (by decide)
  have hh:=VisitPostChartTapeRank.card (s*A) (K/2-1)
  have hk:K/2-1+1=K/2:=by omega
  change VisitTerminalAllLabels.size (s*A) (K/2-1)≤(physicalWeights (s*A) (K/2-1+1)).length+1 at hh
  rw [hk] at hh
  have hM : M (s*A) (K/2-1)≤n A K^K := by
    change (physicalWeights (s*A) (K/2-1+1)).length+1+VisitTerminalAllLabels.size (s*A) (K/2-1)+1≤_
    rw [hk];dsimp only at hcnt;omega
  rw [q,inv_inv]
  exact_mod_cast hM
/-- The actual root and both local selected output labels are a subset of
the tagged array, and the same q⁻¹ bound applies to their precise type. -/
theorem labels {A K s:ℕ} (hA:90≤A) (hK:16≤K) (hdy:K=2^s) (hcut:A^2≤K) :
    (Fintype.card (Ix (s*A) (K/2-1)):ℝ)≤(q A K)⁻¹ := by
  have h : Fintype.card (Ix (s*A) (K/2-1)) ≤ M (s*A) (K/2-1) :=
    by simpa only [Fintype.card_fin] using
      (Fintype.card_le_of_injective (slot (p:=s*A) (h:=K/2-1)) slot_inj)
  exact (show (Fintype.card (Ix (s*A) (K/2-1)):ℝ)≤M (s*A) (K/2-1) by exact_mod_cast h).trans
    (scheduled hA hK hdy hcut)


/-- Both concrete label types used by the original terminal stack are
within the q⁻² aggregation bound. The shorter type consists of the
literal root plus one joint W/G mark per visited node. -/
theorem actual {d:ℕ} (C:Data d) :
    let h:=C.H-1
    (M C.p h:ℝ)≤C.q⁻¹ ∧
    (Fintype.card (Option (N C.p h)):ℝ)≤(C.q⁻¹)^2 ∧
    (Fintype.card (Ix C.p h):ℝ)≤(C.q⁻¹)^2 := by
  intro h
  have hA : 90≤C.A := by have H:=C.hA; omega
  have ht : (Fintype.card (Ix C.p h):ℝ)≤C.q⁻¹ := labels hA C.k16 rfl C.cut
  have hb : 1≤C.q⁻¹ := (by norm_num : (1:ℝ)≤2).trans
    (VisitTerminalRoughLagPolynomial.qInv_ge_two C)
  have sq : C.q⁻¹≤(C.q⁻¹)^2 := le_self_pow₀ hb (by decide)
  let i : Option (N C.p h)→Ix C.p h := Option.map Sum.inl
  have c : (Fintype.card (Option (N C.p h)):ℝ)≤Fintype.card (Ix C.p h) := by
    exact_mod_cast (Fintype.card_le_of_injective i (Option.map_injective Sum.inl_injective))
  exact ⟨scheduled hA C.k16 rfl C.cut,c.trans (ht.trans sq),ht.trans sq⟩
end
end ColdStartV13.VisitTerminalRoughLagCard

#print axioms ColdStartV13.VisitTerminalRoughLagCard.scheduled

#print axioms ColdStartV13.VisitTerminalRoughLagCard.labels

#print axioms ColdStartV13.VisitTerminalRoughLagCard.actual
