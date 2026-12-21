import ColdStartV13.VisitActualFixedAncestralThird
import ColdStartV13.VisitSpareTranslation
import ColdStartV13.VisitCertifiedPairColumn
import ColdStartV13.VisitNativeTraceReinsertion
import ColdStartV13.VisitAncestralStack
namespace ColdStartV13.VisitActualSpareTranslation
open ColdStartV13.VisitSpareTranslation ColdStartV13.VisitCertifiedPairColumn
open ColdStartV13.VisitFixedAncestralStack ColdStartV13.VisitNativeFixedPosition
open Set MeasureTheory ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitAncestralStack ColdStartV13.VisitNativeTraceReinsertion
open ColdStartV13.VisitActualTraceSlots ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitTraceExtension
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitArrayConditioning ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.GainActualForwardClock ColdStartV13.GibbsCurvature ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.VisitFiniteRayEnvelope ColdStartV13.VisitLocalReadoutGrowth
open ColdStartV13.VisitStackPriceCalculus ColdStartV13.VisitStackThirdCalculus
open scoped NNReal BigOperators
noncomputable section
set_option maxHeartbeats 1000000

/-- On the full tagged array, the omitted rows (in particular the original
spare) are left untouched by both directions of the actual ancestry chart.
The observation equation is for the literal non-independent X,Z,W,G supplied
by the physical phase and all proper ancestors, not arbitrary replacement
regularity assumptions. -/
theorem actual_native_ancestral_chart_third_price {d A K s : ℕ} {κ : ℝ}
    (hA : 90 ≤ A) (hK : 16 ≤ K) (hdy : K = 2^s) (hCut : A^2 ≤ K)
    {U : Space d → ℝ} (hk : 1 ≤ κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : Space d) (hmode : ∀ x, U x₀ ≤ U x) (depth nw : ℕ)
    (i : Clock (s*A)) (hi : i ∈ rootIndices (s*A)) (l : List (Clock (s*A)))
    (hn : l.length ≤ nw) (hd : l.length ≤ depth) :
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hA hK hdy hCut).1
    let r := slots depth nw i l hn
    let M := dim (s*A) depth nw
    ∃ C : (Space d × ArraySpace M d) ≃ (Space d × ArraySpace M d),
      ContDiff ℝ 3 C ∧ ContDiff ℝ 3 C.symm ∧
      (PricedThird C ∧ Priced C.symm) ∧
      (∀ y,(C y).1=y.1) ∧
      (∀ k, k ∉ r.rows → ∀ y, peek k (C y) = peek k y ∧ peek k (C.symm y) = peek k y) ∧
      (∀ y, peek (Fin.last (physicalCount (s*A) depth+nw)) (C y) =
        peek (Fin.last (physicalCount (s*A) depth+nw)) y) ∧
      (∀ y v,C (y+atom (Fin.last (physicalCount (s*A) depth+nw)) v)=C y+atom (Fin.last (physicalCount (s*A) depth+nw)) v) ∧
      (∀ g₁ g₂ (z : Input (s*A) (depth+1) d) y,
        C (write r y (rawTrace g₁ g₂ i z l)) = write r y (obsTrace F hp g₁ g₂ i z l hd)) ∧ AllGain F depth nw C := by
  intro F hp r M
  obtain ⟨e,_,he,hei,_,⟨heF,heI,_⟩,hPos,hobs⟩ := VisitFixedAncestralStack.actual_ancestral_stack_third_price hA hK hdy hCut hk hSC hU hLip x₀ hmode depth i l hd
  have hr : r.rows.Nodup := slots_nodup i hi l hn hd
  have hj := parallelChart_jets r.pack r.fill (pack_fill r hr) e he hei
  have hlF := parallel_priced_third r.pack r.fill (pack_fill r hr) e heF
  have hlI := (parallel_priced r.pack r.fill (pack_fill r hr) e heF.price heI).2
  refine ⟨chart r hr e,hj.1,hj.2,⟨hlF,hlI⟩,chart_fixed r hr e hPos,fun k hh y => chart_off r hr e k hh y,?_,?_,?_,from_chart F depth nw (chart r hr e) hp hlF hlI hj.2⟩
  · intro y
    exact (chart_off r hr e _ (spare_not_used i hi l hn hd) y).1
  · exact chart_atom r hr e _ (spare_not_used i hi l hn hd)
  · intro g₁ g₂ z y
    rw [chart_write, (hobs g₁ g₂ z).1]

/-- Endpoint local two-coordinate observation, with its arbitrary genuine
continuous cube clock and all real ancestors, in the full native tape. -/
theorem actual_native_endpoint_chart_third_price {d A K s : ℕ} {κ : ℝ}
    (hA : 90 ≤ A) (hK : 16 ≤ K) (hdy : K = 2^s) (hCut : A^2 ≤ K)
    {U : Space d → ℝ} (hk : 1 ≤ κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : Space d) (hmode : ∀ x, U x₀ ≤ U x) (depth nw : ℕ)
    (i : Clock (s*A)) (hi : i ∈ rootIndices (s*A)) (j : Clock (s*A)) (l : List (Clock (s*A)))
    (hn : l.length+1 ≤ nw) (hd : l.length+1 ≤ depth) (u : UBox) :
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hA hK hdy hCut).1
    let w := rayAt i l (Nat.le_of_succ_le hd)
    let r := slots depth nw i (j::l) hn
    let M := dim (s*A) depth nw
    ∃ C : (Space d × ArraySpace M d) ≃ (Space d × ArraySpace M d),
      ContDiff ℝ 3 C ∧ ContDiff ℝ 3 C.symm ∧
      (PricedThird C ∧ Priced C.symm) ∧
      (∀ y,(C y).1=y.1) ∧
      (∀ k, k ∉ r.rows → ∀ y, peek k (C y) = peek k y ∧ peek k (C.symm y) = peek k y) ∧
      (∀ y, peek (Fin.last (physicalCount (s*A) depth+nw)) (C y) =
        peek (Fin.last (physicalCount (s*A) depth+nw)) y) ∧
      (∀ y v,C (y+atom (Fin.last (physicalCount (s*A) depth+nw)) v)=C y+atom (Fin.last (physicalCount (s*A) depth+nw)) v) ∧
      (∀ g₁ g₂ (z : Input (s*A) (depth+1) d) y,
        C (write r y (rawTrace g₁ g₂ i z l,actualW w z,actualG g₁ g₂ w z)) =
          write r y (obsTrace F hp g₁ g₂ i z l (Nat.le_of_succ_le hd),actualLocalReadout F g₁ g₂ w u z)) ∧ AllGain F depth nw C := by
  intro F hp w r M
  obtain ⟨e,he,hei,⟨heF,heI⟩,hPos,hobs⟩ := VisitFixedAncestralStack.actual_endpoint_stack_third_price hA hK hdy hCut hk hSC hU hLip x₀ hmode depth i l (Nat.le_of_succ_le hd) u
  have hr : r.rows.Nodup := slots_nodup i hi (j::l) hn hd
  have hj := parallelChart_jets r.pack r.fill (pack_fill r hr) e he hei
  have hlF := parallel_priced_third r.pack r.fill (pack_fill r hr) e heF
  have hlI := (parallel_priced r.pack r.fill (pack_fill r hr) e heF.price heI).2
  refine ⟨chart r hr e,hj.1,hj.2,⟨hlF,hlI⟩,chart_fixed r hr e hPos,fun k hh y => chart_off r hr e k hh y,?_,?_,?_,from_chart F depth nw (chart r hr e) hp hlF hlI hj.2⟩
  · intro y
    exact (chart_off r hr e _ (spare_not_used i hi (j::l) hn hd) y).1
  · exact chart_atom r hr e _ (spare_not_used i hi (j::l) hn hd)
  · intro g₁ g₂ z y
    exact (chart_write r hr e y _).trans (congrArg (write r y) (hobs g₁ g₂ z))
end
end ColdStartV13.VisitActualSpareTranslation
#print axioms ColdStartV13.VisitActualSpareTranslation.actual_native_ancestral_chart_third_price
#print axioms ColdStartV13.VisitActualSpareTranslation.actual_native_endpoint_chart_third_price

