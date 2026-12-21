import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitTerminalAllVisitChart

/-! Literal whole-terminal chart before the final linear head shear. Starts from all zero-gain local rows on the original tape, then applies the genuine v=1 initial fitted momentum. -/
namespace ColdStartV13.V0808GainPhysicalTerminalChart
open Set
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitAncestralStack ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.VisitFiniteRayEnvelope ColdStartV13.VisitLocalReadoutGrowth ColdStartV13.VisitRootMomentumInverse
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllVisitChart
open ColdStartV13.GainActualForwardClock ColdStartV13.GibbsCurvature ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.VisitContinuousReadoutGrowth
noncomputable section
set_option maxHeartbeats 900000
theorem actual {d A K s : ℕ} {κ : ℝ} (hA : 90≤A) (hK : 16≤K) (hdy:K=2^s) (hCut:A^2≤K)
    {U:Space d→ℝ} (hk:1≤κ) (hSC:StrongConvexOn univ κ⁻¹ U) (hU:ContDiff ℝ 1 U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀:Space d) (hmode:∀x,U x₀≤U x) (depth:ℕ) :
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hA hK hdy hCut).1
    ∃ E:B (s*A) depth d≃B (s*A) depth d,ContDiff ℝ 3 E ∧ ContDiff ℝ 3 E.symm ∧
      ∀ g₁ g₂ (z:Input (s*A) (depth+1) d),
        let y := E (source g₁ g₂ z)
        y.1.1=z.1.1 ∧
        y.1.2=comparisonZ g₁ g₂ z-∑j,primitiveWeight (s*A) hp 1 j • F.force (rootRadius (s*A) j)
          (F.rootSolve z.1.1 (comparisonZ g₁ g₂ z) j) ∧
        rootReadout F g₁ g₂ 1 z=z.1.1+(1/2:ℝ) • y.1.2 ∧
        ∀w:N (s*A) depth,y.2 w=actualLocalReadout F g₁ g₂ w.val zeroGain z := by
  intro F hp
  obtain ⟨L,hL,hLi,hbase,hfit⟩ := all_local hA hK hdy hCut hk hSC hU hLip x₀ hmode depth
  obtain ⟨e,hout,hread,he,hei⟩ := actual_initial_momentum_diffeomorphism_three (depth:=depth) hA hK hdy hCut hk hSC hU hLip x₀ hmode 1 (by constructor <;> norm_num)
  let R := extend (Equiv.refl (Space d)) (id : Space d→Space d) e
  have hR := extend_jets (Equiv.refl (Space d)) id e contDiff_id contDiff_id contDiff_id he hei
  let P := Equiv.prodCongr R (Equiv.refl (N (s*A) depth→Space d×Space d))
  have hP : ContDiff ℝ 3 P := (hR.1.comp contDiff_fst).prodMk contDiff_snd
  have hPi : ContDiff ℝ 3 P.symm := (hR.2.comp contDiff_fst).prodMk contDiff_snd
  refine ⟨L.trans P,hP.comp hL,hLi.comp hPi,?_⟩
  intro g₁ g₂ z y
  have h₀ : y.1.2=e z.1.1 (comparisonZ g₁ g₂ z) := by
    change e (L (source g₁ g₂ z)).1.1 (L (source g₁ g₂ z)).1.2=_
    rw [hbase]; rfl
  have hX : y.1.1=z.1.1 := by
    change (L (source g₁ g₂ z)).1.1=z.1.1
    rw [hbase];rfl
  refine ⟨hX,h₀.trans (hout _ _),?_,hfit g₁ g₂ z⟩
  rw [h₀]
  exact hread g₁ g₂ z

#print axioms actual
#assert_standard_axioms ColdStartV13.V0808GainPhysicalTerminalChart.actual
end
end ColdStartV13.V0808GainPhysicalTerminalChart
