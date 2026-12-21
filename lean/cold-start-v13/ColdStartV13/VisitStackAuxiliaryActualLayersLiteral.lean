import ColdStartV13.VisitTerminalAllVisitChart
import ColdStartV13.VisitFreshLiteralPair
namespace ColdStartV13.VisitStackAuxiliaryActualLayersLiteral
open Set
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitAncestralStack
open ColdStartV13.VisitFiniteRayEnvelope ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.VisitLocalReadoutGrowth ColdStartV13.VisitRootMomentumInverse ColdStartV13.VisitLocalRankTwoInverse
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitTerminalAllLayers ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.GainActualForwardClock ColdStartV13.GibbsCurvature ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.VisitTerminalAllVisitChart (zeroGain)
open ColdStartV13.VisitFreshLocalRows (pairWeights)
open ColdStartV13.VisitFreshLiteralPair (correction)
noncomputable section
set_option maxHeartbeats 1100000
/-- Expose the actual earlier-ancestor centres and the selected fitted fibres
of the original full tree, not a replacement map. -/
theorem actual {d A K s : ℕ} {κ : ℝ} (hA : 90≤A) (hK : 16≤K) (hdy:K=2^s) (hCut:A^2≤K)
    {U:Space d→ℝ} (hk:1≤κ) (hSC:StrongConvexOn univ κ⁻¹ U) (hU:ContDiff ℝ 1 U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀:Space d) (hmode:∀x,U x₀≤U x) (depth:ℕ) :
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let p := s*A
    ∃ (C : N p depth→B p depth d→Space d)
      (f : N p depth→Space d→(Space d×Space d)≃(Space d×Space d)),
      (∀w,ContDiff ℝ 3 (C w)) ∧ (∀w,ContDiff ℝ 3 (fun z : Space d×(Space d×Space d)=>f w z.1 z.2)) ∧
      (∀w,ContDiff ℝ 3 (fun z : Space d×(Space d×Space d)=>(f w z.1).symm z.2)) ∧
      (∀g₁ g₂ (z:Input p (depth+1) d) (w:N p depth),
        C w (earlier level (level w) (source g₁ g₂ z))=centerRay F g₁ g₂ w.val z) ∧
      (∀w : N p depth,∀x z,
        let hr := radius_bounds F.q_pos F.q_ceil w.val.2.1 (rayPath w.val)
        f w x z=z+correction F hr.1 hr.2 zeroGain x z) ∧
      ∀ g₁ g₂ (z:Input p (depth+1) d) (w:N p depth),
        (full level C f depth (source g₁ g₂ z)).2 w=actualLocalReadout F g₁ g₂ w.val zeroGain z := by
  intro F p
  have center_exists (w:N p depth) : ∃ C:B p depth d→Space d, ContDiff ℝ 3 C ∧
      ∀ g₁ g₂ (z:Input p (depth+1) d),
      C (earlier level (level w) (source g₁ g₂ z))=centerRay F g₁ g₂ w.val z := by
    let l := rayPath w.val
    let i := w.val.2.1
    have hL : l.length=level w := by simp [l,rayPath,level]
    have hl : l.length≤depth := hL ▸ w.property.1.le
    obtain ⟨E,C,hE,_,hC,hobs⟩ := actual_ancestral_stack hA hK hdy hCut hk hSC hU hLip x₀ hmode depth i l hl
    let G := gather (d:=d) i w.property.2 l hl
    refine ⟨C ∘ E ∘ G,hC.comp (hE.comp (gather_C i w.property.2 l hl)),?_⟩
    intro g₁ g₂ z
    change C (E (gather i w.property.2 l hl (earlier level (level w) (source g₁ g₂ z))))=_
    rw [gather_earlier i w.property.2 l hl _ hL.le,gather_source]
    obtain ⟨hr,hrc⟩ := hobs g₁ g₂ z
    rw [hr]; exact hrc
  choose center hc hread using center_exists
  have each (w:N p depth) := actual_local_block_diffeomorphism_three hA hK hdy hCut hk hSC hU hLip x₀ hmode w.val zeroGain
  choose f hfit hform hf hi using each
  refine ⟨center,f,hc,hf,hi,fun g₁ g₂ z w=>hread w g₁ g₂ z,?_,?_⟩
  · intro w x z hr
    exact hform w x z
  · intro g₁ g₂ z w
    rw [every_row]; simp only [show level w<depth from w.property.1,ite_true,hread]
    exact (hfit w g₁ g₂ z).symm
end
end ColdStartV13.VisitStackAuxiliaryActualLayersLiteral
#print axioms ColdStartV13.VisitStackAuxiliaryActualLayersLiteral.actual
