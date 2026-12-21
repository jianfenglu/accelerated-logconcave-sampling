import ColdStartV13.VisitTerminalAllNodeTape
namespace ColdStartV13.VisitTerminalAllVisitChart
open Set
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitAncestralStack
open ColdStartV13.VisitFiniteRayEnvelope ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.VisitLocalReadoutGrowth ColdStartV13.VisitRootMomentumInverse ColdStartV13.VisitLocalRankTwoInverse
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitTerminalAllLayers ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.GainActualForwardClock ColdStartV13.GibbsCurvature ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
noncomputable section
set_option maxHeartbeats 1100000
def zeroGain : UBox := (⟨1,by constructor <;> norm_num⟩,⟨0,by constructor <;> norm_num⟩,⟨1/2,by constructor <;> norm_num⟩)
/-- All visits, not one ray: one joint C³ equivalence on all genuine (W_v,G_v) pairs.
Every local output equals the *same original algorithmic input's* Φ¹⁰ at its respective
raw center. Siblings use disjoint fresh rows and every parent is seen before overwriting. -/
theorem all_local {d A K s : ℕ} {κ : ℝ} (hA : 90≤A) (hK : 16≤K) (hdy:K=2^s) (hCut:A^2≤K)
    {U:Space d→ℝ} (hk:1≤κ) (hSC:StrongConvexOn univ κ⁻¹ U) (hU:ContDiff ℝ 1 U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀:Space d) (hmode:∀x,U x₀≤U x) (depth:ℕ) :
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    ∃ E:B (s*A) depth d≃B (s*A) depth d,ContDiff ℝ 3 E ∧ ContDiff ℝ 3 E.symm ∧
      (∀x,(E x).1=x.1) ∧ ∀ g₁ g₂ (z:Input (s*A) (depth+1) d) (w:N (s*A) depth),
        (E (source g₁ g₂ z)).2 w=actualLocalReadout F g₁ g₂ w.val zeroGain z := by
  intro F
  let p := s*A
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
  choose f hfit _ hf hi using each
  refine ⟨full level center f depth,(jets level center hc f hf hi depth).1,(jets level center hc f hf hi depth).2,
    unchanged level center f depth,?_⟩
  intro g₁ g₂ z w
  rw [every_row]; simp only [show level w<depth from w.property.1,ite_true,hread]
  exact (hfit w g₁ g₂ z).symm
end
end ColdStartV13.VisitTerminalAllVisitChart
#print axioms ColdStartV13.VisitTerminalAllVisitChart.all_local
