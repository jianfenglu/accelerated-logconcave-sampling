import ColdStartV13.VisitTerminalRawCenter
import ColdStartV13.VisitTerminalDeltaChart
import ColdStartV13.VisitTerminalRadiusFloor
namespace ColdStartV13.VisitTerminalSharpTree
open Set
open ColdStartV13.VisitTerminalBlockPrice ColdStartV13.VisitTerminalCenterBudget ColdStartV13.VisitTerminalDeltaChart
open ColdStartV13.VisitFreshRootHigher ColdStartV13.VisitFreshLiteralPair ColdStartV13.VisitFreshPhysicalTriple
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllLayers ColdStartV13.VisitTerminalTreePrice
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitTriangularTrace ColdStartV13.VisitAncestralStack
open ColdStartV13.VisitFiniteRayEnvelope ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitLocalReadoutGrowth
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitLocalRankTwoInverse
open ColdStartV13.GainActualForwardClock ColdStartV13.GibbsCurvature ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.VisitTerminalAllVisitChart ColdStartV13.VisitTerminalWholePrice
open ColdStartV13.VisitShift ColdStartV13.Quadrature ColdStartV13.QuadratureError
open scoped NNReal
noncomputable section
set_option maxHeartbeats 750000
def ir (A K:ℕ) (hk:16≤K) : ℝ≥0 := (⟨(Precision.q A K)⁻¹,inv_nonneg.mpr (Precision.q_pos (A:=A) (by omega : 1≤K)).le⟩^2)^K
def vcap (A K:ℕ) (hk:16≤K) := 12*D A K hk*ir A K hk
def hcap (A K:ℕ) (hk:16≤K) := fwdH (lg K) (hs K K (D A K hk)) (D A K hk) (vcap A K hk)
theorem actual {d A K s:ℕ} {κ:ℝ} (hA:90≤A) (hK:16≤K) (hdy:K=2^s) (hCut:A^2≤K)
    {U:Space d→ℝ} (hk:1≤κ) (hsc:StrongConvexOn univ κ⁻¹ U) (hU:ContDiff ℝ 1 U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀:Space d) (hm:∀x,U x₀≤U x)
    (depth:ℕ) (hd:depth≤K) :
    let F := posteriorFrame hA hK hdy hCut hk hsc hU hLip x₀ hm
    ∃ E:B (s*A) depth d≃B (s*A) depth d,ContDiff ℝ 3 E ∧ ContDiff ℝ 3 E.symm ∧
      Price E 2 (hcap A K hK) ∧ LipschitzWith 2 E.symm ∧ (∀x,(E x).1=x.1) ∧
      ∀ g₁ g₂ (z:Input (s*A) (depth+1) d) (w:N (s*A) depth),
        (E (source g₁ g₂ z)).2 w=actualLocalReadout F g₁ g₂ w.val zeroGain z := by
  intro F
  let p := s*A
  let b := D A K hK
  have hq := (scheduled_row_inputs hA hK hdy hCut).2
  have center (w:N p depth) : ∃ C:B p depth d→Space d,ContDiff ℝ 3 C ∧ Price C (lg K) (hs K K b) ∧
      ∀g₁ g₂ (z:Input p (depth+1) d),C (earlier level (level w) (source g₁ g₂ z))=centerRay F g₁ g₂ w.val z := by
    let l := rayPath w.val
    have hL : l.length=level w := by simp [l,rayPath,level]
    have hl : l.length≤depth := hL ▸ w.property.1.le
    obtain ⟨C,hC,hP,hE,hR⟩ := VisitTerminalRawCenter.actual hA hK hdy hCut hk hsc hU hLip x₀ hm depth hd w.val.2.1 w.property.2 l hl
    have H : (l.length:ℝ≥0)≤K := by exact_mod_cast hl.trans hd
    refine ⟨C,hC,hP.enlarge (by unfold lg; gcongr) (by unfold hs; gcongr),?_⟩
    intro g₁ g₂ z; rw [hE _ hL.le _,hR]; rfl
  choose C hC hP hR using center
  have each (w:N p depth) := actual_local_block_diffeomorphism_three hA hK hdy hCut hk hsc hU hLip x₀ hm w.val zeroGain
  choose f hfit hFor hf hi using each
  have hQ (w:N p depth) : Price (fun x:Space d×(Space d×Space d)=>f w x.1 x.2-x.2) b (vcap A K hK) := by
    let l := rayPath w.val
    let r := radius (Precision.q A K) w.val.2.1 l
    have hr := radius_bounds F.q_pos F.q_ceil w.val.2.1 l
    let φ := fun z:Triple (Fin d)=>correction F hr.1 hr.2 zeroGain z.1 z.2
    have hfP := (raw_pair hA hK hdy hCut hk hr.1 hr.2 hU hsc hLip x₀ hm zeroGain).2
    have he : (fun x:Space d×(Space d×Space d)=>f w x.1 x.2-x.2)=φ := by
      funext x
      have h : f w x.1 x.2=x.2+φ x := by rw [hFor];rfl
      rw [h,add_sub_cancel_left]
    rw [he]; apply hfP.enlarge le_rfl
    have hh : l.length≤K := (show l.length=level w by simp [l,rayPath,level]) ▸ w.property.1.le.trans hd
    have hl := VisitTerminalRadiusFloor.price hq.1 (hq.2.1.trans (by norm_num)) w.val.2.1 l hh
    apply NNReal.coe_le_coe.mp
    change 6*(b:ℝ)/r≤12*(b:ℝ)*((Precision.q A K)⁻¹^2)^K
    rw [div_eq_mul_inv]
    nlinarith only [mul_le_mul_of_nonneg_left hl b.coe_nonneg]
  let E := full level C f depth
  have hj := jets level C hC f hf hi depth
  have H := delta level C f hP hQ depth
  have hL : 1≤lg K := by apply NNReal.coe_le_coe.mp; push_cast [lg];linarith only [show 0≤(K:ℝ) by positivity]
  have hb : ((b*max (lg K) 1:ℝ≥0):ℝ)≤1/2 := by
    rw [max_eq_left hL]; change (b:ℝ)*(4*((K:ℝ)+1))≤1/2; linarith only [small hA hK hdy hCut]
  have hId : Price (id:B p depth d→B p depth d) 1 0 := Price.linear (ContinuousLinearMap.id ℝ _) ContinuousLinearMap.norm_id_le
  have hpE : Price E 2 (hcap A K hK) := by
    have hh := hId.add H
    have he : ⇑E=id+(fun x=>E x-x) := by funext x; simp
    rw [he]; apply hh.enlarge _ (by simp [hcap,b])
    apply NNReal.coe_le_coe.mp; change 1+((b*max (lg K) 1:ℝ≥0):ℝ)≤2; linarith only [hb]
  refine ⟨E,hj.1,hj.2,hpE,inv_two E hb H.lip,unchanged level C f depth,?_⟩
  intro g₁ g₂ z w
  rw [every_row]; simp only [show level w<depth from w.property.1,ite_true,hR]
  exact (hfit w g₁ g₂ z).symm
end
end ColdStartV13.VisitTerminalSharpTree
#print axioms ColdStartV13.VisitTerminalSharpTree.actual
