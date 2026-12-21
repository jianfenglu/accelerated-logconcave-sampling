import ColdStartV13.VisitTerminalRawCenter
import ColdStartV13.VisitTerminalArrayNorm
import ColdStartV13.VisitTerminalRealizeInput

namespace ColdStartV13.VisitStackAuxiliaryActualRawCenterPrice
open Set ContinuousLinearMap
open ColdStartV13.VisitTerminalBlockPrice ColdStartV13.VisitTerminalCenterBudget
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllLayers
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitTerminalRealizeInput ColdStartV13.VisitFreshRootHigher
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitFiniteRayEnvelope ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitLocalReadoutGrowth
open ColdStartV13.GainActualForwardClock ColdStartV13.GibbsCurvature ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open scoped NNReal
noncomputable section
set_option maxHeartbeats 850000

/-- Actual full ambient raw centers have their ordinary derivative
price, before any block is overwritten. This gives the finite-p
unweighted crude endpoint charge without buying the inverse
minimum radius (the stronger weighted Ω result is separate). -/
theorem actual {d A K s : ℕ} {κ : ℝ} (hA : 90≤A) (hK : 16≤K) (hdy:K=2^s) (hCut:A^2≤K)
    {U:Space d→ℝ} (hk:1≤κ) (hsc:StrongConvexOn univ κ⁻¹ U) (hU:ContDiff ℝ 1 U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀:Space d)(hm:∀x,U x₀≤U x)
    (depth:ℕ)(hd:depth≤K) :
    let p := s*A
    let F := posteriorFrame hA hK hdy hCut hk hsc hU hLip x₀ hm
    ∀w : N p depth,∃ c : State d (M p depth)→Space d,
      ContDiff ℝ 3 c ∧ (∀x,‖fderiv ℝ c x‖≤4*((K:ℝ)+1)) ∧
      ∀g₁ g₂ x,c x=centerRay F g₁ g₂ w.val (draw g₁ g₂ (pack p depth d x)) := by
  intro p F w
  let l := rayPath w.val
  have hL : l.length=level w := by simp [l,rayPath,level]
  have hl : l.length≤depth := hL ▸ w.property.1.le
  obtain ⟨C,hC,hP,_,hRead⟩ := VisitTerminalRawCenter.actual hA hK hdy hCut hk hsc hU hLip x₀ hm
    depth hd w.val.2.1 w.property.2 l hl
  let P := pack p depth d
  let c := C ∘ P
  have hPrice : Price P 1 0 := Price.linear _ (VisitTerminalArrayNorm.pack_le p depth d)
  have hK' : (l.length:ℝ≥0)≤K := by exact_mod_cast hl.trans hd
  have hL' : lg l.length*1≤lg K := by unfold lg; rw [mul_one];gcongr
  have hNative : LipschitzWith (lg l.length*1) c := (hP.comp hPrice).lip
  have hBound : LipschitzWith (lg K) c := LipschitzWith.weaken hNative hL'
  have hc : ContDiff ℝ 3 c := hC.comp P.contDiff
  refine ⟨c,hc,fun x=>?_,fun g₁ g₂ x=>?_⟩
  · change ‖fderiv ℝ c x‖≤(lg K:ℝ)
    exact ((hc.differentiable (by decide) x).hasFDerivAt.le_of_lipschitz hBound)
  · let z := draw g₁ g₂ (P x)
    have hz : source g₁ g₂ z=P x := realized g₁ g₂ _
    change C (P x)=centerRay F g₁ g₂ w.val z
    rw [←hz,hRead]
    rfl
end
end ColdStartV13.VisitStackAuxiliaryActualRawCenterPrice
#print axioms ColdStartV13.VisitStackAuxiliaryActualRawCenterPrice.actual
