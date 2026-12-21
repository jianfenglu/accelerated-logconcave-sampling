import ColdStartV13.VisitFreshPhysicalTriple
import ColdStartV13.VisitClockMarkPolynomial
import ColdStartV13.VisitFreshLocalRows
import ColdStartV13.VisitFreshLiteralPair
namespace ColdStartV13.VisitStackAllLocalDerivatives
open Set MeasureTheory Real Finset
open ColdStartV13.VisitLocalAugmentedReadoutJets ColdStartV13.VisitFreshPhysicalTriple
open ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitClockMarkPolynomial
open ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients ColdStartV13.VisitShift
open ColdStartV13.Quadrature ColdStartV13.QuadratureError ColdStartV13.ComparisonTableBounds
open ColdStartV13.ComparisonTableTree ColdStartV13.GaussianSobolev
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowTensorPadding
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.RegSpaceFiniteRows ColdStartV13.VisitLocalAugmentedClockRows
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.ScheduledComparisonLaw
open scoped ContDiff BigOperators
noncomputable section
variable {d p : ℕ} {q L r : ℝ}

open ColdStartV13.VisitFreshLiteralPair
set_option maxHeartbeats 1400000 in
theorem scheduled_scaled_pair_all_derivatives {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x) (x : V (Fin d)) (u : Times)
    (z : Triple (Fin d)) {n : ℕ} (hn : 0<n) :
    let q := Precision.q B K
    let a := Precision.a B K
    let F := posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let f := scaledCorrection F hr hr1 u x
    let σ := r*(q^2/2)
    let C := a*rowBound (s*B) q*(16*r)^n*σ/σ^n
    ContDiff ℝ ω f ∧ ‖iteratedFDeriv ℝ n f z‖≤n.factorial*C*(3:ℝ)^n := by
  intro q a F f σ c
  let p := s*B
  let L := (Precision.bits B K s : ℝ)
  let w := pairWeights p r q L u
  let Y := physicalReadRows F hr hr1 x w
  let g := fun b : Bool=>fun v : VisitLocalAugmentedReadoutJets.Joint (Fin d)=>Y v (.inr b)
  have hh := scheduled_row_inputs hB hK hdy hCut
  have hw := pair_weights_le hr hr1 F.q_pos F.q_ceil F.L_floor hh.2.2.2.2.1 hh.2.2.2.2.2.1 u
  obtain ⟨hY,hc⟩ := scheduled_arbitrary_read_rows_jets hB hK hdy hCut hk hr hr1 hU hsc hLip
    x₀ hmode x w hw (threeBlock z) none hn
  have hs (b) : ContDiff ℝ ω (g b) := contDiff_pi.mp hY (.inr b)
  have he : f = fun v=>((g false ∘ threeBlock) v,(g true ∘ threeBlock) v) := by
    funext v
    simp [f,scaledCorrection,correction,g,Y,physicalReadRows,w,p,L,q]
  have hs' (b) := (hs b).comp (threeBlock (ι:=Fin d)).contDiff
  have cap (b : Bool) : ‖iteratedFDeriv ℝ n (g b ∘ threeBlock) z‖≤
      n.factorial*c*(3:ℝ)^n := by
    exact native_row_cap (r:=r) (q:=q) (L:=L) x Y hY b z hn (c:=c) hc.1 ((hc.2 (.inr b)).1)
  rw [he]
  refine ⟨(hs' false).prodMk (hs' true),?_⟩
  rw [iteratedFDeriv_prodMk (hs' false).contDiffAt (hs' true).contDiffAt (by simp),ContinuousMultilinearMap.opNorm_prod]
  exact max_le (cap false) (cap true)

#print axioms scheduled_scaled_pair_all_derivatives
end
end ColdStartV13.VisitStackAllLocalDerivatives
