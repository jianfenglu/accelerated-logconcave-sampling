import ColdStartV13.VisitFreshPhysicalTriple
import ColdStartV13.VisitClockMarkPolynomial
import ColdStartV13.VisitFreshLocalRows
namespace ColdStartV13.VisitFreshLiteralPair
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
theorem native_row_cap {p d n : ℕ} {r q L : ℝ} (x : V (Fin d))
    (Y : VisitLocalAugmentedReadoutJets.Joint (Fin d)→(Cube p ⊕ Bool)→V (Fin d))
    (hY : ContDiff ℝ ω Y) (b : Bool) (z : Triple (Fin d)) (hn : 0<n) {c : ℝ} (hc : 0≤c)
    (hx : allSplits (padTensor (rowEmbedding (none : Option Bool) n) (mixedCoeff (jet
      (fun v=>Y v (.inr b)-affineRead (affineBlocks p q L r (.inr b)) (affineOffset (p:=p) x (.inr b)) v)
      (threeBlock z) n))) c) :
    ‖iteratedFDeriv ℝ n ((fun v=>Y v (.inr b)) ∘ threeBlock) z‖ ≤ n.factorial*c*3^n := by
  let g := fun v=>Y v (.inr b)
  have heq : (fun v=>Y v (.inr b)-affineRead (affineBlocks p q L r (.inr b))
      (affineOffset (p:=p) x (.inr b)) v) = g := by
      funext v
      simp [g,affineRead,scalarRead,affineBlocks,affineOffset]
  rw [heq] at hx
  exact physical_split_to_native' (none : Option Bool) (threeBlock (ι:=Fin d)) threeBlock_norm hn g
    (contDiff_pi.mp hY (.inr b)) z hc hx

def correction (F : Frame p q L (V (Fin d))) (hr : 0<r) (hr1 : r≤1)
    (u : Times) (x : V (Fin d)) (A : V (Fin d)×V (Fin d)) :
    V (Fin d)×V (Fin d) :=
  let Y := F.localSolve r hr hr1 x A.1 A.2
  let out := fun b=>∑ j,pairWeights p r q L u b j • F.force (r*scale p (q^2) L j) (Y j)
  (out false,out true)
def scaledCorrection (F : Frame p q L (V (Fin d))) (hr : 0<r) (hr1 : r≤1) (u : Times)
    (x : V (Fin d)) (z : Triple (Fin d)) := correction F hr hr1 u (x+r • z.1) z.2
set_option maxHeartbeats 1400000 in
theorem scheduled_scaled_pair_derivatives {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x) (x : V (Fin d)) (u : Times)
    (z : Triple (Fin d)) {n : ℕ} (hn : 0<n) (ht : n≤3) :
    let q := Precision.q B K
    let a := Precision.a B K
    let F := posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let f := scaledCorrection F hr hr1 u x
    ContDiff ℝ ω f ∧ ‖iteratedFDeriv ℝ n f z‖≤n.factorial*(14680064*(q⁻¹)^9*a*r)*(3:ℝ)^n := by
  intro q a F f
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
  obtain ⟨hi,_,hRow⟩ := actual_velocity_prefactors hB hK hdy hCut
  have ha : 0<a := Precision.a_pos (by omega)
  let σ := r*(q^2/2)
  let c := a*rowBound p q*(16*r)^n*σ/σ^n
  have hcalc : c≤14680064*(q⁻¹)^9*a*r := by
    have hrow0 : 0≤rowBound p q := by unfold rowBound; positivity
    calc
      c = (a*rowBound p q)*((16*r)^n*(r*(q^2/2))/(r*(q^2/2))^n) := by dsimp only [c,σ];ring
      _ ≤ (a*(896*(q⁻¹)^5))*(16384*r*(q⁻¹)^4) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hRow ha.le) (literal_scale_cancel hr F.q_pos hi hn ht)
          (by positivity) (by positivity)
      _ = _ := by ring
  have cap (b : Bool) : ‖iteratedFDeriv ℝ n (g b ∘ threeBlock) z‖≤
      n.factorial*(14680064*(q⁻¹)^9*a*r)*(3:ℝ)^n := by
    have hh := native_row_cap (r:=r) (q:=q) (L:=L) x Y hY b z hn (c:=c) hc.1 ((hc.2 (.inr b)).1)
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcalc (by positivity)) (by positivity))
  rw [he]
  refine ⟨(hs' false).prodMk (hs' true),?_⟩
  rw [iteratedFDeriv_prodMk (hs' false).contDiffAt (hs' true).contDiffAt (by simp),ContinuousMultilinearMap.opNorm_prod]
  exact max_le (cap false) (cap true)
#print axioms scheduled_scaled_pair_derivatives
end
end ColdStartV13.VisitFreshLiteralPair
