import ColdStartV13.VisitStackFixedWholeActual
import ColdStartV13.VisitStackScheduleNativeProbe
import ColdStartV13.VisitActualStackFullWitness

namespace ColdStartV13.VisitStackActualWholePrices
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGramGeometry ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GibbsCurvature
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackMixedScale ColdStartV13.VisitStackPureGlobalFirst
open ColdStartV13.VisitStackNativeLeaves ColdStartV13.VisitStackArrayScale ColdStartV13.VisitStackMixedCorrection
open ColdStartV13.VisitStackPhysicalJetField ColdStartV13.VisitStackFlatRows
open ColdStartV13.VisitStackScalarColumn ColdStartV13.VisitStackFixedWholeActual
open ColdStartV13.VisitStackWholeNativeDerivative ColdStartV13.VisitStackScheduleNativeProbe
open ColdStartV13.VisitPositionFixedStackChart ColdStartV13.VisitStackNativeFibreChart
open ColdStartV13.VisitActualStackFullWitness
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitAncestralStack
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitFreshLiteralPair ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshPhysicalTriple
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitLocalReadoutGrowth ColdStartV13.VisitFiniteRayEnvelope
open ColdStartV13.VisitContinuousReadoutGrowth ColdStartV13.VisitController
open ColdStartV13.QuadratureError ColdStartV13.GainActualForwardClock ColdStartV13.Quadrature
open ColdStartV13.VisitInitialPhysicalMarks ColdStartV13.VisitFreshPhysicalSplit
open scoped NNReal ContDiff
noncomputable section
variable {d n : ℕ}
local notation "E" => V (Fin d)

/-- Final weights for the actual fixed-observed comparison stack,
with no missing smallness, Jacobian, or fitted-row hypotheses. -/
def FixedPrice {p : ℕ} {q a L : ℝ} (F : Frame p q L E) (μ : Measure E)
    (R : Radii n) (P : Program E n) : Prop :=
  ∃ e : E×Array E n≃E×Array E n, ∃ H : Reads E n→E→ℝ,
    (∀ z,(e z).1=z.1) ∧ (∀ z,(e z).2=observedArray P z) ∧
    ContDiff ℝ 3 e ∧ ContDiff ℝ 3 e.symm ∧ DiscreteH F μ R H ∧
    ∀ {I : Type} [Fintype I] (basis : OrthonormalBasis I ℝ E)
      (x : E) (a' : Array E n) (v : Array ℝ n) (z : E),
      let α := fun x=>input e x a'
      let ρ := fun y=>nativeRead R P (y,α y)
      let W := fun y=>liftField P (colArray v z) (y,α y)
      (‖flatten (d:=d) (W x)‖^2≤firstC q a n*‖v‖^2*H (ρ x) z) ∧
      hsSq basis ((flatten (d:=d)).comp ((forward R).comp (fderiv ℝ W x))) ≤
        secondC q a n (Fintype.card (Cube p))*
          ((2+2*(n:ℝ))*(3/2))^2*‖v‖^2*H (ρ x) z

theorem scheduled_fixed_price {B K s : ℕ} (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s)
    (hCut : B^2≤K) (hn : n≤K) {U : E→ℝ} {κ : ℝ} (hk : 1≤κ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀ : E) (hmode : ∀ x,U x₀≤U x)
    (R : Radii n) (P : Program E n) (hs : smooth 3 P)
    (hP : Realized (posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode)
      (scheduled_row_inputs hB hK hdy hCut).1 R P)
    (hFib : KnownFibres P) (hR : unitRadii R) (hw : weightsOk (scaled R P))
    (hb : smallBlocks (rowPrice B K hK) (scaled R P)) (hm : mixedBlocks (rowPrice B K hK) R P) :
    FixedPrice (a:=Precision.a B K) (posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode)
      (gibbs (scaledPotential U (Precision.a B K))) R P := by
  obtain ⟨cap,hL⟩ := schedule_probe hB hK hdy hCut hn R P hw hb hm
  have hs₂ : smooth 2 P := smooth_mono (by norm_num) P hs
  have hT : ((1/4:NNReal):ℝ)≤1/2 := by norm_num
  obtain ⟨e,H,hx,hy,he,hi,hH,hprices⟩ :=
    fixed_all hB hK hdy hCut hk hU hsc hLip x₀ hmode R P hs₂ hP hFib hR hw hm cap hT hL
  refine ⟨e,H,hx,hy,he,hi,hH,?_⟩
  intro I hI e₀ x a' v z
  simpa only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,show (1:ℝ)+2*(1/4)=3/2 by norm_num]
    using hprices e₀ x a' v z

/-- The exact ancestral native chart, with the literal Gaussian
source and its original observed trajectory, has both stack prices. -/
theorem actual_ancestral_fixed {B K s : ℕ} (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s)
    (hCut : B^2≤K) {U : E→ℝ} {κ : ℝ} (hk : 1≤κ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀ : E) (hmode : ∀ x,U x₀≤U x)
    (depth : ℕ) (i : Clock (s*B)) (l : List (Clock (s*B))) (hl : l.length≤depth) (hK' : l.length≤K) :
    let F := posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hB hK hdy hCut).1
    let a := Precision.a B K
    ∃ R : Radii l.length, ∃ P : Program E l.length,
      FixedPrice (a:=a) F (gibbs (scaledPotential U a)) R P ∧
      ∀ g₁ g₂ (z : Input (s*B) (depth+1) d),
        chart P (rawTrace g₁ g₂ i z l)=obsTrace F hp g₁ g₂ i z l hl := by
  intro F hp a
  obtain ⟨R,P,hP,hFib,hs,hR,hw,hb,hm,htrue⟩ :=
    actual_ancestral_fibre hB hK hdy hCut hk hsc hU hLip x₀ hmode depth i l hl
  exact ⟨R,P,scheduled_fixed_price hB hK hdy hCut hK' hk hU hsc hLip x₀ hmode R P hs hP hFib hR hw hb hm,
    fun _ _ z=>(htrue _ _ z).1⟩

/-- The same price at an arbitrary real final cube time, without
changing the original raw W/G endpoint pair. -/
theorem actual_endpoint_fixed {B K s : ℕ} (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s)
    (hCut : B^2≤K) {U : E→ℝ} {κ : ℝ} (hk : 1≤κ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀ : E) (hmode : ∀ x,U x₀≤U x)
    (depth : ℕ) (i : Clock (s*B)) (l : List (Clock (s*B))) (hl : l.length≤depth)
    (hK' : l.length+1≤K) (u : UBox) :
    let F := posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hB hK hdy hCut).1
    let a := Precision.a B K
    let w := rayAt i l hl
    ∃ R : Radii (l.length+1), ∃ P : Program E (l.length+1),
      FixedPrice (a:=a) F (gibbs (scaledPotential U a)) R P ∧
      ∀ g₁ g₂ (z : Input (s*B) (depth+1) d),
        chart P (rawTrace g₁ g₂ i z l,actualW w z,actualG g₁ g₂ w z)=
          (obsTrace F hp g₁ g₂ i z l hl,actualLocalReadout F g₁ g₂ w u z) := by
  intro F hp a w
  obtain ⟨R,P,hP,hFib,hs,hR,hw,hb,hm,htrue⟩ :=
    actual_endpoint_fibre hB hK hdy hCut hk hsc hU hLip x₀ hmode depth i l hl u
  exact ⟨R,P,scheduled_fixed_price hB hK hdy hCut hK' hk hU hsc hLip x₀ hmode R P hs hP hFib hR hw hb hm,
    htrue⟩

#print axioms actual_ancestral_fixed
#print axioms actual_endpoint_fixed
#print axioms scheduled_fixed_price
end
end ColdStartV13.VisitStackActualWholePrices
