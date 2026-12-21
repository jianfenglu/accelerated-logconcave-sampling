import ColdStartV13.VisitStackFixedInitialN3
import ColdStartV13.VisitStackActualWholePrices

namespace ColdStartV13.VisitStackSameFibre
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitScheduledInverseScore
open ColdStartV13.VisitGramGeometry ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitGrid
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackArrayScale
open ColdStartV13.VisitStackArrayRows ColdStartV13.VisitStackMixedScale
open ColdStartV13.VisitStackNativeLeaves ColdStartV13.VisitStackNativeFibreChart
open ColdStartV13.VisitStackInitialOnlyAdjoint ColdStartV13.VisitStackActualRootJacobian
open ColdStartV13.VisitStackPhysicalJetField ColdStartV13.VisitStackFlatRows
open ColdStartV13.VisitStackScalarColumn ColdStartV13.VisitStackWholeNativeDerivative
open ColdStartV13.VisitStackPureGlobalFirst ColdStartV13.VisitStackDiscreteCurvatureUnique
open ColdStartV13.VisitStackScheduleNativeProbe ColdStartV13.VisitStackActualWholePrices
open ColdStartV13.VisitStackFixedInitialN3 ColdStartV13.VisitPositionFixedStackChart
open scoped ContDiff NNReal
noncomputable section
variable {d n : ℕ}
local notation "E" => V (Fin d)
local notation "A" => Array E n

/-- A position-preserving chart with the exact observed coordinates
is unique as an entire map, not just almost everywhere. -/
theorem same_native_chart (P : Program E n) (c c' : E×A≃E×A)
    (h₁ : ∀ y,(c y).1=y.1) (h₂ : ∀ y,(c y).2=observedArray P y)
    (h₁' : ∀ y,(c' y).1=y.1) (h₂' : ∀ y,(c' y).2=observedArray P y) :
    c'=c := by
  apply Equiv.ext
  intro y
  exact Prod.ext ((h₁' y).trans (h₁ y).symm) ((h₂' y).trans (h₂ y).symm)

/-- The tested direct, mixed-derivative and inverse-transpose
estimates refer to exactly one fixed-observation fibre and one
original chronological curvature table. -/
theorem shared_prices {B K s : ℕ} (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s)
    (hCut : B^2≤K) (hn : n≤K) {U : E→ℝ} {κ : ℝ} (hk : 1≤κ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀ : E) (hmode : ∀ x,U x₀≤U x)
    (R : Radii n) (P : Program E n) (hs : smooth 3 P)
    (hP : Realized (posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode)
      (scheduled_row_inputs hB hK hdy hCut).1 R P)
    (hFib : KnownFibres P) (hR : unitRadii R) (hw : weightsOk (scaled R P))
    (hb : smallBlocks (rowPrice B K hK) (scaled R P)) (hm : mixedBlocks (rowPrice B K hK) R P) :
    let q₀ := Precision.q B K
    let a := Precision.a B K
    let F := posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    ∃ (c : E×A≃E×A) (hc : ∀ y,(c y).1=y.1) (he : ContDiff ℝ 1 c) (hi : ContDiff ℝ 1 c.symm)
      (H : Reads E n→E→ℝ), (∀ y,(c y).2=observedArray P y) ∧ DiscreteH F μ R H ∧
      ∀ {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ E) (x : E) (a' : A) (w : Array ℝ n) (z : E),
        let α := fun y=>input c y a'
        let ρ := fun y=>nativeRead R P (y,α y)
        let W := fun y=>liftField P (colArray w z) (y,α y)
        let Q := projectBlock (ι:=Fin d) (rootIdx n)
        let j := fun y=>fullJacobian c hc he hi y (α y)
        let N := fun y=>(j y).symm.toContinuousLinearMap.adjoint (Q.adjoint z)-Q.adjoint z
        let V := H (ρ x) z
        (‖flatten (d:=d) (W x)‖^2≤firstC q₀ a n*‖w‖^2*V) ∧
        (hsSq e ((flatten (d:=d)).comp ((forward R).comp (fderiv ℝ W x))) ≤
          secondC q₀ a n (Fintype.card (Cube (s*B)))*((2+2*(n:ℝ))*(3/2))^2*‖w‖^2*V) ∧
        (‖N x‖^2≤(12*priceC q₀)^2*a*V) ∧
        hsSq e (fderiv ℝ N x)≤4*(12*priceC q₀)^2*a*V := by
  classical
  intro q₀ a F μ
  obtain ⟨c,H,h₁,h₂,he,hi,hH,hDirect⟩ :=
    scheduled_fixed_price hB hK hdy hCut hn hk hU hsc hLip x₀ hmode R P hs hP hFib hR hw hb hm
  have hs₁ : smooth 1 P := smooth_mono (by norm_num) P hs
  obtain ⟨c',h₁',he',hi',H',h₂',hH',hInverse⟩ :=
    fixed_root_N3 hB hK hdy hCut hn hk hU hsc hLip x₀ hmode R P hs₁ hP hFib hR hw hb hm
  have hc := same_native_chart P c c' h₁ h₂ h₁' h₂'
  subst c'
  have hx := discreteH_unique F μ hH' hH
  subst H'
  refine ⟨c,h₁',he',hi',H,h₂',hH,?_⟩
  intro I iI e x a' w z α ρ W Q j N V
  have hA := hDirect e x a' w z
  have hB' := hInverse e x a' z
  exact ⟨hA.1,hA.2,hB'.1,hB'.2⟩

#print axioms same_native_chart
#print axioms shared_prices
end
end ColdStartV13.VisitStackSameFibre
