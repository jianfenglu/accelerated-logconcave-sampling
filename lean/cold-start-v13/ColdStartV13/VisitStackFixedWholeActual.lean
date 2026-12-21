import ColdStartV13.VisitStackWholeNativeDerivative
import ColdStartV13.VisitStackActualFixedProbe

namespace ColdStartV13.VisitStackFixedWholeActual
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGramGeometry ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GibbsCurvature
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackArrayScale ColdStartV13.VisitStackMixedScale
open ColdStartV13.VisitStackNativeFibreChart ColdStartV13.VisitStackNativeLeaves
open ColdStartV13.VisitStackActualFixedProbe ColdStartV13.VisitPositionFixedStackChart
open ColdStartV13.VisitStackPureGlobalFirst ColdStartV13.VisitStackDiscreteCurvatureUnique
open ColdStartV13.VisitStackWholeNativeW ColdStartV13.VisitStackWholeNativeDerivative
open ColdStartV13.VisitStackPhysicalJetField ColdStartV13.VisitStackFlatRows ColdStartV13.VisitStackScalarColumn
open ColdStartV13.VisitStackProgramLinearRoutes ColdStartV13.VisitStackRawObservedEquation
open scoped NNReal ContDiff
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

/-- The two numerical tested prices are now on the literal
fixed-observed physical chart. The first uses the native unscaled
W, the second the true radius-weighted positional derivative
while keeping the entire native observed array fixed. -/
theorem fixed_all {B K s n : ℕ} (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : E→ℝ} {κ : ℝ} (hk : 1≤κ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀ : E) (hmode : ∀ x,U x₀≤U x)
    (R : Radii n) (P : Program E n) (hs : smooth 2 P)
    (hP : Realized (posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode)
      (scheduled_row_inputs hB hK hdy hCut).1 R P)
    (hFib : KnownFibres P) {B₀ T : NNReal}
    (hR : unitRadii R) (hw : weightsOk (scaled R P))
    (hb : mixedBlocks B₀ R P) (cap : (B₀:ℝ)*(2+2*(n:ℝ))≤1/4)
    (hT : (T:ℝ)≤1/2) (hL : LipschitzWith T (mixedDisp R P)) :
    let A := Array E n
    let q₀ := Precision.q B K
    let a := Precision.a B K
    let F := posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    ∃ e : E×A≃E×A, ∃ H : Reads E n→E→ℝ,
      (∀ z,(e z).1=z.1) ∧ (∀ z,(e z).2=observedArray P z) ∧
      ContDiff ℝ 3 e ∧ ContDiff ℝ 3 e.symm ∧ DiscreteH F μ R H ∧
      ∀ {I : Type} [Fintype I] (basis : OrthonormalBasis I ℝ E)
        (x : E) (a' : A) (v : Array ℝ n) (z : E),
        let α := fun x=>input e x a'
        let ρ := fun y=>nativeRead R P (y,α y)
        let W := fun y=>liftField P (colArray v z) (y,α y)
        (‖flatten (d:=d) (W x)‖^2≤firstC q₀ a n*‖v‖^2*H (ρ x) z) ∧
        hsSq basis ((flatten (d:=d)).comp ((forward R).comp (fderiv ℝ W x))) ≤
          secondC q₀ a n (Fintype.card (Cube (s*B)))*
            ((2+2*(n:ℝ))*(1+2*T))^2*‖v‖^2*H (ρ x) z := by
  intro A q₀ a F μ
  obtain ⟨e,hpos,hObs,he,hi,hα⟩ := true_probe R P hFib hR hw hT hL
  obtain ⟨H,hH,hSecond⟩ :=
    full_tested hB hK hdy hCut hk hU hsc hLip x₀ hmode R P hs hP hR hw hb cap
  have hs₁ : smooth 1 P := smooth_mono (by norm_num) P hs
  obtain ⟨H₀,hH₀,hFirst⟩ := all_rows hB hK hdy hCut hk hU hsc hLip x₀ hmode R P hs₁ hP hR hw hb cap
  rw [discreteH_unique F μ hH₀ hH] at hFirst
  obtain ⟨H₁,hH₁,hposH,_⟩ := native_first hB hK hdy hCut hk hU hsc hLip x₀ hmode R P hs₁ hP
  rw [discreteH_unique F μ hH₁ hH] at hposH
  refine ⟨e,H,hpos,hObs,he,hi,hH,?_⟩
  intro I iI basis x a' v z α ρ W
  have hαs := (hα x a').1
  have hd : DifferentiableAt ℝ α x := hαs.differentiable (by norm_num) x
  have hFirst' := hFirst x (α x) z v
  refine ⟨?_,?_⟩
  · change ‖flatten (d:=d) (W x)‖^2≤firstC q₀ a n*‖v‖^2*H (ρ x) z at hFirst'
    exact hFirst'
  · have hS := hSecond basis α x hd v z
    have hρ : ‖fderiv ℝ ρ x‖≤(2+2*(n:ℝ))*(1+2*T) := (hα x a').2.2.2
    have hsρ := pow_le_pow_left₀ (norm_nonneg (fderiv ℝ ρ x)) hρ 2
    have ha : 0<a := Precision.a_pos (by omega)
    have hsC : 0≤secondC q₀ a n (Fintype.card (Cube (s*B))) := by
      unfold secondC firstC
      positivity
    exact hS.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsρ hsC) (sq_nonneg ‖v‖)) (hposH (ρ x) z))

#print axioms fixed_all
end
end ColdStartV13.VisitStackFixedWholeActual
