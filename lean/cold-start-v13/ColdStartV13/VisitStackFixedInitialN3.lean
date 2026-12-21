import ColdStartV13.VisitStackInitialN3
import ColdStartV13.VisitStackInitialCurvatureLink
import ColdStartV13.VisitStackScheduleNativeProbe

namespace ColdStartV13.VisitStackFixedInitialN3
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitScheduledInverseScore
open ColdStartV13.VisitGramGeometry ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackArrayRows ColdStartV13.VisitStackMixedScale
open ColdStartV13.VisitStackArrayScale
open ColdStartV13.VisitStackNativeLeaves ColdStartV13.VisitStackNativeFibreChart
open ColdStartV13.VisitStackInitialOnlyAdjoint ColdStartV13.VisitStackInitialN3
open ColdStartV13.VisitStackActualRootJacobian ColdStartV13.VisitStackInitialCurvatureLink
open ColdStartV13.VisitStackPhysicalJetField ColdStartV13.VisitStackActualFixedProbe
open ColdStartV13.VisitStackPureGlobalFirst ColdStartV13.VisitStackScheduleNativeProbe
open ColdStartV13.VisitPositionFixedStackChart
open scoped ContDiff NNReal
noncomputable section
variable {d n : ℕ}
local notation "E" => V (Fin d)
local notation "A" => Array E n

/-- The tested N3 multiplier on the actual observed fibre, with
its initial term enlarged only to the same manuscript H_* table. -/
theorem fixed_root_N3 {B K s : ℕ} (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s)
    (hCut : B^2≤K) (hn : n≤K) {U : E→ℝ} {κ : ℝ} (hk : 1≤κ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀ : E) (hmode : ∀ x,U x₀≤U x)
    (R : Radii n) (P : Program E n) (hs : smooth 1 P)
    (hP : Realized (posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode)
      (scheduled_row_inputs hB hK hdy hCut).1 R P)
    (hFib : KnownFibres P) (hR : unitRadii R) (hw : weightsOk (scaled R P))
    (hb : smallBlocks (rowPrice B K hK) (scaled R P)) (hm : mixedBlocks (rowPrice B K hK) R P) :
    let q₀ := Precision.q B K
    let a := Precision.a B K
    let F := posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    ∃ (c : E×A≃E×A) (hc : ∀ y,(c y).1=y.1) (he : ContDiff ℝ 1 c) (hi : ContDiff ℝ 1 c.symm)
      (H : Reads E n→E→ℝ),
      (∀ y,(c y).2=observedArray P y) ∧ DiscreteH F μ R H ∧
      ∀ {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ E) (x : E) (a' : A) (z : E),
        let α := fun y=>input c y a'
        let Q := projectBlock (ι:=Fin d) (rootIdx n)
        let j := fun y=>fullJacobian c hc he hi y (α y)
        let N := fun y=>(j y).symm.toContinuousLinearMap.adjoint (Q.adjoint z)-Q.adjoint z
        let V := H (nativeRead R P (x,α x)) z
        ‖N x‖^2≤(12*priceC q₀)^2*a*V ∧
          hsSq e (fderiv ℝ N x)≤4*(12*priceC q₀)^2*a*V := by
  classical
  intro q₀ a F μ
  have ha : 0<a := Precision.a_pos (by omega)
  have hQ := scheduled_row_inputs hB hK hdy hCut
  obtain ⟨_,hL⟩ := schedule_probe hB hK hdy hCut hn R P hw hb hm
  have hT : ((1/4:NNReal):ℝ)≤1/2 := by norm_num
  obtain ⟨c,hc,hObs,h₃,h₃i,hprobe⟩ := true_probe R P hFib hR hw hT hL
  let he := h₃.of_le (show (1:WithTop ℕ∞)≤3 by norm_num)
  let hi := h₃i.of_le (show (1:WithTop ℕ∞)≤3 by norm_num)
  obtain ⟨H,hDisc,hPos,_⟩ := native_first hB hK hdy hCut hk hU hsc hLip x₀ hmode R P hs hP
  refine ⟨c,hc,he,hi,H,hObs,hDisc,?_⟩
  intro I iI e x a' z α Q j N V
  have hd : DifferentiableAt ℝ α x := (hprobe x a').1.differentiable (by norm_num) x
  have hsmall : ‖fderiv ℝ α x‖≤1 := (hprobe x a').2.2.1.trans (by norm_num)
  have hN := native_root_price hB hK hdy hCut hk hU hsc hLip x₀ hmode R P hs hP
    c hc he hi hObs e α x hd hsmall z
  have hH := native_discrete_dominates_root hk ha hQ.2.1 hQ.2.2.1 hQ.2.2.2.1
    (hU.differentiable one_ne_zero) hsc hLip x₀ hmode F hDisc (nativeRead R P (x,α x)) z
  rw [native_read_root] at hH
  exact ⟨hN.1.trans (mul_le_mul_of_nonneg_left hH (by positivity)),
    hN.2.trans (mul_le_mul_of_nonneg_left hH (by positivity))⟩

#print axioms fixed_root_N3
end
end ColdStartV13.VisitStackFixedInitialN3
