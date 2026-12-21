import ColdStartV13.VisitStackActualRootPrice
import ColdStartV13.VisitLiteralTimeVelocity
namespace ColdStartV13.VisitUniformNodalInverse
open Set MeasureTheory
open ColdStartV13.VisitRootMomentumInverse ColdStartV13.VisitStackBiLipschitz
open ColdStartV13.ComparisonImpulseGrowth ColdStartV13.ImplicitRowMap
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.Quadrature
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.QuadratureFit ColdStartV13.QuadratureFitTransfer ColdStartV13.QuadratureError
open ColdStartV13.Precision ColdStartV13.GibbsCurvature ColdStartV13.VisitArrayConditioning
open private right_lip read_lip from ColdStartV13.VisitStackBiLipschitz
open scoped NNReal BigOperators
noncomputable section
set_option maxHeartbeats 800000
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
/-- One global inverse constant before choosing weights. The actual implicit
inverse solves the rank-one adjusted rows with the same contraction constant. -/
theorem uniform_root (A : I→I→ℝ) (s : I→ℝ) (f : I→E→E) {a L : NNReal}
    (hf : ∀ i,LipschitzWith a (f i)) (hA : ∀ i,∑ j,|A i j|≤(L:ℝ)) (hc : a*L<1) :
    ∃ B : NNReal, ∀ (w : I→ℝ) (_hw : ∀ i,‖w i‖₊≤1)
      (hB : ∀ i,∑ j,|adjusted A s w i j|≤(L:ℝ)),
      let e := momentumEquiv A s w f hf hA hB hc
      LipschitzWith B (fun z : E×E=>e z.1 z.2) ∧ LipschitzWith B (fun z : E×E=>(e z.1).symm z.2) := by
  obtain ⟨R,hR⟩ := right_lip (E:=E) s
  let M := a*Fintype.card I
  refine ⟨1+M*((1-a*L)⁻¹*R),?_⟩
  intro w hw hB e
  have hcap : (∑ i,‖w i‖₊)≤(Fintype.card I : NNReal) := by
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_one] using (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hw i))
  have hW := (read_lip w f hf).weaken (mul_le_mul_of_nonneg_left hcap (show 0≤a from zero_le))
  have hF := solve_lipschitz A f hf hA hc
  have hI := solve_lipschitz _ f hf hB hc
  exact ⟨LipschitzWith.prod_snd.sub (hW.comp (hF.comp hR)),LipschitzWith.prod_snd.add (hW.comp (hI.comp hR))⟩

theorem actual {d A K s : ℕ} {κ : ℝ} (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : Space d→ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U) (hU : ContDiff ℝ 1 U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀ : Space d) (hmode : ∀ x,U x₀≤U x) :
    let p := s*A
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hA hK hdy hCut).1
    ∃ B : NNReal, ∀ v∈Icc (0:ℝ) 1, ∃ e : Space d→Space d≃Space d,
      (∀ x z,e x z=z-∑ j,primitiveWeight p hp v j • F.force (rootRadius p j) (F.rootSolve x z j)) ∧
      LipschitzWith B (fun z : Space d×Space d=>e z.1 z.2) ∧
      LipschitzWith B (fun z : Space d×Space d=>(e z.1).symm z.2) := by
  intro p F hp
  let f := fun i : Clock p=>F.force (rootRadius p i)
  obtain ⟨B,hB⟩ := uniform_root (rootMatrix p) (clockTime p) f F.root_force_lip F.root_row F.root_contract
  refine ⟨B,?_⟩
  intro v hv
  let w := primitiveWeight p hp v
  have hb : (F.rootBound:ℝ)=rowBound p (Precision.q A K) := by
    unfold F posteriorFrame scheduledFrame
    generalize scheduled_row_inputs hA hK hdy hCut = u
    rcases u with ⟨_,_,_,_,_,_,_⟩; rfl
  have hr (i : Clock p) : ∑ j,|adjusted (rootMatrix p) (clockTime p) w i j|≤(F.rootBound:ℝ) := by
    rw [hb]
    exact root_adjusted_row hp F.q_pos (by nlinarith [F.q_ceil,sq_nonneg (Precision.q A K-1)]) v hv i
  have hw (i : Clock p) : ‖w i‖₊≤1 := by
    change |w i|≤(1:ℝ)
    exact (primitiveWeight_bound p hp v hv i).trans (by norm_num)
  exact ⟨_,fun _ _=>rfl,hB w hw hr⟩
end
end ColdStartV13.VisitUniformNodalInverse
#print axioms ColdStartV13.VisitUniformNodalInverse.actual
