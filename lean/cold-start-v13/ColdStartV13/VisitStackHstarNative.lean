import ColdStartV13.VisitStackHstarActive
import ColdStartV13.VisitStackHstarNumerics
import ColdStartV13.VisitStackInitialWeightConnector
import ColdStartV13.VisitStackSameFibre

open Set MeasureTheory Finset ContinuousLinearMap InnerProductSpace
open scoped ContDiff NNReal BigOperators
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitScheduledInverseScore
open ColdStartV13.VisitScheduledAccuracy ColdStartV13.VisitGramGeometry ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitGrid ColdStartV13.VisitInitialFejerSupport ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackArrayScale
open ColdStartV13.VisitStackArrayRows ColdStartV13.VisitStackMixedScale ColdStartV13.VisitStackNativeLeaves
open ColdStartV13.VisitStackNativeFibreChart ColdStartV13.VisitStackInitialOnlyAdjoint
open ColdStartV13.VisitStackActualRootJacobian ColdStartV13.VisitStackPhysicalJetField ColdStartV13.VisitStackFlatRows
open ColdStartV13.VisitStackScalarColumn ColdStartV13.VisitStackWholeNativeDerivative
open ColdStartV13.VisitStackScheduleNativeProbe ColdStartV13.VisitPositionFixedStackChart
open ColdStartV13.VisitStackSameFibre ColdStartV13.VisitStackAmbientCurvature
open ColdStartV13.VisitStackDiscreteAmbientMatch ColdStartV13.VisitStackAmbientCount
open ColdStartV13.VisitStackPureGlobalFirst ColdStartV13.VisitStackAmbientExtension
open ColdStartV13.VisitStackHstarActive ColdStartV13.VisitStackHstarNumerics
open ColdStartV13.VisitStackInitialWeightConnector
namespace ColdStartV13.VisitStackHstarNative
noncomputable section
variable {d n:ℕ}
local notation "E"=>V (Fin d)
local notation "A"=>Array E n
local notation "Z"=>V (Idx n×Fin d)

theorem includeAdj {B:Type} [Fintype B] [DecidableEq B] (b:B):
    (includeBlock (ι:=Fin d) b).adjoint=projectBlock b:=by
  ext1 z
  apply ext_inner_left ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [EuclideanSpace.inner_eq_star_dotProduct,Pi.star_apply,star_trivial,dotProduct,
    Fintype.sum_prod_type]
  change (∑ c:B,∑ i:Fin d,z (c,i)*(includeBlock b v) (c,i))=∑ i:Fin d,(projectBlock b z) i*v i
  simp only [includeBlock_apply,projectBlock_apply]
  rw [Finset.sum_comm]
  simp [mul_ite]

/-- The complete original H_* weight at one physical fixed-observation
fibre. The true root inverse transpose stays on the initial row, and
its H_* norm costs at most twice the original tested root norm. Neither
the feedback nor the local row count charges the ambient dimension. -/
theorem actual_tested {B K s:ℕ} (hB:90≤B) (hK:16≤K) (hdy:K=2^s) (hCut:B^2≤K) (hn:n≤K)
    {U:E→ℝ} {κ:ℝ} (hk:1≤κ) (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀:E) (hmode:∀x,U x₀≤U x)
    (R:Radii n) (P:Program E n) (hs:smooth 3 P)
    (hP:Realized (posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode)
      (scheduled_row_inputs hB hK hdy hCut).1 R P)
    (hFib:KnownFibres P) (hR:unitRadii R) (hw:weightsOk (scaled R P))
    (hb:smallBlocks (rowPrice B K hK) (scaled R P)) (hm:mixedBlocks (rowPrice B K hK) R P):
    let q₀:=Precision.q B K
    let a:=Precision.a B K
    let F:=posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ:=gibbs (scaledPotential U a)
    ∃ (c:E×A≃E×A) (hc:∀y,(c y).1=y.1) (he:ContDiff ℝ 1 c) (hi:ContDiff ℝ 1 c.symm)
      (H:Reads E n→E→ℝ), (∀y,(c y).2=observedArray P y) ∧ DiscreteH F μ R H ∧
      ∀ (x:E) (a':A), ∃ (root:Clock (s*B)→Point d) (rows:Fin n→Cube (s*B)→Point d),
        let α:=fun y=>input c y a'
        let ρ:=nativeRead R P (x,α x)
        let Q:=projectBlock (ι:=Fin d) (rootIdx n)
        let j:=fun y=>fullJacobian c hc he hi y (α y)
        ∀(C:Completion d n), let T:=complete C root rows
          (∀i (w:E),IntervalIntegrable (fun t=>energy U a (T.flow i t) w) volume 0 (T.duration i)) →
          (∀z,H ρ z=discreteEnergy U a T (activeRoots (s*B)) z) ∧
          ∀{I:Type} [Fintype I] (e:OrthonormalBasis I ℝ E) (w:Array ℝ n) (z:E),
            let W:=fun y=>liftField P (colArray w z) (y,α y)
            let N:=fun y=>(j y).symm.toContinuousLinearMap.adjoint (Q.adjoint z)-Q.adjoint z
            let y₀:=Q ((j x).symm.toContinuousLinearMap.adjoint (Q.adjoint z))
            let V:=Hstar U a T
            ((j x).symm.toContinuousLinearMap.adjoint (Q.adjoint z)=Q.adjoint y₀) ∧
            ‖flatten (d:=d) (W x)‖^2≤commonPrice q₀ a*‖w‖^2*V z ∧
            hsSq e ((flatten (d:=d)).comp ((forward R).comp (fderiv ℝ W x)))≤
              commonPrice q₀ a*‖w‖^2*V z ∧
            hsSq e (fderiv ℝ N x)≤commonPrice q₀ a*V z ∧
            V y₀≤4*V z:=by
  classical
  intro q₀ a F μ
  obtain ⟨c,hc,he,hi,H,hObs,hDisc,hPrices⟩:=
    shared_prices hB hK hdy hCut hn hk hU hsc hLip x₀ hmode R P hs hP hFib hR hw hb hm
  have hq:0<q₀:=F.q_pos
  have hq₂:q₀≤1/2:=(scheduled_row_inputs hB hK hdy hCut).2.2.1
  have ha:0<a:=Precision.a_pos (by omega)
  have hkq:(K:ℝ)≤q₀⁻¹:=schedule_depth_le_inverse_q hK (by omega)
  have hN:(n:ℝ)≤q₀⁻¹:=(by exact_mod_cast hn : (n:ℝ)≤K).trans hkq
  have hCard:(Fintype.card (Cube (s*B)):ℝ)≤8*q₀⁻¹:=(comparison_grid_count hB hK hdy).2
  have hNum:=prices hq hq₂ hB hN hCard
  refine ⟨c,hc,he,hi,H,hObs,hDisc,?_⟩
  intro x a'
  let α:=fun y=>input c y a'
  let xread:=nativeRead R P (x,α x)
  obtain ⟨root,rows,hRows⟩:=native_rows hq hq₂ F.L_floor F hDisc xread
  refine ⟨root,rows,?_⟩
  intro α' ρ Q j C T hInt
  let V:=Hstar U a T
  have hPos(D:Point d) (z:E):0≤energy U a D z:=
    (point_energy hk ha hsc (hU.differentiable (by norm_num)) hLip x₀ hmode D z).1
  have hW(z:E):H ρ z≤V z:=(hRows z).le.trans (discrete_le_Hstar U a T hPos z)
  have hCap(z:E):V z≤(21*q₀⁻¹^2*a)*‖z‖^2:=
    (Hstar_le_full U a T hPos z).trans (table_ambient hB hK hdy hCut hn hk ha hsc
      (hU.differentiable (by norm_num)) hLip x₀ hmode T z (fun i=>hInt i z))
  refine ⟨hRows,?_⟩
  intro I hfI e w z W N y₀ V'
  have hQadj:Q.adjoint=includeBlock (rootIdx n):=by
    change (projectBlock (ι:=Fin d) (rootIdx n)).adjoint=_
    rw [←includeAdj,adjoint_adjoint]
  have hQU(y:E):Q (Q.adjoint y)=y:=by
    rw [hQadj]
    apply PiLp.ext
    intro i
    simp [Q]
  have hs₁:smooth 1 P:=smooth_mono (by norm_num) P hs
  let jr:=rootJacobian P hs₁ c hc he hi hObs x (α x)
  have hRoo:∀u:Z,Q (j x u)=jr (Q u):=fun u=>
    (root_commutes P hs₁ c hc he hi hObs x (α x) u).trans
      (rootJacobian_eq P hs₁ c hc he hi hObs x (α x) (Q u)).symm
  have hRoot:=inverse_root Q (j x) jr hRoo z
  have hy:y₀=jr.symm.toContinuousLinearMap.adjoint z:=by
    change Q ((j x).symm.toContinuousLinearMap.adjoint (Q.adjoint z))=_
    rw [hRoot,hQU]
  have h0:=hPrices e x a' w z
  have hVpos:0≤V z:=Hstar_nonneg U a T hPos z
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [hy]
    exact hRoot
  · exact h0.1.trans ((mul_le_mul_of_nonneg_left (hW z) (by unfold firstC;positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNum.1 (sq_nonneg ‖w‖)) hVpos))
  · exact h0.2.1.trans ((mul_le_mul_of_nonneg_left (hW z) (by unfold secondC firstC;positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNum.2.1 (sq_nonneg ‖w‖)) hVpos))
  · exact h0.2.2.2.trans ((mul_le_mul_of_nonneg_left (hW z) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hNum.2.2.1 hVpos))
  · let Δ:=Q (N x)
    have hQnorm:‖Q‖≤1:=projection_norm (rootIdx n)
    have hΔ:‖Δ‖≤‖N x‖:=(Q.le_opNorm (N x)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hQnorm)
    have hΔ₂:‖Δ‖^2≤((12*priceC q₀)^2*a)*V z:=
      ((pow_le_pow_left₀ (norm_nonneg _) hΔ 2).trans h0.2.2.1).trans
        (mul_le_mul_of_nonneg_left (hW z) (by positivity))
    have hD:V Δ≤V z:=by
      calc
        _ ≤ (21*q₀⁻¹^2*a)*‖Δ‖^2 := hCap Δ
        _ ≤ (21*q₀⁻¹^2*a)*(((12*priceC q₀)^2*a)*V z) :=
          mul_le_mul_of_nonneg_left hΔ₂ (by positivity)
        _ ≤ _ := by
          rw [←mul_assoc]
          exact mul_le_of_le_one_left (Hstar_nonneg U a T hPos z) hNum.2.2.2
    have hY:y₀=z+Δ:=by
      dsimp only [Δ,N,y₀]
      rw [map_sub,hQU]
      abel
    change V y₀≤4*V z
    rw [hY]
    exact (Hstar_add U a T hPos hInt z Δ).trans (by linarith only [hD])
end
end ColdStartV13.VisitStackHstarNative
#print axioms ColdStartV13.VisitStackHstarNative.actual_tested
