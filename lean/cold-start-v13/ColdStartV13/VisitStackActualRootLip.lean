import ColdStartV13.VisitRootMomentumThirdJet
import ColdStartV13.VisitStackBiLipschitz
namespace ColdStartV13.VisitRootMomentumInverse
open Set MeasureTheory
open ColdStartV13.ImplicitRowMap ColdStartV13.QuadratureFit ColdStartV13.Quadrature
open ColdStartV13.InitialRow ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.QuadratureError ColdStartV13.QuadratureFitTransfer
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitArrayConditioning
open ColdStartV13.GibbsCurvature ColdStartV13.Precision
open ColdStartV13.VisitContinuousReadoutGrowth ColdStartV13.VisitFiniteRayEnvelope
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonMomentStep
open ColdStartV13.ComparisonTableTree.Frame ColdStartV13.GainActualForwardClock
open ColdStartV13.ForceMixing
open scoped NNReal BigOperators
open ColdStartV13.VisitStackBiLipschitz
noncomputable section
set_option maxHeartbeats 450000
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
omit [CompleteSpace E] in
theorem actual_initial_momentum_diffeomorphism_three_lip {d depth A K s : ℕ} {κ : ℝ}
    (hA : 90 ≤ A) (hK : 16 ≤ K) (hdy : K = 2^s) (hCut : A^2 ≤ K)
    {U : Space d → ℝ} (hk : 1 ≤ κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : Space d) (hmode : ∀ x, U x₀ ≤ U x) (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
    let p := s*A
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hA hK hdy hCut).1
    ∃ e : Space d → Space d ≃ Space d,
       (∀ x z, e x z = z - ∑ j, primitiveWeight p hp v j • F.force (rootRadius p j) (F.rootSolve x z j)) ∧
       (∀ g₁ g₂ (z : Input p (depth+1) d), rootReadout F g₁ g₂ v z =
         z.1.1 + (v/2) • (e z.1.1 (comparisonZ g₁ g₂ z))) ∧
       ContDiff ℝ 3 (fun y : Space d×Space d => e y.1 y.2) ∧
       ContDiff ℝ 3 (fun y : Space d×Space d => (e y.1).symm y.2) ∧
       (∃ K₁ K₂ : NNReal, LipschitzWith K₁ (fun y : Space d×Space d => e y.1 y.2) ∧
         LipschitzWith K₂ (fun y : Space d×Space d => (e y.1).symm y.2)) := by
  intro p F hp
  let f := fun i : Clock p => F.force (rootRadius p i)
  let w := primitiveWeight p hp v
  have hb : (F.rootBound:ℝ) = rowBound p (Precision.q A K) := by
    unfold F posteriorFrame scheduledFrame
    generalize scheduled_row_inputs hA hK hdy hCut = u
    rcases u with ⟨_,_,_,_,_,_,_⟩
    rfl
  have hrow (i : Clock p) : ∑ j, |adjusted (rootMatrix p) (clockTime p) w i j| ≤ (F.rootBound:ℝ) := by
    rw [hb]
    exact root_adjusted_row hp F.q_pos (by nlinarith [F.q_ceil, sq_nonneg (Precision.q A K - 1)]) v hv i
  let e := momentumEquiv (rootMatrix p) (clockTime p) w f F.root_force_lip F.root_row hrow F.root_contract
  have hfor (x z : Space d) : e x z = z - ∑ j, w j • f j (F.rootSolve x z j) := rfl
  have hD (r : ℝ) (hr : 0<r) : ContDiff ℝ 3 (F.force r) := by
    let V := scaledPotential U (a A K)
    let ff := meanForce (gibbs V) V
    have hC : ContDiffOn ℝ 3 (Function.uncurry ff) (Ioi (0:ℝ) ×ˢ (univ : Set (Space d))) :=
      actual_meanForce_joint_smooth hk (a_pos (A:=A) (K:=K) (by omega : 1 ≤ K)) hU hSC hLip x₀ hmode 3
    have he : F.force = ff := by
      unfold F posteriorFrame scheduledFrame
      generalize scheduled_row_inputs hA hK hdy hCut = c
      rcases c with ⟨_,_,_,_,_,_,_⟩
      rfl
    rw [he,← contDiffOn_univ]
    let g : Space d → ℝ × Space d := fun y => (r,y)
    have hg : ContDiff ℝ 3 g := contDiff_const.prodMk contDiff_id
    have hmaps : MapsTo g univ (Ioi (0:ℝ) ×ˢ (univ : Set (Space d))) := fun _ _ => ⟨hr,mem_univ _⟩
    change ContDiffOn ℝ 3 ((Function.uncurry ff) ∘ g) univ
    exact hC.comp hg.contDiffOn hmaps
  have hJ := momentumEquiv_joint_third_jets _ _ _ _ F.root_force_lip
    (fun i => hD _ (rootRadius_bounds p i).1) F.root_row hrow F.root_contract
  refine ⟨e,hfor,?_,hJ.1,hJ.2,root_joint_lip _ _ _ _ F.root_force_lip F.root_row hrow F.root_contract⟩
  intro g₁ g₂ z
  rw [hfor]
  unfold rootReadout
  simp only [rootCoeff_eq_primitive (s*A) hp,neg_mul,neg_smul,mul_smul,Finset.sum_neg_distrib,
    ← Finset.smul_sum,smul_sub]
  have hR (i : Clock p) : forceRay F g₁ g₂ (rootRayIndex i) z =
      f i (F.rootSolve z.1.1 (comparisonZ g₁ g₂ z) i) := by
    simp [forceRay,rootRayIndex,Frame.physicalForce,Frame.physicalCenter,radius,f,p]
  simp only [hR,w,p]
  abel


end
end ColdStartV13.VisitRootMomentumInverse

#print axioms ColdStartV13.VisitRootMomentumInverse.actual_initial_momentum_diffeomorphism_three_lip
