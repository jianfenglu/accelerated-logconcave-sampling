import ColdStartV13.VisitStackThirdCalculus
import ColdStartV13.VisitStackActualRootPrice
import ColdStartV13.VisitFreshLiteralThird
import ColdStartV13.VisitFreshActualPairJets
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
open ColdStartV13.VisitStackBiLipschitz ColdStartV13.VisitStackPriceCalculus ColdStartV13.VisitFreshRootHigher
open ColdStartV13.VisitStackThirdCalculus ColdStartV13.VisitFreshLiteralThird
open ColdStartV13.VisitFreshActualPairJets ColdStartV13.VisitFreshLiteralPair
open ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshPhysicalSplit
noncomputable section
set_option maxHeartbeats 450000
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
omit [CompleteSpace E] in
theorem actual_initial_momentum_diffeomorphism_three_third_price {d depth A K s : ℕ} {κ : ℝ}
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
       PricedThird (fun y : Space d×Space d => e y.1 y.2) ∧
       Priced (fun y : Space d×Space d => (e y.1).symm y.2) := by
  intro p F hp
  obtain ⟨e,hE,hObs,hC,hI,hP,hPI⟩ := actual_initial_momentum_diffeomorphism_three_price
    (depth:=depth) hA hK hdy hCut hk hSC hU hLip x₀ hmode v hv
  have ha := Precision.a_pos (A:=A) (K:=K) (by omega : 1≤K)
  have hq := Precision.q_pos (A:=A) (K:=K) (by omega : 1≤K)
  let D : NNReal := ⟨704643072*(q A K)⁻¹^5*a A K,by positivity⟩
  refine ⟨e,hE,hObs,hC,hI,⟨hC,hP,D,?_⟩,hPI⟩
  intro z
  have h := actual_initial_third hA hK hdy hCut hk hU hSC hLip x₀ hmode v hv z
  have hEq : (fun y : Space d×Space d => e y.1 y.2) = fun y : Space d×Space d =>
      y.2 - ∑ j,primitiveWeight p hp v j • F.force (rootRadius p j) (F.rootSolve y.1 y.2 j) :=
    funext fun y => hE y.1 y.2
  rw [hEq]
  exact h

end
end ColdStartV13.VisitRootMomentumInverse

#print axioms ColdStartV13.VisitRootMomentumInverse.actual_initial_momentum_diffeomorphism_three_third_price

namespace ColdStartV13.VisitLocalRankTwoInverse
open Set MeasureTheory Real Finset
open ColdStartV13.ImplicitRowMap ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients
open ColdStartV13.VisitShift ColdStartV13.Quadrature ColdStartV13.QuadratureError
open ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonTableTree ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitLocalReadoutGrowth ColdStartV13.VisitScales
open private psize sizes_le thetaW_bound thetaG_bound from ColdStartV13.VisitCoefficients
open scoped NNReal BigOperators
set_option maxHeartbeats 450000
open ColdStartV13.VisitStackBiLipschitz ColdStartV13.VisitLocalChartSecondPrice
open ColdStartV13.VisitFreshRootHigher ColdStartV13.VisitFreshInitialPricing ColdStartV13.GainHessianForce
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitFiniteRayEnvelope
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonMomentStep
open ColdStartV13.GainActualForwardClock ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.GibbsCurvature ColdStartV13.Precision ColdStartV13.ForceMixing
open ColdStartV13.VisitStackThirdCalculus ColdStartV13.VisitFreshLiteralThird
open ColdStartV13.VisitFreshActualPairJets ColdStartV13.VisitFreshLiteralPair
open ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshPhysicalSplit
noncomputable section

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
omit [CompleteSpace E] in
theorem actual_local_block_diffeomorphism_three_third_price {d depth A K s : ℕ} {κ : ℝ}
    (hA : 90 ≤ A) (hK : 16 ≤ K) (hdy : K = 2^s) (hCut : A^2 ≤ K)
    {U : Space d → ℝ} (hk : 1 ≤ κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : Space d) (hmode : ∀ x, U x₀ ≤ U x) (ω : Ray (s*A) depth) (u : UBox) :
    let p := s*A
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let r := radius (Precision.q A K) ω.2.1 (rayPath ω)

    ∃ e : Space d → (Space d×Space d) ≃ (Space d×Space d),
      (∀ g₁ g₂ (z : Input p (depth+1) d), actualLocalReadout F g₁ g₂ ω u z =
        e (centerRay F g₁ g₂ ω z) (actualW ω z,actualG g₁ g₂ ω z)) ∧
      (∀ x b, e x b = (b.1 + ∑ i, thetaW p r (1/2) ((Precision.q A K)^2) (bits A K s)
        u.1 u.2.1 u.2.2 i • F.force (r*scale p ((Precision.q A K)^2) (bits A K s) i)
        (F.localSolve r (radius_bounds F.q_pos F.q_ceil ω.2.1 (rayPath ω)).1
          (radius_bounds F.q_pos F.q_ceil ω.2.1 (rayPath ω)).2 x b.1 b.2 i),
        b.2 + ∑ i, thetaG p r (1/2) ((Precision.q A K)^2) (bits A K s)
        u.1 u.2.2 i • F.force (r*scale p ((Precision.q A K)^2) (bits A K s) i)
        (F.localSolve r (radius_bounds F.q_pos F.q_ceil ω.2.1 (rayPath ω)).1
          (radius_bounds F.q_pos F.q_ceil ω.2.1 (rayPath ω)).2 x b.1 b.2 i))) ∧
      ContDiff ℝ 3 (fun y : Space d×(Space d×Space d) => e y.1 y.2) ∧
      ContDiff ℝ 3 (fun y : Space d×(Space d×Space d) => (e y.1).symm y.2) ∧
      PricedThird (fun y : Space d×(Space d×Space d) => e y.1 y.2) ∧
      ColdStartV13.VisitStackPriceCalculus.Priced (fun y : Space d×(Space d×Space d) => (e y.1).symm y.2) := by
  intro p F r
  obtain ⟨e,hE,hPair,hC,hI,_,_,hP,hPI⟩ := actual_local_block_diffeomorphism_three_price
    hA hK hdy hCut hk hSC hU hLip x₀ hmode ω u
  have hr := radius_bounds F.q_pos F.q_ceil ω.2.1 (rayPath ω)
  have ha := Precision.a_pos (A:=A) (K:=K) (by omega : 1≤K)
  have hq := Precision.q_pos (A:=A) (K:=K) (by omega : 1≤K)
  let D : NNReal := ⟨162*(14680064*(Precision.q A K)⁻¹^9*a A K)*(r⁻¹)^2,by positivity [hr.1]⟩
  refine ⟨e,hE,hPair,hC,hI,⟨hC,⟨_,_,hP⟩,D,?_⟩,⟨_,_,hPI⟩⟩
  intro z
  have h := actual_pair_prices hA hK hdy hCut hk hr.1 hr.2 hU hSC hLip x₀ hmode u z
  have hEq : (fun y : Space d×(Space d×Space d) => e y.1 y.2) =
      fun y => y.2+correction F hr.1 hr.2 u y.1 y.2 := by
    funext y
    rw [hPair]
    rfl
  rw [hEq]
  exact h.2.2.2.2.2.2

end
end ColdStartV13.VisitLocalRankTwoInverse

#print axioms ColdStartV13.VisitLocalRankTwoInverse.actual_local_block_diffeomorphism_three_third_price
