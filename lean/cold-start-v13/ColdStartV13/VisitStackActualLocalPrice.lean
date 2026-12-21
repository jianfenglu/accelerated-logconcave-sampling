import ColdStartV13.VisitLocalChartSecondPrice
import ColdStartV13.VisitLocalRankTwoThirdJet
import ColdStartV13.VisitStackBiLipschitz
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
noncomputable section

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
omit [CompleteSpace E] in
theorem actual_local_block_diffeomorphism_three_price {d depth A K s : ℕ} {κ : ℝ}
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
      (∃ K₁ K₂ : NNReal, Price (fun y : Space d×(Space d×Space d) => e y.1 y.2) K₁ K₂ ∧
        Price (fun y : Space d×(Space d×Space d) => (e y.1).symm y.2) K₁ K₂) := by
  intro p F r
  let q := Precision.q A K
  let L := (bits A K s:ℝ)
  have hr := radius_bounds F.q_pos F.q_ceil ω.2.1 (rayPath ω)
  let s₀ := fun i => r*tAt p (q^2) i
  let s₁ := fun i => r*θAt p (q^2) L i
  let w₀ := thetaW p r (1/2) (q^2) L u.1 u.2.1 u.2.2
  let w₁ := thetaG p r (1/2) (q^2) L u.1 u.2.2
  let f := fun i : Cube p => F.force (r*scale p (q^2) L i)
  let M := localMatrix p q L r
  have hb : (F.localBound:ℝ) = rowBound p q := by
    unfold F posteriorFrame scheduledFrame
    generalize scheduled_row_inputs hA hK hdy hCut = c
    rcases c with ⟨_,_,_,_,_,_,_⟩
    rfl
  have hh := scheduled_row_inputs hA hK hdy hCut
  have hB (i : Cube p) : ∑ j, |minusTwo M s₀ s₁ w₀ w₁ i j| ≤ (F.localBound:ℝ) := by
    rw [hb]
    exact local_inverse_row_bound hr.1 hr.2 F.q_pos F.q_ceil F.L_floor hh.2.2.2.2.1 hh.2.2.2.2.2.1 u i
  let e := blockEquiv M s₀ s₁ w₀ w₁ f (F.local_force_lip hr.1 hr.2) (F.local_row r hr.1 hr.2) hB F.local_contract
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
  have hsf (i : Cube p) : ContDiff ℝ 3 (f i) := hD _ (mul_pos hr.1
    (scale_bounds (p:=p) (sq_pos_of_pos F.q_pos) F.q_ceil F.L_floor i).1)
  have hJ := blockEquiv_joint_third_jets _ _ _ _ _ _ (F.local_force_lip hr.1 hr.2) hsf
    (F.local_row r hr.1 hr.2) hB F.local_contract
  let hmin := r*(q^2/2)
  have hminP : 0 < hmin := mul_pos hr.1 (div_pos (sq_pos_of_pos F.q_pos) two_pos)
  have ha := a_pos (A:=A) (K:=K) (by omega : 1 ≤ K)
  let m : NNReal := ⟨8*a A K/hmin, by positivity⟩
  have hForce : F.force = meanForce (gibbs (scaledPotential U (a A K))) (scaledPotential U (a A K)) := by
    unfold F posteriorFrame scheduledFrame
    generalize scheduled_row_inputs hA hK hdy hCut = c
    rcases c with ⟨_,_,_,_,_,_,_⟩
    rfl
  have hPrice (j : Cube p) : Price (f j) F.lip m := by
    refine ⟨(hsf j).differentiable (by norm_num),F.local_force_lip hr.1 hr.2 j,?_⟩
    have hs := scale_bounds (p:=p) (sq_pos_of_pos F.q_pos) F.q_ceil F.L_floor j
    have h₁ : hmin ≤ r*scale p (q^2) L j :=
      mul_le_mul_of_nonneg_left
        (geometry (sq_pos_of_pos F.q_pos) F.q_ceil F.L_floor j).radial_bounds.2.2.1 hr.1.le
    apply lipschitzWith_of_nnnorm_fderiv_le ((hsf j).fderiv_right (m:=1) (by norm_num)).differentiable_one
    intro y
    apply NNReal.coe_le_coe.mp
    change ‖fderiv ℝ (fderiv ℝ (F.force (r*scale p (q^2) L j))) y‖ ≤ 8*a A K/hmin
    rw [hForce]
    exact (v13_force_hessian_norm hk ha (mul_pos hr.1 hs.1)
      ((mul_le_mul_of_nonneg_left hs.2 hr.1.le).trans (by simpa using hr.2))
      hU hSC hLip x₀ hmode y).trans (div_le_div_of_nonneg_left (by positivity) hminP h₁)
  have hP := blockEquiv_second_price M s₀ s₁ w₀ w₁ f hPrice
    (fun j => (hsf j).of_le (by norm_num)) (F.local_row r hr.1 hr.2) hB F.local_contract
  exact ⟨e,fun _ _ _ => rfl,fun _ _ => rfl,hJ.1,hJ.2,hP⟩


end
end ColdStartV13.VisitLocalRankTwoInverse

#print axioms ColdStartV13.VisitLocalRankTwoInverse.actual_local_block_diffeomorphism_three_price
