import ColdStartV13.VisitActualMixedStackProgram
import ColdStartV13.VisitStackScheduledRoutedBudget

namespace ColdStartV13.VisitActualStackMixedDerivative
open ContinuousLinearMap Set MeasureTheory
open ColdStartV13.VisitActualMixedStackProgram ColdStartV13.VisitStackMixedScale
open ColdStartV13.VisitStackScheduledRoutedBudget
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitAncestralStack ColdStartV13.VisitStackDisplacement
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitLocalReadoutGrowth
open ColdStartV13.ComparisonTableBounds ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.GibbsCurvature ColdStartV13.ComparisonPhysicalDraws
open scoped NNReal ContDiff
noncomputable section

/-- First line of the manuscript's stack estimate, in the precise
mixed norm: position and individually scaled raw coordinates as input,
unscaled physical correction as output. Same actual tape, not a
uniform bound for a surrogate chart. -/
theorem actual_ancestral_mixed_derivative {d A K s : ℕ} {κ : ℝ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : Space d→ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : Space d) (hmode : ∀ x,U x₀≤U x) (depth : ℕ)
    (i : Clock (s*A)) (l : List (Clock (s*A))) (hl : l.length≤depth) (hc : l.length≤K) :
    let q₀ := Precision.q A K
    let a₀ := Precision.a A K
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hA hK hdy hCut).1
    ∃ R : Radii l.length, ∃ D : Tape (Space d) l.length→Tape (Space d) l.length,
      (∀ z,‖fderiv ℝ D z‖≤264241152*q₀⁻¹^11*a₀) ∧
      ∀ (g₁ g₂ : ℝ) (z : Input (s*A) (depth+1) d),
        D (scaleTape R (rawTrace g₁ g₂ i z l))=
          obsTrace F hp g₁ g₂ i z l hl-rawTrace g₁ g₂ i z l := by
  intro q₀ a₀ F hp
  have hq : 0<q₀ := (scheduled_row_inputs hA hK hdy hCut).2.1
  have ha : 0<a₀ := Precision.a_pos (by omega)
  let B : NNReal := ⟨3*14680064*q₀⁻¹^9*a₀,by positivity⟩
  let T := B*(2*(2+2*(K:NNReal)))
  obtain ⟨R,P,_,_,hW,hB,hM,hP⟩ :=
    actual_ancestral_mixed_program hA hK hdy hCut hk hSC hU hLip x₀ hmode depth i l hl
  have hBudget : (T:ℝ)≤1/4 ∧ (T:ℝ)≤264241152*q₀⁻¹^11*a₀ :=
    (actual_budget hA hK hdy hCut hc).2
  have hT : T≤1 := NNReal.coe_le_coe.mp (hBudget.1.trans (by norm_num))
  have hBT : B≤T := by
    change B≤B*(2*(2+2*(K:NNReal)))
    have h0 : (1:NNReal)≤2+2*(K:NNReal) :=
      (show (1:NNReal)≤2 by norm_num).trans (le_add_of_nonneg_right zero_le)
    have h1 : (1:NNReal)≤2*(2+2*(K:NNReal)) :=
      (show (1:NNReal)≤2 by norm_num).trans (le_mul_of_one_le_right zero_le h0)
    exact le_mul_of_one_le_right zero_le h1
  have hm := uniform_mixed R P hc hW hB hM hT hBT (le_refl T)
  refine ⟨R,mixedDisp R P,fun z=>(norm_fderiv_le_of_lipschitz (𝕜:=ℝ) (x₀:=z) hm).trans hBudget.2,?_⟩
  intro g₁ g₂ z
  rw [mixed_exact,displacement,(hP g₁ g₂ z).1]

/-- The same mixed price at a continuous endpoint cube clock,
with the exact native final W/G variables and no inherited timing
approximation. -/
theorem actual_endpoint_mixed_derivative {d A K s : ℕ} {κ : ℝ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : Space d→ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : Space d) (hmode : ∀ x,U x₀≤U x) (depth : ℕ)
    (i : Clock (s*A)) (l : List (Clock (s*A))) (hl : l.length≤depth) (hc : l.length+1≤K) (u : UBox) :
    let q₀ := Precision.q A K
    let a₀ := Precision.a A K
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hA hK hdy hCut).1
    let w := rayAt i l hl
    ∃ R : Radii (l.length+1), ∃ D : Tape (Space d) (l.length+1)→Tape (Space d) (l.length+1),
      (∀ z,‖fderiv ℝ D z‖≤264241152*q₀⁻¹^11*a₀) ∧
      ∀ (g₁ g₂ : ℝ) (z : Input (s*A) (depth+1) d),
        D (scaleTape R (rawTrace g₁ g₂ i z l,actualW w z,actualG g₁ g₂ w z))=
          (obsTrace F hp g₁ g₂ i z l hl,actualLocalReadout F g₁ g₂ w u z)-
          (rawTrace g₁ g₂ i z l,actualW w z,actualG g₁ g₂ w z) := by
  intro q₀ a₀ F hp w
  have hq : 0<q₀ := (scheduled_row_inputs hA hK hdy hCut).2.1
  have ha : 0<a₀ := Precision.a_pos (by omega)
  let B : NNReal := ⟨3*14680064*q₀⁻¹^9*a₀,by positivity⟩
  let T := B*(2*(2+2*(K:NNReal)))
  obtain ⟨R,P,_,_,hW,hB,hM,hP⟩ :=
    actual_endpoint_mixed_program hA hK hdy hCut hk hSC hU hLip x₀ hmode depth i l hl u
  have hBudget : (T:ℝ)≤1/4 ∧ (T:ℝ)≤264241152*q₀⁻¹^11*a₀ :=
    (actual_budget hA hK hdy hCut hc).2
  have hT : T≤1 := NNReal.coe_le_coe.mp (hBudget.1.trans (by norm_num))
  have hBT : B≤T := by
    change B≤B*(2*(2+2*(K:NNReal)))
    have h0 : (1:NNReal)≤2+2*(K:NNReal) :=
      (show (1:NNReal)≤2 by norm_num).trans (le_add_of_nonneg_right zero_le)
    have h1 : (1:NNReal)≤2*(2+2*(K:NNReal)) :=
      (show (1:NNReal)≤2 by norm_num).trans (le_mul_of_one_le_right zero_le h0)
    exact le_mul_of_one_le_right zero_le h1
  have hm := uniform_mixed R P hc hW hB hM hT hBT (le_refl T)
  refine ⟨R,mixedDisp R P,fun z=>(norm_fderiv_le_of_lipschitz (𝕜:=ℝ) (x₀:=z) hm).trans hBudget.2,?_⟩
  intro g₁ g₂ z
  let y₀ : Tape (Space d) (l.length+1) := (rawTrace g₁ g₂ i z l,actualW w z,actualG g₁ g₂ w z)
  let y₁ : Tape (Space d) (l.length+1) := (obsTrace F hp g₁ g₂ i z l hl,actualLocalReadout F g₁ g₂ w u z)
  change mixedDisp R P (scaleTape R y₀)=y₁-y₀
  exact (mixed_exact R P y₀).trans (congrArg (fun y : Tape (Space d) (l.length+1)=>y-y₀) (hP g₁ g₂ z))

#print axioms actual_ancestral_mixed_derivative
#print axioms actual_endpoint_mixed_derivative
end
end ColdStartV13.VisitActualStackMixedDerivative
