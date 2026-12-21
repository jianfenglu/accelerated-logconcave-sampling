import ColdStartV13.VisitActualScaledStackProgram
import ColdStartV13.VisitStackInverseUniform
namespace ColdStartV13.VisitActualScaledStackLipschitz
open Set MeasureTheory
open ColdStartV13.VisitActualScaledStackProgram
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitAncestralStack ColdStartV13.VisitStackDisplacement
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.VisitArrayConditioning
open ColdStartV13.ComparisonTableBounds ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.GibbsCurvature ColdStartV13.ComparisonPhysicalDraws
open scoped NNReal ContDiff
noncomputable section

/-- The exact physical chronological stack is uniformly close to the
identity in its individually radius-scaled coordinates, including the
original position coordinate. The preserved path identification is on
the actual common input tape, and the perturbation is smaller than
one quarter with explicit fixed q exponent. -/
theorem actual_scaled_ancestral_lip {d A K s : ℕ} {κ : ℝ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : Space d→ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : Space d) (hmode : ∀ x,U x₀≤U x) (depth : ℕ)
    (i : Clock (s*A)) (l : List (Clock (s*A))) (hl : l.length≤depth) (hK' : l.length≤K) :
    let q₀ := Precision.q A K
    let a₀ := Precision.a A K
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hA hK hdy hCut).1
    ∃ r : Radii l.length, ∃ C : Tape (Space d) l.length→Tape (Space d) l.length,
      (∃ T : NNReal,(T:ℝ)≤1/4 ∧ (T:ℝ)≤264241152*q₀⁻¹^11*a₀ ∧
        LipschitzWith T (displacement C)) ∧
      ∀ (g₁ g₂ : ℝ) (z : Input (s*A) (depth+1) d),
        C (scaleTape r (rawTrace g₁ g₂ i z l))=scaleTape r (obsTrace F hp g₁ g₂ i z l hl) := by
  intro q₀ a₀ F hp
  obtain ⟨r,P,hW,hB,hP⟩ := actual_ancestral_scaled_program hA hK hdy hCut hk hSC hU hLip x₀ hmode depth i l hl
  have hq : 0<q₀ := (scheduled_row_inputs hA hK hdy hCut).2.1
  have ha : 0<a₀ := Precision.a_pos (by omega)
  let B : NNReal := ⟨3*14680064*q₀⁻¹^9*a₀,by positivity⟩
  let T := B*(2*(2+2*(K:NNReal)))
  have hT : (T:ℝ)≤((K:ℝ)+1)*(1+2*(K:ℝ))*(B:ℝ) := by
    change (B:ℝ)*(2*(2+2*(K:ℝ)))≤_
    have hkR : (16:ℝ)≤K := by exact_mod_cast hK
    have hn : 2*(2+2*(K:ℝ))≤((K:ℝ)+1)*(1+2*(K:ℝ)) := by
      nlinarith only [hkR,mul_nonneg (show 0≤(K:ℝ)+1 by positivity)
        (show 0≤2*(K:ℝ)-3 by linarith)]
    simpa only [mul_comm (B:ℝ)] using mul_le_mul_of_nonneg_right hn B.coe_nonneg
  have hquarter : (T:ℝ)≤1/4 := hT.trans (ColdStartV13.VisitStackInverseUniform.scheduled_quarter hA hK hdy hCut)
  have hbound : (T:ℝ)≤264241152*q₀⁻¹^11*a₀ := hT.trans
    (ColdStartV13.VisitStackBudget.schedule_stack_small hA hK hdy hCut).2
  have hsmall : T≤1 := NNReal.coe_le_coe.mp (hquarter.trans (by norm_num))
  have hBT : B≤T := by
    change B≤B*(2*(2+2*(K:NNReal)))
    have h0 : (1:NNReal)≤2+2*(K:NNReal) :=
      (show (1:NNReal)≤2 by norm_num).trans (le_add_of_nonneg_right zero_le)
    have h1 : (1:NNReal)≤2*(2+2*(K:NNReal)) :=
      (show (1:NNReal)≤2 by norm_num).trans (le_mul_of_one_le_right zero_le h0)
    exact le_mul_of_one_le_right zero_le h1
  have hC := uniform_prefix (scaled r P) hK' hW hB hsmall hBT (le_refl T)
  refine ⟨r,chart (scaled r P),⟨T,hquarter,hbound,hC⟩,?_⟩
  intro g₁ g₂ z
  rw [(center_and_chart_conjugate r P).2,(hP g₁ g₂ z).1]

#print axioms actual_scaled_ancestral_lip
end
end ColdStartV13.VisitActualScaledStackLipschitz
