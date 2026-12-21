import ColdStartV13.VisitFreshLiteralPair
import ColdStartV13.VisitStackDisplacement

namespace ColdStartV13.VisitScaledLocalStack
open Set MeasureTheory
open ColdStartV13.VisitFreshLiteralPair ColdStartV13.VisitFreshPhysicalTriple ColdStartV13.VisitFreshLocalRows
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds ColdStartV13.GaussianSobolev
open ColdStartV13.GibbsCurvature ColdStartV13.ScheduledComparisonLaw
open scoped ContDiff NNReal

noncomputable section

/-- Exact local term of the scaled stack: the unscaled tape displacement
as a function of the original center and scaled tape rA has a first
operator norm price independent of the inverse radius. -/
theorem scaled_pair_displacement {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ r : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x) (u : Times) :
    let F := posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let φ := fun z : Triple (Fin d) => correction F hr hr1 u z.1 (r⁻¹ • z.2)
    ContDiff ℝ ω φ ∧ ∀ z, ‖fderiv ℝ φ z‖ ≤ 3*14680064*(Precision.q B K)⁻¹^9*Precision.a B K := by
  intro F φ
  let g := scaledCorrection F hr hr1 u (0 : V (Fin d))
  let P : Triple (Fin d) →L[ℝ] Triple (Fin d) :=
    r⁻¹ • ContinuousLinearMap.id ℝ (Triple (Fin d))
  have he : φ = g ∘ P := by
    funext z
    change correction F hr hr1 u z.1 (r⁻¹ • z.2) =
      correction F hr hr1 u (0+r • (r⁻¹ • z.1)) (r⁻¹ • z.2)
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul,zero_add]
  have hG (z : Triple (Fin d)) :=
    scheduled_scaled_pair_derivatives hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode 0 u z
      (n:=1) (by decide) (by decide)
  have hs : ContDiff ℝ ω g := (hG 0).1
  refine ⟨he ▸ hs.comp P.contDiff,fun z => ?_⟩
  have hP : ‖P‖ ≤ r⁻¹ := by
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hr.le) ContinuousLinearMap.norm_id_le
  have hD := (hG (P z)).2
  change ‖iteratedFDeriv ℝ 1 g (P z)‖ ≤ _ at hD
  rw [norm_iteratedFDeriv_one] at hD
  have hdf : fderiv ℝ (g ∘ P) z = (fderiv ℝ g (P z)).comp P :=
    ((hs.differentiable (by simp) (P z)).hasFDerivAt.comp z P.hasFDerivAt).fderiv
  rw [he,hdf]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h := mul_le_mul hD hP (norm_nonneg P) (by
    have hq := (scheduled_row_inputs hB hK hdy hCut).2.1
    have ha := Precision.a_pos (A:=B) (K:=K) (by omega : 1≤K)
    positivity)
  refine h.trans_eq ?_
  norm_num
  field_simp; ring

#print axioms scaled_pair_displacement
end
end ColdStartV13.VisitScaledLocalStack
