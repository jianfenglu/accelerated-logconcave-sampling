import ColdStartV13.StandardAxiomAudit
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

namespace ColdStartV13.V0808DirectT4ClockScoreChain
open ContinuousLinearMap
open scoped ContDiff
noncomputable section
variable {Z P Q : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

private theorem post_norm (A : P →L[ℝ] Q) :
    ‖compL ℝ Z P Q A‖ ≤ ‖A‖ := by
  apply (compL ℝ Z P Q A).opNorm_le_bound (norm_nonneg _)
  intro B
  exact A.opNorm_comp_le B

private theorem pre_norm (B : Z →L[ℝ] P) :
    ‖(compL ℝ Z P Q).flip B‖ ≤ ‖B‖ := by
  apply ((compL ℝ Z P Q).flip B).opNorm_le_bound (norm_nonneg _)
  intro A
  change ‖A.comp B‖ ≤ ‖B‖*‖A‖
  simpa only [mul_comm ‖B‖ ‖A‖] using A.opNorm_comp_le B

/-- Full spatial operator norms; the parameter of a spatial slice is fixed. -/
theorem composition_norms (F : P→Q) (R : Z→P)
    (hF : ContDiff ℝ 2 F) (hR : ContDiff ℝ 2 R) (z : Z) :
    ‖fderiv ℝ (F ∘ R) z‖ ≤ ‖fderiv ℝ F (R z)‖*‖fderiv ℝ R z‖ ∧
    ‖fderiv ℝ (fderiv ℝ (F ∘ R)) z‖ ≤
      ‖fderiv ℝ F (R z)‖*‖fderiv ℝ (fderiv ℝ R) z‖+
      ‖fderiv ℝ R z‖*(‖fderiv ℝ (fderiv ℝ F) (R z)‖*‖fderiv ℝ R z‖) := by
  let A := fun x=>fderiv ℝ F (R x)
  let B := fderiv ℝ R
  let T := fderiv ℝ (fderiv ℝ F) (R z)
  have hF₁ : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hR₁ : Differentiable ℝ R := hR.differentiable (by norm_num)
  have hF₂ : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m:=1) (by norm_num)).differentiable_one
  have hR₂ : Differentiable ℝ B :=
    (hR.fderiv_right (m:=1) (by norm_num)).differentiable_one
  have hD : fderiv ℝ (F ∘ R) = fun x=>(A x).comp (B x) :=
    funext fun x=>((hF₁ (R x)).hasFDerivAt.comp x (hR₁ x).hasFDerivAt).fderiv
  have hDA : HasFDerivAt A (T.comp (B z)) z :=
    (hF₂ (R z)).hasFDerivAt.comp z (hR₁ z).hasFDerivAt
  have hDD : fderiv ℝ (fderiv ℝ (F ∘ R)) z =
      (compL ℝ Z P Q (A z)).comp (fderiv ℝ B z)+
      ((compL ℝ Z P Q).flip (B z)).comp (T.comp (B z)) := by
    rw [hD]
    exact (hDA.clm_comp (hR₂ z).hasFDerivAt).fderiv
  constructor
  · rw [hD]
    exact (A z).opNorm_comp_le (B z)
  · let C₁ : Z→L[ℝ](Z→L[ℝ]Q) := (compL ℝ Z P Q (A z)).comp (fderiv ℝ B z)
    let C₂ : Z→L[ℝ](Z→L[ℝ]Q) := ((compL ℝ Z P Q).flip (B z)).comp (T.comp (B z))
    have hC₁ : ‖C₁‖≤‖A z‖*‖fderiv ℝ B z‖ :=
      (opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (post_norm (Z:=Z) (A z)) (norm_nonneg _))
    have hC₂ : ‖C₂‖≤‖B z‖*(‖T‖*‖B z‖) :=
      (opNorm_comp_le _ _).trans
        (mul_le_mul (pre_norm (Q:=Q) (B z)) (T.opNorm_comp_le (B z)) (norm_nonneg _) (norm_nonneg _))
    rw [hDD]
    exact (norm_add_le C₁ C₂).trans (add_le_add hC₁ hC₂)

/-- Apply to the existing derivative-Lipschitz inverse read, not a new hypothesis. -/
theorem second_norm_of_first_lip (R : Z→P) (hR : ContDiff ℝ 2 R)
    (K : NNReal) (hLip : LipschitzWith K (fderiv ℝ R)) (z : Z) :
    ‖fderiv ℝ (fderiv ℝ R) z‖ ≤ (K:ℝ) :=
  (((hR.fderiv_right (m:=1) (by norm_num)).differentiable_one z).hasFDerivAt).le_of_lipschitz hLip

end
end ColdStartV13.V0808DirectT4ClockScoreChain
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockScoreChain.composition_norms
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockScoreChain.second_norm_of_first_lip
