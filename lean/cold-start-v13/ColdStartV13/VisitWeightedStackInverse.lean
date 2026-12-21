import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ColdStartV13.VisitWeightedStackInverse
open ContinuousLinearMap
open scoped InnerProduct

noncomputable section
variable {E H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- This is the rectangular Hessian-weight price used for J^{-T}.
The same B appears on both sides; no eigenvalue lower bound, no
division by an input radius, and no Euclidean surrogate are needed. -/
theorem inverse_adjoint_weighted
    (J : E ≃L[ℝ] E) (B : E→L[ℝ]H) {δ : ℝ}
    (hsmall : δ*‖B‖<1)
    (hJ : ∀ z,‖(J.toContinuousLinearMap.adjoint-ContinuousLinearMap.id ℝ E) z‖≤δ*‖B z‖)
    (z : E) :
    ‖B (J.symm.toContinuousLinearMap.adjoint z)‖≤‖B z‖/(1-δ*‖B‖) := by
  let y := J.symm.toContinuousLinearMap.adjoint z
  let A := J.toContinuousLinearMap.adjoint-ContinuousLinearMap.id ℝ E
  have hI : J.symm.toContinuousLinearMap.comp J.toContinuousLinearMap=ContinuousLinearMap.id ℝ E := by
    ext u
    exact J.symm_apply_apply u
  have hJa : J.toContinuousLinearMap.adjoint y=z := by
    have h := congrArg (fun K : E→L[ℝ]E=>K.adjoint z) hI
    rw [adjoint_comp,comp_apply,adjoint_id,id_apply] at h
    exact h
  have he : y=z-A y := by
    simp only [A,sub_apply,id_apply,hJa,sub_sub_cancel]
  have hB : ‖B y‖≤‖B z‖+δ*‖B‖*‖B y‖ := by
    calc
      _ = ‖B z-B (A y)‖ := by conv_lhs => rw [he,map_sub]
      _ ≤ ‖B z‖+‖B (A y)‖ := norm_sub_le _ _
      _ ≤ ‖B z‖+‖B‖*(δ*‖B y‖) :=
        add_le_add (le_refl _) ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hJ y) (norm_nonneg _)))
      _ = _ := by ring
  apply (le_div_iff₀ (sub_pos.mpr hsmall)).2
  change ‖B y‖*(1-δ*‖B‖)≤‖B z‖
  nlinarith only [hB]

/-- The weighted estimate for the literal inverse matrix tangent:
every appearance of the tested score is paid in the common original
Hessian geometry, not converted to an unweighted worst-direction norm. -/
theorem inverse_adjoint_tangent_weighted
    (J : E ≃L[ℝ] E) (B : E→L[ℝ]H) {δ L : ℝ} (hL : 0≤L)
    (hsmall : δ*‖B‖<1)
    (hJ : ∀ z,‖(J.toContinuousLinearMap.adjoint-ContinuousLinearMap.id ℝ E) z‖≤δ*‖B z‖)
    (D : E→L[ℝ]E) (hD : ∀ z,‖D.adjoint z‖≤L*‖B z‖) (z : E) :
    ‖-(J.symm.toContinuousLinearMap.adjoint (D.adjoint (J.symm.toContinuousLinearMap.adjoint z)))‖
       ≤ ‖J.symm.toContinuousLinearMap‖*L*(‖B z‖/(1-δ*‖B‖)) := by
  rw [norm_neg]
  have h := inverse_adjoint_weighted J B hsmall hJ z
  calc
    _ ≤ ‖J.symm.toContinuousLinearMap.adjoint‖ *
        ‖D.adjoint (J.symm.toContinuousLinearMap.adjoint z)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖J.symm.toContinuousLinearMap.adjoint‖*(L*‖B (J.symm.toContinuousLinearMap.adjoint z)‖) :=
       mul_le_mul_of_nonneg_left (hD _) (norm_nonneg _)
    _ ≤ ‖J.symm.toContinuousLinearMap.adjoint‖*(L*(‖B z‖/(1-δ*‖B‖))) :=
       mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hL) (norm_nonneg _)
    _ = _ := by rw [adjoint.norm_map,mul_assoc]

#print axioms inverse_adjoint_weighted
#print axioms inverse_adjoint_tangent_weighted
end
end ColdStartV13.VisitWeightedStackInverse
