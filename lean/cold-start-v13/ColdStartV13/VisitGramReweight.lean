import ColdStartV13.VisitGramGeometry
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
The exact pointwise reweighted-gram test in Appendix B. The matrix
norm budget has no dimension factor; the only hypothesis on the
profile is the tested derivative bound supplied by the smooth
operator profile and the coordinate chain rule.
-/

namespace ColdStartV13.VisitGramReweight

open Finset Real ContinuousLinearMap VisitGramGeometry

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {I A : Type*} [Fintype I] [Fintype A]

def shiftedScore (r : ℝ) (u v : E) : E := u-(2/r) • v

omit [FiniteDimensional ℝ E] in
private theorem shifted_score_bound {r : ℝ} (hr : 0 < r) (u v : E) :
    ‖shiftedScore r u v‖^2 ≤ 2*‖u‖^2 + (8/r^2)*‖v‖^2 := by
  have hR : 0 ≤ (2/r:ℝ) := by positivity
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u ((2/r:ℝ) • v)) 2
  unfold shiftedScore
  refine h.trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hR]
  have he : (8/r^2:ℝ)*‖v‖^2 = 2*((2/r:ℝ)*‖v‖)^2 := by
    field_simp
    ring
  rw [he]
  nlinarith [sq_nonneg (‖u‖-((2/r:ℝ)*‖v‖))]

private theorem gram_square_bound (R : E →L[ℝ] F) {r : ℝ} (hR : ‖R‖ ≤ r) :
    ‖gram R‖^2 ≤ r^2*‖R‖^2 := by
  have h := gram_operator_bound R
  calc
    _ ≤ (‖R‖^2)^2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = ‖R‖^2*‖R‖^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hR 2) (by positivity)

theorem gram_reweighted_budget (e : OrthonormalBasis I ℝ E) (R : E →L[ℝ] F)
    (Hd : E →L[ℝ] E) (D : A → E →L[ℝ] F) {r h : ℝ} (hr : 0 < r) (hh : 0 ≤ h)
    (hR : ‖R‖ ≤ r) (u v : E) (hv : ‖v‖^2 ≤ ∑ a, hsSq e (D a)) :
    (h/r^2)*(hsSq e ((gram R).comp Hd)+(∑ a, hsSq e (gramDerivative R (D a)))+
      ‖gram R‖^2*‖shiftedScore r u v‖^2) ≤
      12*h*(hsSq e (R.comp Hd)+(∑ a, hsSq e (D a))+‖R‖^2*‖u‖^2) := by
  let d := ∑ a, hsSq e (D a)
  let c := hsSq e (R.comp Hd)
  let U := ‖R‖^2*‖u‖^2
  have hd : 0 ≤ d := sum_nonneg fun _ _ => hs_nonneg _ _
  have hc : 0 ≤ c := hs_nonneg _ _
  have hU : 0 ≤ U := by unfold U; positivity
  have hRR : ‖R‖^2 ≤ r^2 := pow_le_pow_left₀ (norm_nonneg _) hR 2
  have hCurv : hsSq e ((gram R).comp Hd) ≤ r^2*c :=
    (gram_curvature_bound e R Hd).trans (mul_le_mul_of_nonneg_right hRR hc)
  have hJet : (∑ a, hsSq e (gramDerivative R (D a))) ≤ 4*r^2*d :=
    (gram_derivative_total_bound e R D).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hRR (by norm_num)) hd))
  have hS := shifted_score_bound hr u v
  have hQ : ‖gram R‖^2*‖shiftedScore r u v‖^2 ≤ r^2*(2*U+8*d) := by
    have hV := mul_le_mul_of_nonneg_right hRR (sq_nonneg ‖v‖)
    calc
      _ ≤ (r^2*‖R‖^2)*(2*‖u‖^2+(8/r^2)*‖v‖^2) := by
        exact mul_le_mul (gram_square_bound R hR) hS (sq_nonneg _) (by positivity)
      _ = r^2*(2*U)+8*‖R‖^2*‖v‖^2 := by
        unfold U
        field_simp
      _ ≤ r^2*(2*U)+8*r^2*‖v‖^2 := by nlinarith only [hV]
      _ ≤ _ := by have hM := mul_le_mul_of_nonneg_left hv (sq_nonneg r); nlinarith only [hM]
  have hAll : hsSq e ((gram R).comp Hd)+(∑ a, hsSq e (gramDerivative R (D a)))+
      ‖gram R‖^2*‖shiftedScore r u v‖^2 ≤ r^2*(12*(c+d+U)) := by
    have hC := mul_nonneg (sq_nonneg r) hc
    have hU' := mul_nonneg (sq_nonneg r) hU
    nlinarith only [hCurv,hJet,hQ,hC,hU']
  refine (mul_le_mul_of_nonneg_left hAll (by positivity)).trans_eq ?_
  field_simp
  ring

section Score

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem tilt_score_reweight (h r : V → ℝ) (x v : V)
    (hh : DifferentiableAt ℝ h x) (hr : DifferentiableAt ℝ r x)
    (hx : h x ≠ 0) (hrx : r x ≠ 0) :
    fderiv ℝ (fun z => h z/(r z)^2) x v / (h x/(r x)^2) =
      fderiv ℝ h x v/h x - 2*fderiv ℝ r x v/r x := by
  have hSq := (hr.hasFDerivAt.pow 2)
  have hinv := (hasFDerivAt_inv (pow_ne_zero 2 hrx)).comp x hSq
  have hD := hh.hasFDerivAt.mul hinv
  have hEq : (fun z => h z/(r z)^2) = fun z => h z*((r z)^2)⁻¹ := by
    funext z
    rw [div_eq_mul_inv]
  rw [hEq]
  change fderiv ℝ (h*((fun q : ℝ => q⁻¹) ∘ (fun z => r z^2))) x v / _ = _
  rw [hD.fderiv]
  simp only [add_apply,comp_apply,smul_apply,smul_eq_mul]
  norm_num
  field_simp
  ring

end Score

end
end ColdStartV13.VisitGramReweight
