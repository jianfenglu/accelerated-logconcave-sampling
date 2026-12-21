import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NoncommRing

/-!
# The exact bounded inverse appearing in the Appendix A gain coefficient

This is the noncommutative Fréchet calculus of J=(I-U)⁻¹, where
the manuscript supplies the prefix U=r∫dotg B. No derivative
or smoothness of the inverse itself is taken as an assumption.
-/
namespace ColdStartV13.V13GainBoundedInverse

open ContinuousLinearMap
open scoped ContDiff

noncomputable section

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] [HasSummableGeomSeries A]

def J (U : E→A) (x : E) : A := Ring.inverse (1 - U x)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAlgebra ℝ A] in
theorem J_mul_left (U : E→A) (x : E) (h : ‖U x‖<1) : (1-U x)*J U x=1 :=
  Ring.mul_inverse_cancel _ (isUnit_one_sub_of_norm_lt_one h)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAlgebra ℝ A] in
theorem J_norm_le_two (U : E→A) (x : E) (h : ‖U x‖≤1/2) (hOne : ‖(1:A)‖≤1) :
    ‖J U x‖≤2 := by
  have hh := J_mul_left U x (h.trans_lt (by norm_num : (1:ℝ)/2<1))
  have he : J U x=1+U x*J U x := by
    rw [sub_mul,one_mul] at hh
    exact eq_add_of_sub_eq hh
  have hB : ‖J U x‖≤1+(1/2)*‖J U x‖ := calc
    _ = ‖1+U x*J U x‖ := congrArg norm he
    _ ≤ ‖(1:A)‖+‖U x*J U x‖ := norm_add_le _ _
    _ ≤ ‖(1:A)‖+‖U x‖*‖J U x‖ := add_le_add le_rfl (norm_mul_le _ _)
    _ ≤ _ := add_le_add hOne (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  linarith

theorem J_contDiff (U : E→A) (hU : ContDiff ℝ ω U) (hu : ∀ x,‖U x‖<1) :
    ContDiff ℝ ω (J U) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hx : ContDiffAt ℝ ω (fun y=>1-U y) x := (contDiff_const.sub hU).contDiffAt
  let u := Units.oneSub (U x) (hu x)
  have h : ContDiffAt ℝ ω Ring.inverse (1-U x) := contDiffAt_ringInverse ℝ u
  exact h.comp x hx

/-- Inverse derivative with the actual multiplication order. -/
theorem J_first (U : E→A) (hU : Differentiable ℝ U) (hu : ∀ x,‖U x‖<1) (x v : E) :
    fderiv ℝ (J U) x v = J U x * fderiv ℝ U x v * J U x := by
  let u := Units.oneSub (U x) (hu x)
  have he : J U x=(↑u⁻¹:A) := Ring.inverse_unit u
  have hx : HasFDerivAt (fun y=>1-U y) (0-fderiv ℝ U x) x :=
    (hasFDerivAt_const (1:A) x).sub (hU x).hasFDerivAt
  have hD := (hasFDerivAt_ringInverse (𝕜:=ℝ) u).comp x hx
  rw [show fderiv ℝ (J U) x = _ from hD.fderiv,he]
  simp only [comp_apply,neg_apply,zero_sub,mulLeftRight_apply,
    mul_neg,neg_mul,neg_neg]

/-- Exact three-term second derivative of the bounded inverse.
Both ordered first-derivative products are retained. -/
theorem J_second (U : E→A) (hU : ContDiff ℝ ω U) (hu : ∀ x,‖U x‖<1)
    (x v w : E) :
    iteratedFDeriv ℝ 2 (J U) x (Fin.snoc (fun _ : Fin 1=>w) v) =
      J U x * (iteratedFDeriv ℝ 2 U x (Fin.snoc (fun _ : Fin 1=>w) v)) * J U x
      + J U x * fderiv ℝ U x w * J U x * fderiv ℝ U x v * J U x
      + J U x * fderiv ℝ U x v * J U x * fderiv ℝ U x w * J U x := by
  let T := fun y=>fderiv ℝ U y v
  have hT₀ : ContDiff ℝ ω (fderiv ℝ U) := hU.fderiv_right (by simp)
  have hT : Differentiable ℝ T := (hT₀.clm_apply (g:=fun _=>v) contDiff_const).differentiable (by simp)
  have hJ := J_contDiff U hU hu
  have hJ₀ : ContDiff ℝ ω (fderiv ℝ (J U)) := hJ.fderiv_right (by simp)
  have hJd : Differentiable ℝ (J U) := hJ.differentiable (by simp)
  have hJT : Differentiable ℝ (fun y=>J U y*T y) := hJd.mul hT
  have he : (fun y=>fderiv ℝ (J U) y v) = fun y=>J U y * T y * J U y :=
    funext fun y=>J_first U (hU.differentiable (by simp)) hu y v
  rw [iteratedFDeriv_succ_apply_right,Fin.init_snoc,Fin.snoc_last,
    ← iteratedFDeriv_clm_apply_const_apply hJ₀ (by simp),
    iteratedFDeriv_one_apply,he,
    fderiv_fun_mul' (hJT x) (hJd x),
    fderiv_fun_mul' (hJd x) (hT x)]
  have h2 : iteratedFDeriv ℝ 2 U x (Fin.snoc (fun _ : Fin 1=>w) v) = fderiv ℝ T x w := by
    rw [iteratedFDeriv_succ_apply_right,Fin.init_snoc,Fin.snoc_last,
      ← iteratedFDeriv_clm_apply_const_apply hT₀ (by simp),iteratedFDeriv_one_apply]
  rw [h2]
  simp only [add_apply,smul_apply,smul_eq_mul,op_smul_eq_mul,
    J_first U (hU.differentiable (by simp)) hu,T]
  noncomm_ring

/-- Dimension-free pointwise derivative cap. This estimates an
operator after the directions are supplied, not every higher tensor
flattening. -/
theorem J_first_norm (U : E→A) (hU : Differentiable ℝ U) (hu : ∀ x,‖U x‖≤1/2)
    (hOne : ‖(1:A)‖≤1) (x v : E) :
    ‖fderiv ℝ (J U) x v‖ ≤ 4*‖fderiv ℝ U x v‖ := by
  have hJ := J_norm_le_two U x (hu x) hOne
  rw [J_first U hU (fun x=>(hu x).trans_lt (by norm_num)) x v]
  calc
    _ ≤ (‖J U x‖*‖fderiv ℝ U x v‖)*‖J U x‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (2*‖fderiv ℝ U x v‖)*2 := by gcongr
    _ = _ := by ring

/-- Dimension-free cap for the two-direction inverse derivative,
with the two noncommutative product terms accounted for separately. -/
theorem J_second_norm (U : E→A) (hU : ContDiff ℝ ω U) (hu : ∀ x,‖U x‖≤1/2)
    (hOne : ‖(1:A)‖≤1) (x v w : E) :
    ‖iteratedFDeriv ℝ 2 (J U) x (Fin.snoc (fun _ : Fin 1=>w) v)‖ ≤
      4*‖iteratedFDeriv ℝ 2 U x (Fin.snoc (fun _ : Fin 1=>w) v)‖ +
        16*‖fderiv ℝ U x v‖*‖fderiv ℝ U x w‖ := by
  let j := J U x
  let a := fderiv ℝ U x v
  let b := fderiv ℝ U x w
  let c := iteratedFDeriv ℝ 2 U x (Fin.snoc (fun _ : Fin 1=>w) v)
  have hj : ‖j‖≤2 := J_norm_le_two U x (hu x) hOne
  have h₁ (d : A) : ‖j*d*j‖≤4*‖d‖ := calc
    _ ≤ (‖j‖*‖d‖)*‖j‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (2*‖d‖)*2 := by gcongr
    _ = _ := by ring
  have h₂ (d e : A) : ‖j*d*j*e*j‖≤8*‖d‖*‖e‖ := calc
    _ ≤ ((4*‖d‖)*‖e‖)*‖j‖ := (norm_mul_le _ _).trans (by
      gcongr
      exact (norm_mul_le _ _).trans (by gcongr; exact h₁ d))
    _ ≤ ((4*‖d‖)*‖e‖)*2 := by gcongr
    _ = _ := by ring
  rw [J_second U hU (fun x=>(hu x).trans_lt (by norm_num))]
  change ‖j*c*j + j*b*j*a*j + j*a*j*b*j‖≤4*‖c‖+16*‖a‖*‖b‖
  calc
    _ ≤ ‖j*c*j‖+‖j*b*j*a*j‖+‖j*a*j*b*j‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ 4*‖c‖+8*‖b‖*‖a‖+8*‖a‖*‖b‖ := add_le_add (add_le_add (h₁ c) (h₂ b a)) (h₂ a b)
    _ = _ := by ring

end
end ColdStartV13.V13GainBoundedInverse
