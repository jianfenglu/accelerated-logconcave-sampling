import ColdStartV13.ImplicitRowBlockHessian

/-!
# Exact affine coefficient budget for physical gain centers

The center slot has coefficient r and the Gaussian gain slots
have coefficients r·g_j. Splitting in x/r and Z thus costs at
most 2r whenever the gain column has squared length at most one.
-/

namespace ColdStartV13.RegSpaceGainAffineBudget

open Finset
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.ImplicitRowBlockLift

noncomputable section

universe u
variable {J ι : Type u} [Fintype J] [Fintype ι] [DecidableEq J] [DecidableEq ι]

def gainAffineCoefficients (r : ℝ) (g : J→ℝ) : Option J→ℝ
  | none => r
  | some j => r*g j

omit [DecidableEq J] [Fintype ι] [DecidableEq ι] in
theorem gainAffine_energy (r : ℝ) (g : J→ℝ) :
    energy (gainAffineCoefficients r g) = r^2*(1+energy g) := by
  unfold energy
  rw [Fintype.sum_option]
  simp only [gainAffineCoefficients,mul_pow,← mul_sum,mul_add,mul_one]

omit [DecidableEq J] [Fintype ι] [DecidableEq ι] in
theorem gainAffine_scaled_energy (r : ℝ) (g : J→ℝ) (hr : 0<r) (hg : energy g≤1) :
    energy (fun j=>gainAffineCoefficients r g j/(2*r))≤1 := by
  have h (j : Option J) :
      (fun j=>gainAffineCoefficients r g j/(2*r)) j = (2*r)⁻¹*gainAffineCoefficients r g j := by
    simp [div_eq_mul_inv,mul_comm]
  have he : energy (fun j=>gainAffineCoefficients r g j/(2*r)) =
      ((2*r)⁻¹)^2*energy (gainAffineCoefficients r g) := by
    unfold energy
    simp_rw [h,mul_pow,← mul_sum]
  rw [he,gainAffine_energy]
  have hh : ((2*r)⁻¹)^2*(r^2*(1+energy g))=(1+energy g)/4 := by field_simp; ring
  rw [hh]
  linarith

omit [DecidableEq ι] in
/-- Physical center read has at most the manuscript b=2r
operator norm, including every true input block. -/
theorem physical_gain_affine_norm (out : Option J) (r : ℝ) (g : J→ℝ)
    (hr : 0<r) (hg : energy g≤1) :
    ‖(includeBlock (ι:=ι) out).comp (scalarRead (ι:=ι) (gainAffineCoefficients r g))‖≤2*r := by
  let a : Option J→ℝ := fun j=>gainAffineCoefficients r g j/(2*r)
  let P := (includeBlock (ι:=ι) out).comp (scalarRead (ι:=ι) a)
  have hp := lifted_scalarRead_norm_le (ι:=ι) out a (gainAffine_scaled_energy r g hr hg)
  have he : (includeBlock (ι:=ι) out).comp (scalarRead (ι:=ι) (gainAffineCoefficients r g))=(2*r) • P := by
    ext v i
    simp only [ContinuousLinearMap.comp_apply,smul_apply,includeBlock_apply,
      PiLp.smul_apply,smul_eq_mul,scalarRead_apply,P]
    split
    · rw [mul_sum]
      apply sum_congr rfl
      intro j _
      change gainAffineCoefficients r g j * v (j,i.2) =
        (2*r)*((gainAffineCoefficients r g j/(2*r))*v (j,i.2))
      field_simp [hr.ne']
    · rw [mul_zero]
  rw [he,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (mul_one _)

end
end ColdStartV13.RegSpaceGainAffineBudget
