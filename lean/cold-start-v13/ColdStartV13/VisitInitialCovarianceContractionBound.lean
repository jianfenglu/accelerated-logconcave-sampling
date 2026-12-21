import ColdStartV13.VisitInitialGaussianRegression
import Mathlib.Probability.Moments.CovarianceBilin

namespace ColdStartV13.VisitInitialCovarianceContractionBound
open MeasureTheory ProbabilityTheory Filter InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning
open scoped ENNReal BigOperators RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "e" => EuclideanSpace.basisFun (Fin d) ℝ

private theorem inner_shift_lp (ν : Measure X) [IsProbabilityMeasure ν]
    (h : MemLp (id : X→X) 2 ν) (v b : X) :
    MemLp (fun x=>⟪v,x-b⟫_ℝ) 2 ν := by
  have hL : MemLp (fun x : X=>⟪v,x⟫_ℝ) 2 ν :=
    (h.norm.const_mul ‖v‖).mono' (by fun_prop) (ae_of_all _ (fun x=>abs_real_inner_le_norm v x))
  have he : (fun x=>⟪v,x-b⟫_ℝ)=(fun x=>⟪v,x⟫_ℝ)-(fun _=>⟪v,b⟫_ℝ) := by
    funext x
    exact inner_sub_right v x b
  rw [he]
  exact hL.sub (memLp_const ⟪v,b⟫_ℝ)

/-- Contraction of the true posterior covariance with any real remainder
operator, estimated directly by centered quadratic form, not by a new
matrix spectral theorem or a uniform posterior covariance assumption. -/
theorem contraction_le_trace (ν : Measure X) [IsProbabilityMeasure ν]
    (hn : MemLp (id : X→X) 2 ν) (L : X→L[ℝ]X) :
    |∑ i : Fin d,covarianceBilin ν (L (e i)) (e i)|≤
      ‖L‖ * ∑ i : Fin d,covarianceBilin ν (e i) (e i) := by
  let b := ∫ u : X,u ∂ν
  let h := fun x : X=>x-b
  let A := fun (i : Fin d) (x : X)=>⟪L (e i),h x⟫_ℝ*⟪e i,h x⟫_ℝ
  let B := fun (i : Fin d) (x : X)=>⟪e i,h x⟫_ℝ^2
  have hA (i : Fin d) : Integrable (A i) ν :=
    (inner_shift_lp ν hn (L (e i)) b).integrable_mul
      (inner_shift_lp ν hn (e i) b)
  have hB (i : Fin d) : Integrable (B i) ν :=
    (inner_shift_lp ν hn (e i) b).integrable_sq
  have hCovA (i : Fin d) :
      covarianceBilin ν (L (e i)) (e i)=∫ x,A i x ∂ν := covarianceBilin_apply hn _ _
  have hCovB (i : Fin d) :
      covarianceBilin ν (e i) (e i)=∫ x,B i x ∂ν := by rw [covarianceBilin_apply hn]; simp [B,h,b,pow_two]
  have hSumA (x : X) : (∑ i,A i x)=⟪L (h x),h x⟫_ℝ := by
    have hh := congrArg (fun v : X=>⟪L v,h x⟫_ℝ) ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (h x))
    simp only [map_sum,map_smul,sum_inner,real_inner_smul_left,
      OrthonormalBasis.repr_apply_apply] at hh
    rw [←hh]
    exact Finset.sum_congr rfl (fun j _=>mul_comm _ _)
  have hSumB (x : X) : (∑ i,B i x)=‖h x‖^2 := by
    have hh := congrArg (fun v : X=>⟪v,h x⟫_ℝ) ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (h x))
    simp only [sum_inner,real_inner_smul_left,OrthonormalBasis.repr_apply_apply,
      real_inner_self_eq_norm_sq,←pow_two] at hh
    exact hh
  have hIntA := integrable_finsetSum Finset.univ (fun i _=>hA i)
  have hIntB := integrable_finsetSum Finset.univ (fun i _=>hB i)
  simp_rw [hCovA,hCovB]
  rw [←integral_finsetSum Finset.univ (fun i _=>hA i),
    ←integral_finsetSum Finset.univ (fun i _=>hB i)]
  rw [←integral_const_mul]
  calc
    _ ≤ ∫ x,|∑ i,A i x| ∂ν := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ:=ν) (fun x=>∑ i,A i x))
    _ ≤ _ := by
      apply integral_mono_ae hIntA.norm (hIntB.const_mul ‖L‖)
      exact ae_of_all _ (fun x=>by
        change ‖∑ i,A i x‖≤‖L‖*(∑ i,B i x)
        rw [hSumA,hSumB,Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_right (L.le_opNorm (h x)) (norm_nonneg _)).trans_eq (by ring)))

theorem id_contraction_le (L : X→L[ℝ]X) :
    |∑ i : Fin d,⟪e i,L (e i)⟫_ℝ|≤(d:ℝ)*‖L‖ := by
  calc
    _ ≤ ∑ i : Fin d,|⟪e i,L (e i)⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin d,‖L‖ := by
      apply Finset.sum_le_sum
      intro i _
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [(EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one i,one_mul]
      exact (L.le_opNorm (e i)).trans_eq (by rw [(EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one i,mul_one])
    _ = _ := by simp

#print axioms contraction_le_trace
#print axioms id_contraction_le
end
end ColdStartV13.VisitInitialCovarianceContractionBound
