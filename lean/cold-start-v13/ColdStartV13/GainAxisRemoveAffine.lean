import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Removing the affine Gaussian readout changes only the first derivative. -/
open scoped ContDiff
namespace ColdStartV13.GainAxisRemoveAffine

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem iteratedFDeriv_clm_zero (L : E→L[ℝ]F) {n : ℕ} (hn : 1<n) (x : E) :
    iteratedFDeriv ℝ n L x = 0 := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
  ext m
  rw [iteratedFDeriv_succ_apply_right]
  simp [ContinuousLinearMap.fderiv,iteratedFDeriv_succ_const]

/-- At order at least two, a terminal flow and its displacement from
its Gaussian input have identical derivatives as multilinear maps. -/
theorem iteratedFDeriv_sub_readout (f : E→F) (L : E→L[ℝ]F)
    {n : ℕ} (hn : 1<n) (h : ContDiff ℝ n (fun y=>f y-L y)) (x : E) :
    iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n (fun y=>f y-L y) x := by
  have eq : f = (fun y=>f y-L y)+L := by
    funext y
    exact (sub_add_cancel (f y) (L y)).symm
  conv_lhs => rw [eq]
  rw [iteratedFDeriv_add_apply h.contDiffAt L.contDiff.contDiffAt,
    iteratedFDeriv_clm_zero L hn,add_zero]

/-- The terminal second and third raw derivatives retain the same r²
prefactor under h=rR; a physical center slot costs exactly 1/r. -/
theorem axis_raw_second_third_constant {a r s R : ℝ} (hr : 0<r) (hR : 0<R) :
    (Nat.factorial 2 : ℝ)*(a*(r*s)*(16*r)^2*(r*R)/(r*R)^2) =
        512*a*r^2*s/R ∧
    (Nat.factorial 3 : ℝ)*(a*(r*s)*(16*r)^3*(r*R)/(r*R)^3) =
        24576*a*r^2*s/R^2 := by
  constructor <;> norm_num [Nat.factorial] <;> field_simp [hr.ne',hR.ne'] <;> ring

end
end ColdStartV13.GainAxisRemoveAffine
