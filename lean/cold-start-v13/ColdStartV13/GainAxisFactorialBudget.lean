import ColdStartV13.ImplicitRowPhysicalScale
import ColdStartV13.RegSpaceOperatorNorm

/-! Convert the normalized tensor coefficient into the actual
pure-axis Fréchet derivative, with its exact factorial and all tests. -/
namespace ColdStartV13.GainAxisFactorialBudget

open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowPhysicalScale ColdStartV13.ImplicitRowTensorSlots
open ColdStartV13.ImplicitRowTestedSlots ColdStartV13.RegSpaceOperatorNorm
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem iteratedFDeriv_eq_factorial_smul_jet (P : V ι→V ι) (z : V ι) (k : ℕ) :
    iteratedFDeriv ℝ k P z = (k.factorial:ℝ) • jet P z k := by
  rw [jet,smul_smul,mul_inv_cancel₀ (by positivity : (k.factorial:ℝ) ≠ 0),one_smul]

theorem actual_derivative_of_axis_budget (P : V ι→V ι) (z : V ι) {k : ℕ} (hk : 0<k)
    {C : ℝ} (hc : 0≤C)
    (hS : allSplits (coeffTensor (jet P z k)) C)
    (hT : allTests (coeffTensor (jet P z k)) (fun _ w=>Real.sqrt (energy w)) C) :
    ‖iteratedFDeriv ℝ k P z‖ ≤ (k.factorial:ℝ)*C ∧
      allSplits (coeffTensor (iteratedFDeriv ℝ k P z)) ((k.factorial:ℝ)*C) ∧
      allTests (coeffTensor (iteratedFDeriv ℝ k P z)) (fun _ w=>Real.sqrt (energy w))
        ((k.factorial:ℝ)*C) := by
  have h₁ : 0≤(k.factorial:ℝ) := by positivity
  have ht := scaled_controls hS hT h₁
  rw [iteratedFDeriv_eq_factorial_smul_jet,coeffTensor_smul]
  refine ⟨?_,ht⟩
  rw [norm_smul,Real.norm_of_nonneg h₁]
  exact mul_le_mul_of_nonneg_left (multilinear_norm_le_split hk _ hc hS) h₁

end
end ColdStartV13.GainAxisFactorialBudget
