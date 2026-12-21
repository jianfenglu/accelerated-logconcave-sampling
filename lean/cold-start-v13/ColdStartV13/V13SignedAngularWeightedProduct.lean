import ColdStartV13.V13SignedAngularWeightedJets
open Finset
namespace ColdStartV13.SignedAngularWeightedProduct
noncomputable section

/-- Factorial-normalized Leibniz convolution with the derivative bank
contracted first. The weight is charged only by the total derivative
order and the number of splits, not by any vector-space cardinality. -/
theorem leibniz_budget (a b:ℕ→ℝ) (n:ℕ) {A B lam:ℝ}
    (hA:0≤A) (_hB:0≤B) (hlam:0≤lam)
    (ha:∀i≤n,0≤a i ∧ a i≤A*(i.factorial:ℝ)*lam^i)
    (hb:∀i≤n,0≤b i ∧ b i≤B*(i.factorial:ℝ)*lam^i) :
    (∑i∈range (n+1),(n.choose i:ℝ)*(a i*b (n-i))) ≤
      (n+1:ℕ)*A*B*(n.factorial:ℝ)*lam^n:=by
  have he(i:ℕ)(hi:i≤n):(n.choose i:ℝ)*(i.factorial:ℝ)*((n-i).factorial:ℝ)=(n.factorial:ℝ):=by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  calc
    _ ≤ ∑ i∈range (n+1), (A*B*(n.factorial:ℝ)*lam^n) :=by
      apply sum_le_sum
      intro i hi
      have h₁:i≤n:=Nat.lt_succ_iff.mp (mem_range.mp hi)
      have ha₁:=ha i h₁
      have hb₁:=hb (n-i) (Nat.sub_le _ _)
      apply (mul_le_mul_of_nonneg_left (mul_le_mul ha₁.2 hb₁.2 hb₁.1 (by positivity))
        (show (0:ℝ)≤n.choose i by positivity)).trans_eq
      calc
        _ = A*B*((n.choose i:ℝ)*(i.factorial:ℝ)*((n-i).factorial:ℝ))*(lam^i*lam^(n-i)):=by ring
        _ = _:=by rw [he i h₁,←pow_add,Nat.add_sub_of_le h₁]
    _ = _:=by simp only [sum_const,card_range,nsmul_eq_mul]; ring

/-- Each recursive product at a derivative budget M can use the same
uniform multiplicative allowance M+1. -/
theorem uniform_leibniz_budget (a b:ℕ→ℝ) {m n:ℕ} (hn:n≤m) {A B lam:ℝ}
    (hA:0≤A) (hB:0≤B) (hlam:0≤lam)
    (ha:∀i≤n,0≤a i ∧ a i≤A*(i.factorial:ℝ)*lam^i)
    (hb:∀i≤n,0≤b i ∧ b i≤B*(i.factorial:ℝ)*lam^i) :
    (∑i∈range (n+1),(n.choose i:ℝ)*(a i*b (n-i))) ≤
      (m+1:ℕ)*A*B*(n.factorial:ℝ)*lam^n:=by
  refine (leibniz_budget a b n hA hB hlam ha hb).trans ?_
  have hn' : ((n+1:ℕ):ℝ)≤(m+1:ℕ):=by exact_mod_cast Nat.succ_le_succ hn
  gcongr
end
end ColdStartV13.SignedAngularWeightedProduct
#print axioms ColdStartV13.SignedAngularWeightedProduct.uniform_leibniz_budget

