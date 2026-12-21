import ColdStartV13.ImplicitRowTensorSlots

/-!
# Product row energies for the first source Sobolev step

The contracted spatial index and carried Gaussian derivative indices
are never charged by their cardinalities. These inequalities apply
to the value and the first two actual Leibniz jets of BC.
-/
namespace ColdStartV13.V13GainProductCaps

open Finset
open ColdStartV13.CumulantMajorant ColdStartV13.ImplicitRowTensorSlots
open private ColdStartV13.ImplicitRowTensorSlots.splitBound_transpose from ColdStartV13.ImplicitRowTensorSlots

noncomputable section
variable {m z K : Type*} [Fintype m] [Fintype z] [Fintype K]

/-- One contraction, preserving the norm of all noncontracted slots. -/
theorem contracted_row_energy (B : m→ℝ) (C : m→K→ℝ) {c : ℝ}
    (hc : 0≤c) (hC : splitBound C c) :
    energy (fun v=>∑ w,B w*C w v)≤c^2*energy B := by
  have H := energyBound_of_splitBound hc
    (ColdStartV13.ImplicitRowTensorSlots.splitBound_transpose hC) B
  have hE : action (fun j i=>C i j) B = (fun v=>∑ w,B w*C w v) := by
    funext v
    unfold action
    apply sum_congr rfl
    intro w _
    exact mul_comm _ _
  rwa [hE] at H

/-- A tensor product with identity on any carried slot; no cost for
the cardinality of that slot. -/
theorem contracted_carried_energy (B : m×z→ℝ) (C : m→K→ℝ) {c : ℝ}
    (hc : 0≤c) (hC : splitBound C c) :
    energy (fun v : z×K=>∑ w,B (w,v.1)*C w v.2)≤c^2*energy B := by
  unfold energy
  simp only [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ s : z,c^2*(∑ w,(B (w,s))^2) :=
      sum_le_sum fun s _=>contracted_row_energy (fun w=>B (w,s)) C hc hC
    _ = _ := by rw [← mul_sum,sum_comm]

theorem two_term_energy (A B : K→ℝ) :
    energy (fun j=>A j+B j)≤2*(energy A+energy B) := by
  unfold energy
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro j _
  nlinarith [sq_nonneg (A j-B j)]

theorem four_term_energy (A B C D : K→ℝ) :
    energy (fun j=>A j+B j+C j+D j)≤4*(energy A+energy B+energy C+energy D) := by
  unfold energy
  repeat rw [← sum_add_distrib]
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  nlinarith [sq_nonneg (A j-B j),sq_nonneg (A j-C j),sq_nonneg (A j-D j),
    sq_nonneg (B j-C j),sq_nonneg (B j-D j),sq_nonneg (C j-D j)]

/-- First Leibniz row enters `∇δρ` with two, not a spatial dimension,
as its energy factor. -/
theorem first_product_row_energy
    (A₀ : m→ℝ) (A₁ : m×z→ℝ)
    (C₀ : m→z→ℝ) (C₁ : m→z×z→ℝ) {a₀ a₁ c₀ c₁ : ℝ}
    (hA₀ : energy A₀≤a₀^2) (hA₁ : energy A₁≤a₁^2)
    (hc₀ : 0≤c₀) (hc₁ : 0≤c₁) (hC₀ : splitBound C₀ c₀) (hC₁ : splitBound C₁ c₁) :
    energy (fun v : z×z=>(∑ w,A₁ (w,v.1)*C₀ w v.2) +
      (∑ w,A₀ w*C₁ w v))≤2*((a₁*c₀)^2+(a₀*c₁)^2) := by
  refine (two_term_energy _ _).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num))
  · have hh := (contracted_carried_energy A₁ C₀ hc₀ hC₀).trans
      (mul_le_mul_of_nonneg_left hA₁ (sq_nonneg c₀))
    simpa only [mul_pow,mul_comm (a₁^2) (c₀^2)] using hh
  · have hh := (contracted_row_energy A₀ C₁ hc₁ hC₁).trans
      (mul_le_mul_of_nonneg_left hA₀ (sq_nonneg c₁))
    simpa only [mul_pow,mul_comm (a₀^2) (c₁^2)] using hh

/-- The second ordered Leibniz row controls the derivative of the
field in the Bochner estimate. The two mixed product terms are
distinct and are each counted once. -/
theorem second_product_row_energy
    (A₀ : m→ℝ) (A₁ : m×z→ℝ) (A₂ : m×(z×z)→ℝ)
    (C₀ : m→z→ℝ) (C₁ : m→z×z→ℝ) (C₂ : m→(z×z)×z→ℝ)
    {a₀ a₁ a₂ c₀ c₁ c₂ : ℝ}
    (hA₀ : energy A₀≤a₀^2) (hA₁ : energy A₁≤a₁^2) (hA₂ : energy A₂≤a₂^2)
    (hc₀ : 0≤c₀) (hc₁ : 0≤c₁) (hc₂ : 0≤c₂)
    (hC₀ : splitBound C₀ c₀) (hC₁ : splitBound C₁ c₁) (hC₂ : splitBound C₂ c₂) :
    energy (fun v : (z×z)×z=>
      (∑ w,A₂ (w,v.1)*C₀ w v.2) +
      (∑ w,A₁ (w,v.1.1)*C₁ w (v.1.2,v.2)) +
      (∑ w,A₁ (w,v.1.2)*C₁ w (v.1.1,v.2)) +
      (∑ w,A₀ w*C₂ w v))≤4*((a₂*c₀)^2+(a₁*c₁)^2+(a₁*c₁)^2+(a₀*c₂)^2) := by
  have p₀ := (contracted_carried_energy A₂ C₀ hc₀ hC₀).trans
      (mul_le_mul_of_nonneg_left hA₂ (sq_nonneg c₀))
  have p₁ := (contracted_carried_energy A₁ C₁ hc₁ hC₁).trans
      (mul_le_mul_of_nonneg_left hA₁ (sq_nonneg c₁))
  have p₂ := (contracted_row_energy A₀ C₂ hc₂ hC₂).trans
      (mul_le_mul_of_nonneg_left hA₀ (sq_nonneg c₂))
  let e₁ : ((z×z)×z)≃(z×(z×z)) := Equiv.prodAssoc z z z
  let e₂ : ((z×z)×z)≃(z×(z×z)) :=
    (Equiv.prodCongr (Equiv.prodComm z z) (Equiv.refl z)).trans (Equiv.prodAssoc z z z)
  have hh₁ (e : ((z×z)×z)≃(z×(z×z))) :
      energy ((fun v : z×(z×z)=>∑ w,A₁ (w,v.1)*C₁ w v.2) ∘ e) ≤ (a₁*c₁)^2 := by
    rw [energy_reindex]
    simpa only [mul_pow,mul_comm (a₁^2) (c₁^2)] using p₁
  refine (four_term_energy _ _ _ _).trans
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) (by norm_num))
  · simpa only [mul_pow,mul_comm (a₂^2) (c₀^2)] using p₀
  · exact hh₁ e₁
  · exact hh₁ e₂
  · simpa only [mul_pow,mul_comm (a₀^2) (c₂^2)] using p₂

end
end ColdStartV13.V13GainProductCaps
