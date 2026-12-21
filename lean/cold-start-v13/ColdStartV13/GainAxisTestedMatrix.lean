import ColdStartV13.ImplicitRowTestedSlots

/-! Extract the actual output × path-direction HS energy with one
fixed test in the second input of an ordered quadratic tensor. -/
namespace ColdStartV13.GainAxisTestedMatrix
open Finset ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open private hsArray_eq_norm from ColdStartV13.ImplicitRowTestedSlots

noncomputable section
variable {K : Type*} [Fintype K]
private abbrev Slots := PUnit.{1}⊕Fin 2

private def pairSlots : K×K ↪ ({j : Slots // j≠.inr 1}→K) where
  toFun p z := z.1.elim (fun _=>p.1) (fun _=>p.2)
  inj' p q h := Prod.ext
    (congrFun h ⟨.inl PUnit.unit,by simp⟩)
    (congrFun h ⟨.inr (0:Fin 2),by decide⟩)

/-- Hilbert--Schmidt energy of the derivative of a moving Jacobian
matrix evaluated against a fixed vector. No symmetry or
dimension factor is needed. -/
theorem fixed_second_input_energy (T : Tensor Slots K) {c : ℝ}
    (h : allTests T (fun _ v=>Real.sqrt (energy v)) c) (u : K→ℝ) :
    (∑ i, ∑ j, (∑ k, u k*T (Sum.elim (fun _=>i) ![j,k]))^2) ≤ c^2*energy u := by
  classical
  let E := pairSlots (K:=K)
  let f := testAt T (.inr 1) u
  have he (p : K×K) : f (E p)=∑ k,u k*T (Sum.elim (fun _=>p.1) ![p.2,k]) := by
    unfold f testAt
    apply sum_congr rfl
    intro k _
    congr 1
    apply congrArg T
    funext j
    cases j with
    | inl a => simp [E,pairSlots]; rfl
    | inr b => fin_cases b <;> (simp [E,pairSlots]; try rfl)
  have hR : energy (f ∘ E)≤energy f := by
    unfold energy
    rw [show (∑ p, ((f ∘ E) p)^2) = ∑ p ∈ univ.map E, (f p)^2 from
      (sum_map univ E (fun p=>(f p)^2)).symm]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _=>sq_nonneg (f v))
  have h0 := h (.inr 1) u
  change hsNorm f ≤ c*Real.sqrt (energy u) at h0
  simp only [hsNorm,hsArray_eq_norm] at h0
  have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg (energy f)) h0 2
  rw [Real.sq_sqrt (energy_nonneg f),mul_pow,Real.sq_sqrt (energy_nonneg u)] at h1
  have hS := hR.trans h1
  simpa only [energy,Fintype.sum_prod_type,Function.comp_apply,he] using hS

end
end ColdStartV13.GainAxisTestedMatrix
