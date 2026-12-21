import ColdStartV13.ImplicitRowStarCML

/-!
# Extract actual Gaussian output rows from the spatial split cap

Restriction to the Gaussian-only basis axes costs nothing: those
axes inject into the full x/r,Z array. A row norm is obtained by
testing one output basis, not by summing basis-column bounds.
-/
namespace ColdStartV13.V13ForceOutputRows

open Finset
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowStarCML ColdStartV13.ImplicitRowTensorSlots
open ColdStartV13.ImplicitRowTestedSlots
open private ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm from ColdStartV13.ImplicitRowTestedSlots

noncomputable section

variable {m I : Type*} [Fintype m] [DecidableEq m] [Fintype I]

set_option maxHeartbeats 700000 in
/-- Restrict the derivative slots injectively and test a single
output basis vector, without introducing a dimension multiplier. -/
theorem output_row_restrict_le {n : ℕ} (T : V m [×n]→L[ℝ]V m)
    {c : ℝ} (h : allTests (coeffTensor T) (fun _ w=>Real.sqrt (energy w)) c)
    (i : m) (E : I ↪ (Fin n→m)) :
    energy (fun j=>T (fun k=>basisDir (E j k)) i)≤c^2 := by
  classical
  let s : PUnit.{1} ⊕ Fin n := .inl PUnit.unit
  let e : m→ℝ := fun j=>if j=i then 1 else 0
  have he : energy e=1 := by
    unfold energy e
    rw [sum_eq_single i] <;> simp +contextual
  have hrow := h s e
  change _ ≤ c * Real.sqrt (energy e) at hrow
  rw [he,Real.sqrt_one,mul_one] at hrow
  let I' := {v : PUnit.{1} ⊕ Fin n // v≠s}→m
  let M : I'→ℝ := testAt (coeffTensor T) s e
  let E' : I ↪ I' :=
    { toFun := fun j v=>
        match v with
        | ⟨.inl _,h⟩ => False.elim (h (by simp [s]))
        | ⟨.inr k,_⟩ => E j k
      inj' := by
        intro j j' H
        apply E.injective
        funext k
        exact congrFun H ⟨.inr k,Sum.inr_ne_inl⟩ }
  have hM : (fun j=>T (fun k=>basisDir (E j k)) i) = M ∘ E' := by
    funext j
    unfold Function.comp M testAt
    rw [sum_eq_single i]
    · simp [e,s,coeffTensor]; rfl
    · intro q _ hq
      simp [e,hq]
    · simp
  let _ : Fintype {v : PUnit.{1} ⊕ Fin n // v≠s} := Fintype.ofFinite _
  have hnorm : Real.sqrt (energy M)≤c := by simpa only [hsNorm,ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm,M] using hrow
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm 2
  rw [Real.sq_sqrt (energy_nonneg _)] at hsq
  rw [hM]
  calc
    _ = ∑ v ∈ (univ : Finset I).image E',(M v)^2 := by
      unfold energy
      rw [sum_image E'.injective.injOn]
      rfl
    _ ≤ energy M := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>sq_nonneg _)
    _ ≤ _ := hsq

/-- Degrees one through three of the normalized actual readout can
share a single explicit source polynomial cap, without mentioning d. -/
theorem first_three_scaled_coefficients_le {L : ℝ} (hL : 2≤L) {j : ℕ} (hj : j≤2) :
    (32:ℝ)^(j+1)*((j+1).factorial:ℝ)≤L^18 := by
  have hP : (2:ℝ)^18≤L^18:=pow_le_pow_left₀ (by norm_num) hL 18
  have hj' : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases hj' with rfl|rfl|rfl <;> norm_num [Nat.factorial] at hP ⊢ <;> linarith

end
end ColdStartV13.V13ForceOutputRows
