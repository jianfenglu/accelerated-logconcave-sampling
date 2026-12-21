import ColdStartV13.ImplicitRowTestedSlots
import ColdStartV13.ImplicitRowMajorant

/-!
# Least simultaneous row budgets and the actual source majorant

For finitely many row coefficient tensors, use one least nonnegative
cap on every Hilbert split and every tested slot. The infimum is
attained; applying the finite coefficient recursion to the least cap
therefore absorbs its own linear occurrence. The term-production
hypothesis is explicitly separate from the scalar recurrence.
-/

namespace ColdStartV13.ImplicitRowLeastBudget

open Finset Polynomial ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowMajorant

open private ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm from ColdStartV13.ImplicitRowTestedSlots

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {J S K : Type*} [Fintype S] [Fintype K]

/-- All rows and every split or tested slot share one nonnegative
coefficient cap. -/
def budgetSet (T : J→Tensor S K) (H : S→(K→ℝ)→ℝ) : Set ℝ :=
  {c | 0≤c ∧ ∀ j, allSplits (T j) c ∧ allTests (T j) H c}

private theorem mul_sInf_bound {U : Set ℝ} (hU : U.Nonempty) {x m : ℝ}
    (hm : 0≤m) (h : ∀ c∈U, x≤c*m) : x≤sInf U*m := by
  rcases hm.eq_or_lt with h0|hp
  · obtain ⟨c,hc⟩ := hU
    simpa only [← h0,mul_zero] using h c hc
  · apply (div_le_iff₀ hp).mp
    exact le_csInf hU (fun c hc => (div_le_iff₀ hp).mpr (h c hc))

/-- The least feasible common row and anisotropic-test coefficient is
itself feasible. No maximum over a noncompact test domain is needed. -/
theorem sInf_mem_budgetSet {T : J→Tensor S K} {H : S→(K→ℝ)→ℝ}
    (hH : ∀ s w,0≤H s w) (hU : (budgetSet T H).Nonempty) :
    sInf (budgetSet T H) ∈ budgetSet T H := by
  refine ⟨le_csInf hU (fun _ hc => hc.1),fun j => ⟨?_,?_⟩⟩
  · intro p hp hp' x y
    rw [mul_assoc]
    exact mul_sInf_bound hU (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (fun c hc => (hc.2 j).1 p hp hp' x y |>.trans_eq (by ring))
  · intro s w
    exact mul_sInf_bound hU (hH s w) (fun c hc => (hc.2 j).2 s w)

/-- Enlarging a common cap preserves all of its split and tested
bounds. -/
theorem budgetSet_mono {T : J→Tensor S K} {H : S→(K→ℝ)→ℝ}
    (hH : ∀ s w,0≤H s w) {a b : ℝ} (ha : a ∈ budgetSet T H) (hab : a≤b) :
    b ∈ budgetSet T H := by
  refine ⟨ha.1.trans hab,fun j=>⟨?_,?_⟩⟩
  · intro p hp hp' x y
    exact ((ha.2 j).1 p hp hp' x y).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _))
  · intro s w
    exact ((ha.2 j).2 s w).trans (mul_le_mul_of_nonneg_right hab (hH s w))

private theorem norm_matrix_action {E F : Type*} [Fintype E] [Fintype F]
    (M : E→F→ℝ) (v : F→ℝ) :
    energy (action M v) ≤ energy (fun x : E×F => M x.1 x.2) * energy v := by
  simp only [energy, Fintype.sum_prod_type, sum_mul]
  refine sum_le_sum (fun i _ => ?_)
  simpa only [action, sum_mul] using sum_mul_sq_le_sq_mul_sq univ (M i) v

private theorem flat_energy (T : Tensor S K) (p : S→Prop)
    [Fintype (Subtype p→K)] [Fintype ({i : S // ¬p i}→K)] :
    energy (fun x : (Subtype p→K)×({i // ¬p i}→K) => flatten T p x.1 x.2) = energy T := by
  classical
  let e := Equiv.piEquivPiSubtypeProd p (fun _=>K)
  have he : (fun x : (Subtype p→K)×({i // ¬p i}→K) => flatten T p x.1 x.2) = T ∘ e.symm := by
    funext x
    unfold flatten
    apply congrArg T
    funext i
    rfl
  rw [he,energy_reindex]

/-- A finite matrix coefficient tensor is bounded in every split
by its untested Hilbert--Schmidt norm. Used only to exhibit existence
of a feasible budget, not in the dimension-free estimate. -/
theorem allSplits_hsNorm (T : Tensor S K) : allSplits T (hsNorm T) := by
  classical
  intro p _ _
  let _ : Fintype (Subtype p→K) := Fintype.ofFinite _
  let _ : Fintype ({i // ¬p i}→K) := Fintype.ofFinite _
  apply splitBound_of_energyBound (c := hsNorm T) (Real.sqrt_nonneg _)
  intro y
  rw [hsNorm, ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm,
    Real.sq_sqrt (energy_nonneg _)]
  exact (norm_matrix_action (flatten T p) y).trans_eq (by rw [flat_energy])

private def testReorder (i : S) : (({j : S // j≠i}→K)×K) ≃ (S→K) where
  toFun z j := if h : j=i then z.2 else z.1 ⟨j,h⟩
  invFun z := (fun j=>z j,z i)
  left_inv z := Prod.ext (funext fun j => dite_eq_right j.property) (dite_eq_left rfl)
  right_inv z := by
    funext j
    by_cases h : j=i
    · subst j
      exact dite_eq_left rfl
    · exact dite_eq_right h

private theorem test_energy (T : Tensor S K) (i : S) (w : K→ℝ) :
    energy (testAt T i w) ≤ energy T * energy w := by
  classical
  let mat := fun (z : {j : S // j≠i}→K) (k : K) => T (testReorder i (z,k))
  have he : (fun x : ({j : S // j≠i}→K)×K => mat x.1 x.2) = T ∘ testReorder i := rfl
  have h1 : testAt T i w = action mat w := by
    funext z
    unfold testAt action
    apply sum_congr rfl
    intro k _
    rw [mul_comm]
    rfl
  rw [h1]
  exact (norm_matrix_action mat w).trans_eq (by rw [he,energy_reindex])

/-- The direct finite Hilbert--Schmidt testing bound needed for
existence of a feasible common cap. -/
theorem test_hsNorm_le (T : Tensor S K) (i : S) (w : K→ℝ) :
    hsNorm (testAt T i w) ≤ hsNorm T * Real.sqrt (energy w) := by
  simp only [hsNorm,ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm]
  exact (Real.sqrt_le_sqrt (test_energy T i w)).trans_eq (Real.sqrt_mul (energy_nonneg _) _)

/-- A coercive reference slot geometry guarantees that the least
common coefficient cap exists for arbitrary finite row tensors. The
auxiliary coercivity scale cancels from the subsequent recurrence. -/
theorem budgetSet_nonempty_of_coercive [Fintype J] {T : J→Tensor S K} {H : S→(K→ℝ)→ℝ}
    {m : ℝ} (hm : 0<m) (hH : ∀ s w,m*Real.sqrt (energy w)≤H s w) :
    (budgetSet T H).Nonempty := by
  classical
  let D := ∑ j, hsNorm (T j)
  have hp (j : J) : 0≤hsNorm (T j) := Real.sqrt_nonneg _
  have hD : 0≤D := sum_nonneg (fun i _ => hp i)
  have ht (j : J) : hsNorm (T j)≤D := single_le_sum (fun i _ => hp i) (mem_univ j)
  let M := max D (D/m)
  have hM : 0≤M := hD.trans (le_max_left _ _)
  refine ⟨M,hM,fun j => ⟨?_,?_⟩⟩
  · intro p hp0 hp1 x y
    exact (allSplits_hsNorm (T j) p hp0 hp1 x y).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((ht j).trans (le_max_left _ _))
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  · intro i w
    have hh : 0≤H i w := (mul_nonneg hm.le (Real.sqrt_nonneg _)).trans (hH i w)
    have hh2 : Real.sqrt (energy w)≤(H i w)/m := (le_div_iff₀ hm).mpr (by rw [mul_comm]; exact hH i w)
    calc
      _ ≤ hsNorm (T j)*Real.sqrt (energy w) := test_hsNorm_le _ _ _
      _ ≤ D*(H i w/m) := mul_le_mul (ht j) hh2 (Real.sqrt_nonneg _) hD
      _ = (D/m)*H i w := by ring
      _ ≤ M*H i w := mul_le_mul_of_nonneg_right (le_max_right _ _) hh

/-- Exact scalar absorption for row coefficients after the ordered
composition and local Hessian estimates provide their row caps.
Here T contains the normalized coordinate tensors, so each
coefficient has the z+M geometric prefactor of the manuscript.
The step hypothesis is a constructive budget implication at each
degree; it is not the final bound. -/
theorem budgetSet_le_source {T : (k : ℕ)→J→Tensor (PUnit.{1}⊕Fin k) K}
    {H : (k : ℕ)→(PUnit.{1}⊕Fin k)→(K→ℝ)→ℝ} {α : ℝ}
    (hH : ∀ k s w,0≤H k s w)
    (hU : ∀ k, (budgetSet (T k) (H k)).Nonempty)
    (hα : 0≤α) (hαs : α≤1/8)
    (hStep : ∀ (c : ℕ→ℝ) (k : ℕ), 0<k →
      (∀ l, 0<l → l≤k → c l ∈ budgetSet (T l) (H l)) →
      ((C α)*(∑ l∈range k, (C 2*(X+trunc c k))^(l+1))).coeff k ∈ budgetSet (T k) (H k))
    {k : ℕ} (hk : 0<k) :
    α*(8:ℝ)^k ∈ budgetSet (T k) (H k) := by
  let c k := sInf (budgetSet (T k) (H k))
  have hc (k : ℕ) : c k ∈ budgetSet (T k) (H k) := sInf_mem_budgetSet (hH k) (hU k)
  have hb (k : ℕ) : BddBelow (budgetSet (T k) (H k)) := ⟨0,fun _ hz => hz.1⟩
  have hr : SourceRecursion c α := by
    intro l hl
    exact csInf_le (hb l) (hStep c l hl (fun v _ _ => hc v))
  exact budgetSet_mono (hH k) (hc k) (coefficient_le_of_source (fun l => (hc l).1) hα hαs hr hk)

end
end ColdStartV13.ImplicitRowLeastBudget
