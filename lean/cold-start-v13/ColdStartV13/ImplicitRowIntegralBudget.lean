import ColdStartV13.ImplicitRowIntegralRecurrence

/-!
# Exact continuum geometric row recurrence

After proving local compositions and measurability, the same
least feasible row cap argument as the finite theorem works over
every index type. No dimension factor or loss in the series
constants comes from the continuum row aggregation.
-/

namespace ColdStartV13.ImplicitRowIntegralBudget

open Filter Finset MeasureTheory Polynomial
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowTensorSums ColdStartV13.ImplicitRowFiniteRecurrence
open ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowMajorant
open ColdStartV13.ImplicitRowIntegralJet ColdStartV13.ImplicitRowIntegralTensor
open ColdStartV13.ImplicitRowIntegralRecurrence
open private ColdStartV13.ImplicitRowFiniteRecurrence.sum_geomFactor from ColdStartV13.ImplicitRowFiniteRecurrence
open scoped ContDiff

noncomputable section

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}

/-- Uniform Hilbert–Schmidt boundedness of the actual row jets
suffices to exhibit a feasible starting cap. The final bound
does not use this auxiliary bound or its dimension dependence. -/
theorem budgetSet_nonempty_of_uniform {J S : Type*} [Fintype S]
    {T : J→Tensor S ι} {H : S→(ι→ℝ)→ℝ} {m D : ℝ}
    (hm : 0<m) (hD : 0≤D) (hB : ∀ j,hsNorm (T j)≤D)
    (hH : ∀ s w,m*Real.sqrt (energy w)≤H s w) :
    (budgetSet T H).Nonempty := by
  classical
  let M := max D (D/m)
  refine ⟨M,hD.trans (le_max_left _ _),fun j=>⟨?_,?_⟩⟩
  · intro p hp0 hp1 x y
    exact (allSplits_hsNorm (T j) p hp0 hp1 x y).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((hB j).trans (le_max_left _ _))
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  · intro i w
    have hh : 0≤H i w := (mul_nonneg hm.le (Real.sqrt_nonneg _)).trans (hH i w)
    have hh2 : Real.sqrt (energy w)≤(H i w)/m := (le_div_iff₀ hm).mpr (by rw [mul_comm]; exact hH i w)
    calc
      _ ≤ hsNorm (testAt (T j) i w) := le_rfl
      _ ≤ hsNorm (T j)*Real.sqrt (energy w) := test_hsNorm_le _ _ _
      _ ≤ D*(H i w/m) := mul_le_mul (hB j) hh2 (Real.sqrt_nonneg _) hD
      _ = (D/m)*H i w := by ring
      _ ≤ M*H i w := mul_le_mul_of_nonneg_right (le_max_right _ _) hh

/-- Assemble the continuum term budgets through the actual signed
integral and exact factorial symmetrization. -/
theorem integral_symmetrized_coefficient_bound {n : ℕ}
    (A : Ω→ℝ) (T : Ω→Composition n→Tensor (PUnit.{1}⊕Fin n) ι)
    (hi : ∀ γ z,Integrable (fun t=>A t*T t γ z) μ)
    (b : Composition n→ℝ) (hb : ∀ γ,0≤b γ)
    (H : (ι→ℝ)→ℝ) (hH : ∀ w,0≤H w) {L : ℝ} (hL : 0≤L)
    (hA : Integrable (fun t=>|A t|) μ) (hW : (∫ t,|A t| ∂μ)≤L)
    (Q : Ω→Composition n→(PUnit.{1}⊕Fin n)→(ι→ℝ)→ℝ)
    (hQ : ∀ γ s w,∀ᵐ t ∂μ,0≤Q t γ s w)
    (hQm : ∀ γ s w,AEMeasurable (fun t=>Q t γ s w) μ)
    (hAQ : ∀ γ s w,Integrable (fun t=>|A t| *Q t γ s w) μ)
    (hR : ∀ γ s w, (∫ t,|A t| *Q t γ s w ∂μ)≤L*H w)
    (hS : ∀ γ,∀ᵐ t ∂μ,allSplits (T t γ) (b γ))
    (hT : ∀ γ s w,∀ᵐ t ∂μ,hsNorm (testAt (T t γ) s w)≤b γ*Real.sqrt (Q t γ s w)) :
    let B := symmetrize n (linearCombination (fun _ : Composition n=>1)
      (fun γ=>integratedTensor μ A (fun t=>T t γ)))
    allSplits B (L*(∑ γ,b γ)) ∧ allTests B (fun _ w=>Real.sqrt (H w)) (L*(∑ γ,b γ)) := by
  let I := fun γ=>integratedTensor μ A (fun t=>T t γ)
  let U := linearCombination (fun _ : Composition n=>1) I
  have hs (γ : Composition n) : allSplits (I γ) (b γ*L) :=
    integratedTensor_allSplits A _ (hi γ) (hb γ) hA hW (hS γ)
  have ht (γ : Composition n) : allTests (I γ) (fun _ w=>Real.sqrt (H w)) (b γ*L) :=
    integratedTensor_allTests A _ (hi γ) (fun t s w=>Q t γ s w) (fun _ w=>H w)
      hL (hb γ) (fun _ w=>hH w) hA hW (hQ γ) (hQm γ) (hAQ γ) (hR γ) (hT γ)
  change allSplits (symmetrize n U) _ ∧ allTests (symmetrize n U) _ _
  constructor
  · apply allSplits_symmetrize
    have hh := allSplits_linearCombination (fun _=>1) (fun γ=>b γ*L) I hs
    simpa only [U,abs_one,one_mul,← sum_mul,mul_comm L] using hh
  · have hu : allTests U (fun _ w=>(L*∑ γ,b γ)*Real.sqrt (H w)) 1 := by
      have h1 := allTests_linearCombination (fun _=>1) I (fun _ _ w=>Real.sqrt (H w))
        (fun γ=>b γ*L) ht
      intro s w
      have h2 := h1 s w
      simp only [abs_one,one_mul,← mul_assoc,← sum_mul,mul_comm L] at h2 ⊢
      exact h2
    have hh := allTests_symmetrize hu
    have hn : 0 < (n.factorial:ℝ) := by positivity
    intro s w
    simpa only [one_mul,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,
      nsmul_eq_mul,← mul_assoc,mul_inv_cancel₀ hn.ne',one_mul] using hh s w

end
end ColdStartV13.ImplicitRowIntegralBudget
