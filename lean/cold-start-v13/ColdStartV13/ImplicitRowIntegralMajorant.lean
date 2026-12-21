import ColdStartV13.ImplicitRowIntegralBudget

/-!
# Least-cap continuum implicit rows

The analytic integral coefficient identity, local source tensors,
and row geometry assemble into the same dimension-free
aL·8^k estimate as the genuine finite coupled row.
-/

namespace ColdStartV13.ImplicitRowIntegralMajorant

open Finset Filter MeasureTheory Polynomial
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowTensorSums ColdStartV13.ImplicitRowFiniteRecurrence
open ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowMajorant
open ColdStartV13.ImplicitRowIntegralTensor ColdStartV13.ImplicitRowIntegralBudget
open private ColdStartV13.ImplicitRowFiniteRecurrence.sum_geomFactor from ColdStartV13.ImplicitRowFiniteRecurrence

noncomputable section

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω}

set_option maxHeartbeats 450000 in
/-- Exact scalar majorant on the actual continuum implicit
coefficient. Local term production and measurability, not the
claimed rate, are the hypotheses. -/
theorem actual_integral_normalized_row_bound (A : Ω→Ω→ℝ) (f : Ω→V ι→V ι)
    (Y d : V ι→Ω→V ι) (x : V ι)
    {a L : ℝ} (ha : 0≤a) (hL : 0≤L) (hα : a*L≤1/8)
    (hA : ∀ i,Integrable (fun t=>|A i t|) μ) (hrow : ∀ i,(∫ t, |A i t| ∂μ)≤L)
    (H : (ι→ℝ)→ℝ) (hH : ∀ w,0≤H w)
    {m : ℝ} (hm : 0<m) (hCoerc : ∀ w,m*Real.sqrt (energy w)≤Real.sqrt (H w))
    (hD : ∀ n, ∃ D : ℝ, 0≤D ∧ ∀ i,hsNorm (rowTensor Y d x n i)≤D)
    (hi : ∀ i n (γ : Composition n) z,Integrable (fun t=>A i t * orderedTensor f Y x t γ z) μ)
    (hJet : ∀ i n,rowTensor Y d x n i =
      symmetrize n (linearCombination (fun _ : Composition n=>1)
        (fun γ=>integratedTensor μ (A i) (fun t=>orderedTensor f Y x t γ))))
    (hlocal : ∀ (c : ℕ→ℝ) (k : ℕ), 0<k →
      (∀ l,0<l → l≤k → c l∈budgetSet (rowTensor Y d x l) (fun _ w=>Real.sqrt (H w))) →
      ∃ Q : Ω→Composition k→(PUnit.{1}⊕Fin k)→(ι→ℝ)→ℝ,
        (∀ γ : Composition k,0≤geomFactor c γ) ∧
        (∀ γ s w,∀ᵐ j ∂μ,0≤Q j γ s w) ∧
        (∀ γ s w,AEMeasurable (fun j=>Q j γ s w) μ) ∧
        (∀ i γ s w,Integrable (fun j=>|A i j| * Q j γ s w) μ) ∧
        (∀ i γ s w,(∫ j, |A i j| * Q j γ s w ∂μ)≤L*H w) ∧
        (∀ γ : Composition k,∀ᵐ j ∂μ,allSplits (orderedTensor f Y x j γ) (a*geomFactor c γ)) ∧
        (∀ γ s w,∀ᵐ j ∂μ,hsNorm (testAt (orderedTensor f Y x j γ) s w)≤
          (a*geomFactor c γ)*Real.sqrt (Q j γ s w)))
    {k : ℕ} (hk : 0<k) :
    (a*L)*(8:ℝ)^k ∈ budgetSet (rowTensor Y d x k) (fun _ w=>Real.sqrt (H w)) := by
  apply budgetSet_le_source (fun _ _ _=>Real.sqrt_nonneg _) ?_ (mul_nonneg ha hL) hα _ hk
  · intro n
    obtain ⟨D,hD0,hD1⟩ := hD n
    exact budgetSet_nonempty_of_uniform hm hD0 hD1 (fun _=>hCoerc)
  · intro c n hn hb
    obtain ⟨Q,hb',hQ,hQm,hAQ,hR,hS,hT⟩ := hlocal c n hn hb
    have hE : L * (∑ γ : Composition n,a*geomFactor c γ) =
        ((C (a*L))*(∑ l∈range n, (C 2*(X+trunc c n))^(l+1))).coeff n := by
      rw [coeff_C_mul,← ColdStartV13.ImplicitRowFiniteRecurrence.sum_geomFactor c hn,← mul_sum]
      ring
    rw [← hE]
    refine ⟨mul_nonneg hL (sum_nonneg (fun γ _=>mul_nonneg ha (hb' γ))),fun i=>?_⟩
    rw [hJet i n]
    exact integral_symmetrized_coefficient_bound (A i) (fun t=>orderedTensor f Y x t)
      (hi i n) (fun γ=>a*geomFactor c γ) (fun γ=>mul_nonneg ha (hb' γ))
      H hH hL (hA i) (hrow i) Q hQ hQm (hAQ i) (hR i) hS hT

end
end ColdStartV13.ImplicitRowIntegralMajorant
