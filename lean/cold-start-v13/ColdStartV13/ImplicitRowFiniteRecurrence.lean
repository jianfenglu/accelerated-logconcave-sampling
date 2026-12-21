import ColdStartV13.ImplicitRowComposition
import ColdStartV13.ImplicitRowCoordinateRecursion
import ColdStartV13.ImplicitRowLeastBudget
import ColdStartV13.ImplicitRowTestWeighted

/-!
# Tested finite row coefficient recurrence from local ordered terms

The row tensor is the Taylor coefficient of the actual analytic
coupled equation. Its test bound is derived from the local ordered
term estimates by the signed row sum and exact factorial averaging;
no bound on the already-composed row tensor is a premise here.
The remaining local condition is the normalization of the affine,
displacement and outer-force terms, and their weighted Hessian
comparison at each test slot. Input and output currently have the
same coordinate ambient space.
-/

namespace ColdStartV13.ImplicitRowFiniteRecurrence

open Finset Polynomial ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowCoordinateRecursion ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowComposition ColdStartV13.ImplicitRowTaylor
open ColdStartV13.ImplicitRowTestedSlots ColdStartV13.ImplicitRowTensorSlots
open ColdStartV13.ImplicitRowTestWeighted ColdStartV13.ImplicitRowLeastBudget
open ColdStartV13.ImplicitRowMajorant
open scoped ContDiff

noncomputable section

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]

/-- The actual normalized coefficient tensor of the row displacement. -/
def rowTensor (Y d : V ι→J→V ι) (x : V ι) (n : ℕ) (i : J) :
    Tensor (PUnit.{1}⊕Fin n) ι :=
  coeffTensor (jet (fun z => Y z i-d z i) x n)

/-- Exact ordered term before factorial input symmetrization. -/
def orderedTensor (f : J→V ι→V ι) (Y : V ι→J→V ι)
    (x : V ι) {n : ℕ} (j : J) (c : Composition n) :
    Tensor (PUnit.{1}⊕Fin n) ι :=
  coeffTensor ((jet (f j) (Y x j)).compAlongComposition (jet (fun z=>Y z j) x) c)

/-- From local root/leaf test energies to a tested-and-split cap on the
actual coupled equation. A test is permitted to use a different local
energy for each row, composition and tested slot. -/
theorem row_budget_of_local_terms (A : J→J→ℝ) (f : J→V ι→V ι) (Y d : V ι→J→V ι)
    (hY : ContDiff ℝ ω Y) (hf : ∀ j, ContDiff ℝ ω (f j))
    (h : ∀ x i, Y x i-d x i = ∑ j, A i j • f j (Y x j))
    (x : V ι) (n : ℕ) {L : ℝ} (hL : 0≤L) (hrow : ∀ i, ∑ j, |A i j|≤L)
    (b : Composition n→ℝ) (hb : ∀ c,0≤b c)
    (H : (ι→ℝ)→ℝ) (hH : ∀ w,0≤H w)
    (Q : J→Composition n→(PUnit.{1}⊕Fin n)→(ι→ℝ)→ℝ)
    (hQ : ∀ j c s w, 0≤Q j c s w)
    (hQrow : ∀ i c s w, ∑ j, |A i j| *Q j c s w ≤ L*H w)
    (hC : ∀ j c,allSplits (orderedTensor f Y x j c) (b c))
    (hG : ∀ j c,allTests (orderedTensor f Y x j c)
      (fun s w=>b c*Real.sqrt (Q j c s w)) 1) :
    L*(∑ c,b c) ∈ budgetSet (rowTensor Y d x n) (fun _ w=>Real.sqrt (H w)) := by
  have hbs : 0≤∑ c,b c := sum_nonneg (fun c _ => hb c)
  refine ⟨mul_nonneg hL hbs,fun i => ⟨?_,?_⟩⟩
  · intro p hp hp' u v
    have ht := (actual_row_coordinate_controls A f Y d hY hf h i x n
      (fun _ c=>b c) (fun j c s w=>b c*Real.sqrt (Q j c s w)) hC hG).1 p hp hp' u v
    have hc : (∑ j, |A i j| * ∑ c, b c)≤L*(∑ c,b c) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hrow i) hbs
    exact ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _))
  · intro s w
    let pos := fun σ : Equiv.Perm (Fin n) => (Equiv.sumCongr (Equiv.refl PUnit.{1}) σ).symm s
    let avg := fun _ : Equiv.Perm (Fin n) => (n.factorial:ℝ)⁻¹
    have hnf : 0 < (n.factorial:ℝ) := by positivity
    have havg : ∑ σ, avg σ = 1 := by
      simp only [avg,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,
        mul_inv_cancel₀ hnf.ne']
    have hT := (actual_row_coordinate_controls A f Y d hY hf h i x n
      (fun _ c=>b c) (fun j c s w=>b c*Real.sqrt (Q j c s w)) hC hG).2 s w
    rw [one_mul] at hT
    exact hT.trans (weighted_ordered_test_bound (fun j=>|A i j|) avg b
      (fun j σ c=>b c*Real.sqrt (Q j c (pos σ) w)) (fun j σ c=>Q j c (pos σ) w)
      (fun _=>abs_nonneg _) (fun _=>inv_nonneg.mpr hnf.le) havg hb
      (fun j σ c=>hQ j c (pos σ) w) hL (hH w) (hrow i)
      (fun σ c=>hQrow i c (pos σ) w) (fun _ _ _=>le_rfl))

/-- Exact ordered scalar factor of the geometric source series at one
composition, for the prefix of normalized displacement budgets. -/
def geomFactor {n : ℕ} (c : ℕ→ℝ) (γ : Composition n) : ℝ :=
  ∏ i, (C (2:ℝ)*(X+trunc c n)).coeff (γ.blocksFun i)

private theorem sum_geomFactor {n : ℕ} (c : ℕ→ℝ) (hn : 0<n) :
    (∑ γ : Composition n, geomFactor c γ) =
      (∑ l∈range n, (C (2:ℝ)*(X+trunc c n))^(l+1)).coeff n := by
  symm
  apply coeff_geometric_eq_compositions _ _ hn
  simp [coeff_add,coeff_X,trunc,finsetSum_coeff,coeff_monomial]

set_option maxHeartbeats 500000 in
/-- The Appendix A coefficient rate for actual finite same-ambient
row jets, once the local ordered terms have the exact geometric
prefactor and the squared reference-Hessian budget. This final
assembly does not assume a bound on the summed analytic row. -/
theorem actual_finite_normalized_row_bound (A : J→J→ℝ) (f : J→V ι→V ι) (Y d : V ι→J→V ι)
    (hY : ContDiff ℝ ω Y) (hf : ∀ j, ContDiff ℝ ω (f j))
    (h : ∀ x i, Y x i-d x i = ∑ j, A i j • f j (Y x j))
    (x : V ι) {a L : ℝ} (ha : 0≤a) (hL : 0≤L) (hα : a*L≤1/8)
    (hrow : ∀ i, ∑ j, |A i j|≤L)
    (H : (ι→ℝ)→ℝ) (hH : ∀ w,0≤H w)
    {m : ℝ} (hm : 0<m) (hCoerc : ∀ w,m*Real.sqrt (energy w) ≤ Real.sqrt (H w))
    (hlocal : ∀ (c : ℕ→ℝ) (k : ℕ), 0<k →
      (∀ l, 0<l → l≤k →
        c l ∈ budgetSet (rowTensor Y d x l) (fun _ w=>Real.sqrt (H w))) →
      ∃ Q : J→Composition k→(PUnit.{1}⊕Fin k)→(ι→ℝ)→ℝ,
        (∀ γ : Composition k,0≤geomFactor c γ) ∧
        (∀ j γ s w,0≤Q j γ s w) ∧
        (∀ i γ s w,∑ j,|A i j| *Q j γ s w≤L*H w) ∧
        (∀ j (γ : Composition k),allSplits (orderedTensor f Y x j γ) (a*geomFactor c γ)) ∧
        (∀ j γ,allTests (orderedTensor f Y x j γ)
          (fun s w=>(a*geomFactor c γ)*Real.sqrt (Q j γ s w)) 1))
    {k : ℕ} (hk : 0<k) :
    (a*L)*(8:ℝ)^k ∈ budgetSet (rowTensor Y d x k) (fun _ w=>Real.sqrt (H w)) := by
  apply budgetSet_le_source (fun _ _ _=>Real.sqrt_nonneg _)
    (fun _=>budgetSet_nonempty_of_coercive hm (fun _ w=>hCoerc w)) (mul_nonneg ha hL) hα _ hk
  intro c n hn hc
  obtain ⟨Q,hB,hQ,hQR,hC,hG⟩ := hlocal c n hn hc
  have h0 := row_budget_of_local_terms A f Y d hY hf h x n hL hrow
    (fun γ=>a*geomFactor c γ) (fun γ=>mul_nonneg ha (hB γ)) H hH Q hQ hQR hC hG
  convert h0 using 1
  rw [coeff_C_mul, ← sum_geomFactor c hn, ← mul_sum]
  ring

end
end ColdStartV13.ImplicitRowFiniteRecurrence
