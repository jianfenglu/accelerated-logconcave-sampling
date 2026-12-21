import ColdStartV13.ImplicitRowUniformLocal
import ColdStartV13.ImplicitRowIntegralRecurrence
import Mathlib.Combinatorics.Enumerative.Composition

/-!
# Actual continuum force readout from a normalized displacement cap

The Gaussian Sobolev proof needs a spatially differentiated
readout. Using only the coarse displacement coefficient cap
α·8^k gives a·16^k for the true readout (an explicitly stated
constant-factor stretch in the derivative base).
-/

namespace ColdStartV13.ImplicitRowForceReadout

open Finset Polynomial
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowTensorSums ColdStartV13.ImplicitRowFiniteRecurrence
open ColdStartV13.ImplicitRowFinitePrimitive ColdStartV13.ImplicitRowLeastBudget
open ColdStartV13.ImplicitRowMajorant ColdStartV13.ImplicitRowAffineStars
open ColdStartV13.ImplicitRowAffineExpansion ColdStartV13.ImplicitRowUniformLocal
open ColdStartV13.ImplicitRowIntegralRecurrence
open private ColdStartV13.ImplicitRowMajorant.trunc_coeff_eq from ColdStartV13.ImplicitRowMajorant
open scoped ContDiff

noncomputable section

/-- Composition weights bounded from the explicit coarse
normalized displacement majorant, with no analytic remainder. -/
theorem coarse_geomFactor_le {α : ℝ} (hα : 0≤α) (hα' : α≤1/8)
    {n : ℕ} (γ : Composition n) :
    geomFactor (fun k=>α*(8:ℝ)^k) γ ≤ (8:ℝ)^n := by
  unfold geomFactor
  have hn (i : Fin γ.length) : 0<γ.blocksFun i := γ.blocks_pos (γ.blocksFun_mem_blocks i)
  have hM (i : Fin γ.length) := γ.blocksFun_le i
  have he (i : Fin γ.length) :
      (C (2:ℝ)*(X+trunc (fun k=>α*(8:ℝ)^k) n)).coeff (γ.blocksFun i)=
        2*((if γ.blocksFun i=1 then 1 else 0)+α*(8:ℝ)^(γ.blocksFun i)) := by
    rw [coeff_C_mul,coeff_add,coeff_X,ColdStartV13.ImplicitRowMajorant.trunc_coeff_eq (hn i) (hM i)]
    simp [eq_comm]
  simp_rw [he]
  calc
    _ ≤ ∏ i,(8:ℝ)^(γ.blocksFun i) := by
      apply Finset.prod_le_prod₀
      · intro i _
        by_cases hi : γ.blocksFun i=1 <;> simp [hi] <;> positivity
      · intro i _
        by_cases hi : γ.blocksFun i=1
        · simp [hi]; linarith
        · rw [ite_eq_right hi,zero_add,← mul_assoc]
          exact (mul_le_mul_of_nonneg_right (by linarith : 2*α≤1)
            (by positivity : (0:ℝ)≤8^(γ.blocksFun i))).trans_eq (one_mul _)
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum,γ.sum_blocksFun]

theorem coarse_geom_sum_le {α : ℝ} (hα : 0≤α) (hα' : α≤1/8) (n : ℕ) :
    (∑ γ : Composition n,geomFactor (fun k=>α*(8:ℝ)^k) γ) ≤ (16:ℝ)^n := by
  calc
    _ ≤ ∑ _ : Composition n,(8:ℝ)^n := sum_le_sum (fun γ _=>coarse_geomFactor_le hα hα' γ)
    _ = (2:ℝ)^(n-1)*(8:ℝ)^n := by
      simp [composition_card,nsmul_eq_mul]
    _ ≤ (2:ℝ)^n*(8:ℝ)^n := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num

variable {ι J : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 850000 in
/-- Exact source readout coefficients control every split and
tested slot in H=aI, using the proved implicit displacement
bound. No loss depends on the row index type. -/
theorem true_force_readout_euclidean (f : J→V ι→V ι) (Y d : V ι→J→V ι)
    (hY : ∀ j,ContDiff ℝ ω (fun y=>Y y j)) (hd : ∀ j,ContDiff ℝ ω (fun y=>d y j))
    (hf : ∀ j,ContDiff ℝ ω (f j))
    (x : V ι) {a α : ℝ} (ha : 0≤a) (hα : 0≤α) (hα' : α≤1/8)
    (hForce : ∀ j k,0<k →
      allSplits (coeffTensor (fJet f Y x j k)) (a*(2:ℝ)^k) ∧
      allTests (coeffTensor (fJet f Y x j k)) (fun _ w=>Real.sqrt (energy w)) (a*(2:ℝ)^k))
    (hAffine : ∀ j,allSplits (coeffTensor (dJet d x j 1)) 1)
    (hdZero : ∀ j k,1<k → dJet d x j k=0)
    (hPush : ∀ {k : ℕ} (γ : Composition k) (s : Fin γ.length)
      (e : Fin (γ.blocks.get s)≃PUnit.{1}) (j : J) (w : ι→ℝ),
      energy (affinePush e (childCoeff γ.blocks (fun p=>dJet d x j (γ.blocks.get p)) s) w)≤energy w)
    (hbud : ∀ k,0<k → α*(8:ℝ)^k ∈ budgetSet (rowTensor Y d x k) (fun _ w=>Real.sqrt (energy w)))
    {n : ℕ} (hn : 0<n) (j : J) :
    allSplits (coeffTensor (jet (fun y=>f j (Y y j)) x n)) (a*(16:ℝ)^n) ∧
    allTests (coeffTensor (jet (fun y=>f j (Y y j)) x n))
      (fun _ w=>Real.sqrt (energy w)) (a*(16:ℝ)^n) := by
  let c := fun k : ℕ=>α*(8:ℝ)^k
  obtain ⟨hγ,hComp⟩ := ordered_uniform_controls f Y d hY hd x ha hForce hAffine hdZero hPush
    c hn (fun k hk _=>hbud k hk)
  let T := linearCombination (fun _ : Composition n=>1) (orderedTensor f Y x j)
  have hCap : (∑ γ : Composition n,a*geomFactor c γ)≤a*(16:ℝ)^n := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (coarse_geom_sum_le hα hα' n) ha
  have hs := allSplits_linearCombination (fun _ : Composition n=>1) (fun γ=>a*geomFactor c γ)
    (orderedTensor f Y x j) (fun γ=>(hComp j γ).1)
  have hs0 : allSplits T (∑ γ : Composition n,a*geomFactor c γ) := by
    simpa only [abs_one,one_mul,T] using hs
  have hs1 : allSplits T (a*(16:ℝ)^n) := by
    intro p hp hp' u v
    exact (hs0 p hp hp' u v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCap (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _))
  have ht := allTests_linearCombination (fun _ : Composition n=>1) (orderedTensor f Y x j)
    (fun _ _ w=>Real.sqrt (energy w)) (fun γ=>a*geomFactor c γ) (fun γ=>(hComp j γ).2)
  have ht1 : allTests T (fun _ w=>a*(16:ℝ)^n*Real.sqrt (energy w)) 1 := by
    intro s w
    have hx := ht s w
    simp only [one_mul,abs_one,← sum_mul] at hx ⊢
    exact hx.trans (mul_le_mul_of_nonneg_right hCap (Real.sqrt_nonneg _))
  have hSym := allTests_symmetrize ht1
  have hnf : 0<(n.factorial:ℝ) := by positivity
  rw [composition_coefficient_tensor f Y hY hf x n j]
  refine ⟨allSplits_symmetrize hs1,fun s w=>?_⟩
  simpa only [one_mul,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,
    nsmul_eq_mul,← mul_assoc,mul_inv_cancel₀ hnf.ne',one_mul] using hSym s w

end
end ColdStartV13.ImplicitRowForceReadout
