import ColdStartV13.GainAxisWeightedRestriction
import ColdStartV13.GainAxisBlockUnits

namespace ColdStartV13.GainAxisWeightedBlockUnits

open Finset
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTestedSlots ColdStartV13.ImplicitRowTensorSlots
open ColdStartV13.ImplicitRowTensorSums ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.GainAxisBlockUnits
open ColdStartV13.GainAxisTestedRestriction

noncomputable section
universe u
variable {B ι : Type u} [Fintype B] [DecidableEq B] [Fintype ι] [DecidableEq ι]

/-- Convert the true same-path Hessian tested jet into physical
centre/momentum units. Neither zero-extension nor diagonal scaling
changes the physical quadratic used for the chosen marked direction. -/
theorem tested_blockScaled_deriv_hessian (f : V (B×ι)→V (B×ι)) {n : ℕ}
    (hf : ContDiff ℝ n f) (q : B→ℝ) (hq : ∀ j,0≤q j) (z : V (B×ι))
    (b : PUnit.{1}⊕Fin n→B) (H : (ι→ℝ)→ℝ) (h₀ : H 0=0) {c : ℝ}
    (h : allTests (coeffTensor (iteratedFDeriv ℝ n f (blockScale q z)))
      (fun _ w => Real.sqrt (blockReference H w)) c) :
    allTests (restrictSlots (coeffTensor (iteratedFDeriv ℝ n (f ∘ blockScale q) z)) b)
      (fun _ w=>Real.sqrt (H w)) ((∏ j : Fin n,q (b (.inr j)))*c) := by
  rw [restrict_blockScaled_deriv f hf q z b]
  let D := restrictSlots (coeffTensor (iteratedFDeriv ℝ n f (blockScale q z))) b
  let p := ∏ j : Fin n, q (b (.inr j))
  have hp : 0≤p := prod_nonneg (fun j _=>hq (b (.inr j)))
  have hD : allTests D (fun _ w=>Real.sqrt (H w)) c :=
    ColdStartV13.GainAxisWeightedRestriction.allTests_restrictSlots_hessian _ b H h₀ h
  have eq : (fun v=>p*D v) = linearCombination (fun _ : PUnit.{1}=>p) (fun _=>D) := by
    funext v
    simp [linearCombination]
  change allTests (fun v=>p*D v) _ (p*c)
  rw [eq]
  intro i w
  simpa [abs_of_nonneg hp,mul_assoc] using
    allTests_linearCombination (fun _ : PUnit.{1}=>p) (fun _=>D)
      (fun _ _ v=>Real.sqrt (H v)) (fun _=>c) (fun _=>hD) i w

section Factorial
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowPhysicalScale

/-- Simultaneously restore the raw factorial and one 1/r factor per
physical centre slot, without changing the same-path Hessian test. -/
theorem tested_blockScaled_taylor_hessian (f : V (B×ι)→V (B×ι)) {n : ℕ}
    (hf : ContDiff ℝ n f) (q : B→ℝ) (hq : ∀ j,0≤q j) (z : V (B×ι))
    (b : PUnit.{1}⊕Fin n→B) (H : (ι→ℝ)→ℝ) (h₀ : H 0=0) {c : ℝ}
    (hS : allSplits (coeffTensor (jet f (blockScale q z) n)) c)
    (hT : allTests (coeffTensor (jet f (blockScale q z) n))
      (fun _ w => Real.sqrt (blockReference H w)) c) :
    allTests (restrictSlots (coeffTensor (iteratedFDeriv ℝ n (f ∘ blockScale q) z)) b)
      (fun _ w=>Real.sqrt (H w)) ((∏ j : Fin n,q (b (.inr j)))*((n.factorial:ℝ)*c)) := by
  have h₁ : 0≤(n.factorial:ℝ) := by positivity
  have hraw : iteratedFDeriv ℝ n f (blockScale q z) =
      (n.factorial:ℝ) • jet f (blockScale q z) n := by
    rw [jet,smul_smul,mul_inv_cancel₀ (by positivity : (n.factorial:ℝ) ≠ 0),one_smul]
  apply tested_blockScaled_deriv_hessian f hf q hq z b H h₀
  rw [hraw,coeffTensor_smul]
  exact (scaled_controls hS hT h₁).2

end Factorial

section OrdinarySplits

/-- The ambient Hessian tensor's ordinary splits survive both heterogeneous
block restriction and the physical input-slot Jacobian. This includes the
balanced 2|2 splits needed when a terminal third derivative enters D²K. -/
theorem splits_blockScaled_deriv (f : V (B×ι)→V (B×ι)) {n : ℕ}
    (hf : ContDiff ℝ n f) (q : B→ℝ) (hq : ∀ j,0≤q j) (z : V (B×ι))
    (b : PUnit.{1}⊕Fin n→B) {c : ℝ}
    (h : allSplits (coeffTensor (iteratedFDeriv ℝ n f (blockScale q z))) c) :
    allSplits (restrictSlots (coeffTensor (iteratedFDeriv ℝ n (f ∘ blockScale q) z)) b)
      ((∏ j : Fin n,q (b (.inr j)))*c) := by
  rw [restrict_blockScaled_deriv f hf q z b]
  let D := restrictSlots (coeffTensor (iteratedFDeriv ℝ n f (blockScale q z))) b
  let p := ∏ j : Fin n, q (b (.inr j))
  have hp : 0≤p := prod_nonneg (fun j _=>hq (b (.inr j)))
  have hD : allSplits D c :=
    ColdStartV13.GainAxisWeightedRestriction.allSplits_restrictSlots _ b h
  have eq : (fun v=>p*D v) = linearCombination (fun _ : PUnit.{1}=>p) (fun _=>D) := by
    funext v
    simp [linearCombination]
  change allSplits (fun v=>p*D v) (p*c)
  rw [eq]
  simpa [abs_of_nonneg hp] using
    allSplits_linearCombination (fun _ : PUnit.{1}=>p) (fun _=>c) (fun _=>D) (fun _=>hD)

open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowPhysicalScale

theorem splits_blockScaled_taylor (f : V (B×ι)→V (B×ι)) {n : ℕ}
    (hf : ContDiff ℝ n f) (q : B→ℝ) (hq : ∀ j,0≤q j) (z : V (B×ι))
    (b : PUnit.{1}⊕Fin n→B) (H : (ι→ℝ)→ℝ) {c : ℝ}
    (hS : allSplits (coeffTensor (jet f (blockScale q z) n)) c)
    (hT : allTests (coeffTensor (jet f (blockScale q z) n))
      (fun _ w => Real.sqrt (blockReference H w)) c) :
    allSplits (restrictSlots (coeffTensor (iteratedFDeriv ℝ n (f ∘ blockScale q) z)) b)
      ((∏ j : Fin n,q (b (.inr j)))*((n.factorial:ℝ)*c)) := by
  have h₁ : 0≤(n.factorial:ℝ) := by positivity
  have hraw : iteratedFDeriv ℝ n f (blockScale q z) =
      (n.factorial:ℝ) • jet f (blockScale q z) n := by
    rw [jet,smul_smul,mul_inv_cancel₀ (by positivity : (n.factorial:ℝ) ≠ 0),one_smul]
  apply splits_blockScaled_deriv f hf q hq z b
  rw [hraw,coeffTensor_smul]
  exact (scaled_controls hS hT h₁).1

end OrdinarySplits

end
end ColdStartV13.GainAxisWeightedBlockUnits
#print axioms ColdStartV13.GainAxisWeightedBlockUnits.tested_blockScaled_deriv_hessian

#print axioms ColdStartV13.GainAxisWeightedBlockUnits.tested_blockScaled_taylor_hessian

#print axioms ColdStartV13.GainAxisWeightedBlockUnits.splits_blockScaled_taylor
