import ColdStartV13.ImplicitRowUniformLocal
import ColdStartV13.ImplicitRowIntegralRecurrence
open Set Filter Finset Polynomial
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowMajorant ColdStartV13.ImplicitRowFiniteRecurrence
open ColdStartV13.ImplicitRowTensorSums ColdStartV13.ImplicitRowIntegralRecurrence
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open private ColdStartV13.ImplicitRowMajorant.trunc_coeff_eq from ColdStartV13.ImplicitRowMajorant
open ColdStartV13.ImplicitRowStarCML ColdStartV13.ImplicitRowTaylor
namespace ColdStartV13.SignedAngularForceReadoutPrice
noncomputable section

/-- A simple dimension-free coefficient budget for the genuine finite
ordered force composition. It is intentionally looser than the sharp
implicit-row majorant and keeps the radius factors separate. -/
theorem geom_sum_rate (c:ℕ→ℝ) (n:ℕ)
    (hb:∀ k,0<k→k≤n→0≤c k ∧ c k≤(8:ℝ)^k) :
    ∑γ:Composition n, geomFactor c γ≤(64:ℝ)^n:=by
  have hterm(γ:Composition n):geomFactor c γ≤(32:ℝ)^n:=by
    unfold geomFactor
    simp only [coeff_C_mul,coeff_add]
    have hc (i:Fin γ.length): (trunc c n).coeff (γ.blocksFun i)=c (γ.blocksFun i):=
      ColdStartV13.ImplicitRowMajorant.trunc_coeff_eq (γ.blocks_pos (γ.blocksFun_mem_blocks i)) (γ.blocksFun_le i)
    simp only [hc]
    have hp(i:Fin γ.length):(0:ℝ)≤(X:ℝ[X]).coeff (γ.blocksFun i):=by rw [coeff_X]; split_ifs <;> norm_num
    have hx(i:Fin γ.length): (X:ℝ[X]).coeff (γ.blocksFun i)≤1:=by rw [coeff_X]; split_ifs <;> norm_num
    calc
      _ ≤ ∏ i:Fin γ.length,4*(8:ℝ)^(γ.blocksFun i) := by
        apply prod_le_prod₀
        · intro i _
          exact mul_nonneg (by norm_num) (add_nonneg (hp i) (hb _ (γ.blocks_pos (γ.blocksFun_mem_blocks i)) (γ.blocksFun_le i)).1)
        · intro i _
          have h1: (1:ℝ)≤(8:ℝ)^(γ.blocksFun i):=one_le_pow₀ (by norm_num)
          linarith [hx i,(hb _ (γ.blocks_pos (γ.blocksFun_mem_blocks i)) (γ.blocksFun_le i)).2]
      _ = (4:ℝ)^γ.length*(8:ℝ)^n:=by rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
        prod_pow_eq_pow_sum,γ.sum_blocksFun]
      _ ≤ (4:ℝ)^n*(8:ℝ)^n:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) γ.length_le) (by positivity)
      _ = (32:ℝ)^n:=by rw [←mul_pow];norm_num
  calc
    _ ≤ ∑ _γ:Composition n,(32:ℝ)^n:=sum_le_sum fun γ _=>hterm γ
    _ = (2:ℝ)^(n-1)*(32:ℝ)^n:=by simp [composition_card]
    _ ≤ (2:ℝ)^n*(32:ℝ)^n:=mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) (by positivity)
    _ = (64:ℝ)^n:=by rw [←mul_pow];norm_num

variable {ι J:Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι

/-- Sum the ordered force terms first, then symmetrize their
coefficient. The actual force jet retains the all-split and
tested-slot budget unchanged under permutations. -/
theorem compose_readout (f:J→E→E) (Y:E→J→E)
    (hY:∀j,ContDiff ℝ ω (fun x=>Y x j)) (hf:∀j,ContDiff ℝ ω (f j))
    (x:E) (j:J) (n:ℕ) (d:Composition n→ℝ)
    (hFunc:∀γ:Composition n, allSplits (orderedTensor f Y x j γ) (d γ) ∧
      allTests (orderedTensor f Y x j γ) (fun _ v=>Real.sqrt (energy v)) (d γ)) :
    allSplits (coeffTensor (jet (fun y=>f j (Y y j)) x n)) (∑γ,d γ) ∧
    allTests (coeffTensor (jet (fun y=>f j (Y y j)) x n)) (fun _ v=>Real.sqrt (energy v)) (∑γ,d γ) :=by
  rw [composition_coefficient_tensor f Y hY hf x n j]
  have hSplit:=allSplits_linearCombination (fun _ : Composition n=>(1:ℝ)) d (orderedTensor f Y x j)
    (fun γ=>(hFunc γ).1)
  have hTest:=allTests_linearCombination (fun _ : Composition n=>(1:ℝ)) (orderedTensor f Y x j)
    (fun _ _ v=>Real.sqrt (energy v)) d (fun γ=>(hFunc γ).2)
  have ht:allTests (linearCombination (fun _ : Composition n=>1) (orderedTensor f Y x j))
      (fun _ v=>(∑γ,d γ)*Real.sqrt (energy v)) 1:=by
    simpa only [abs_one,one_mul,←sum_mul] using hTest
  have hh:=allTests_symmetrize ht
  constructor
  · apply allSplits_symmetrize
    simpa only [abs_one,one_mul] using hSplit
  · intro i v
    have hp : 0<(n.factorial:ℝ):=by positivity
    simpa only [one_mul,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,
      ←mul_assoc,mul_inv_cancel₀ hp.ne'] using hh i v
end
end ColdStartV13.SignedAngularForceReadoutPrice
#print axioms ColdStartV13.SignedAngularForceReadoutPrice.geom_sum_rate
#print axioms ColdStartV13.SignedAngularForceReadoutPrice.compose_readout

