import ColdStartV13.ClockGaussianSupport
import ColdStartV13.ImplicitRowBlockLift
import ColdStartV13.ImplicitRowLinearSplit
import ColdStartV13.GainAxisTestedRestriction
import ColdStartV13.GainAxisJacobianEnergy

/-! Pulling back a tested physical force onto its actual one-block
Gaussian affine slice preserves the derivative-energy cap. -/
namespace ColdStartV13.ClockForceTest
open Finset InnerProductSpace
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ClockGaussianSupport ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ImplicitRowStarCML ColdStartV13.ImplicitRowTensorSlots
open ColdStartV13.ImplicitRowTestedSlots ColdStartV13.ImplicitRowLinearSplit
open ColdStartV13.GainAxisTestedRestriction ColdStartV13.GainAxisJacobianEnergy
open private ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm from ColdStartV13.ImplicitRowTestedSlots
open private ColdStartV13.ClockGaussianSupport.jet_eq_fderiv_smooth ColdStartV13.ClockGaussianSupport.lifted_jet_inl
  ColdStartV13.ClockGaussianSupport.lifted_jet_outside from ColdStartV13.ClockGaussianSupport
open scoped ContDiff
noncomputable section

private def readWord {K : Type*} {n : ℕ} : (Fin n→K) ↪
    ({j : PUnit.{1}⊕Fin n // j≠.inl PUnit.unit}→K) where
  toFun v z := match z with
    | ⟨.inl ⟨⟩,hne⟩ => False.elim (hne rfl)
    | ⟨.inr j,_⟩ => v j
  inj' _v _w h := funext fun j=>congrFun h ⟨.inr j,by simp⟩

theorem energy_inj {A D : Type*} [Fintype A] [Fintype D] (f : D→ℝ) (e : A↪D) :
    energy (f ∘ e)≤energy f := by
  classical
  unfold energy
  rw [show (∑ x,((f ∘ e) x)^2)=∑ x ∈ univ.map e,(f x)^2 from (sum_map univ e (fun x=>(f x)^2)).symm]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>sq_nonneg _)

theorem fixed_output_energy {K : Type*} [Fintype K] {n : ℕ}
    (T : Tensor (PUnit.{1}⊕Fin n) K) {c : ℝ}
    (h : allTests T (fun _ v=>Real.sqrt (energy v)) c) (u : K→ℝ) :
    (∑ d : Fin n→K,(∑ k,u k*T (Sum.elim (fun _=>k) d))^2)≤c^2*energy u := by
  classical
  let f := testAt T (.inl PUnit.unit) u
  have he (d : Fin n→K) : f (readWord d)=∑ k,u k*T (Sum.elim (fun _=>k) d) := by
    unfold f testAt
    apply sum_congr rfl
    intro k _
    congr 1
    apply congrArg T
    funext j
    cases j with
    | inl a => cases a; simp
    | inr b => simp [readWord]; rfl
  have hR := energy_inj f readWord
  have h0 := h (.inl PUnit.unit) u
  change hsNorm f≤c*Real.sqrt (energy u) at h0
  simp only [hsNorm,ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm] at h0
  have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg (energy f)) h0 2
  rw [Real.sq_sqrt (energy_nonneg f),mul_pow,Real.sq_sqrt (energy_nonneg u)] at h1
  simpa only [energy,Function.comp_apply,he] using hR.trans h1

variable {B ι : Type} [Fintype B] [DecidableEq B] [Fintype ι] [DecidableEq ι]
local notation "W" => V ι
local notation "E" => V (B×ι)
local notation "X" => V (ι⊕ι)

set_option maxHeartbeats 650000 in
/-- A tested output and an arbitrary selected Gaussian input block of
the true spatial force give exactly the pointwise ordered scalar energy.
The spare block adds identically zero coefficients. -/
theorem physical_force_test_energy (P : E→E) (hP : ContDiff ℝ ∞ P) (b o : B) (c : E)
    (h : W) (w : X) (n : ℕ) {ρ C : ℝ}
    (hC : allTests (coeffTensor (iteratedFDeriv ℝ n P (c+includeBlock b (projectLeft w))))
      (fun _ v=>Real.sqrt (energy v)) C) :
    let q := fun v : W=> innerSL ℝ h (projectBlock o (P (c+includeBlock b v)))
    ∑ d : Fin n→ι⊕ι, (ColdStartV13.ClockProductRows.jet ρ d (q ∘ projectLeft) w)^2 ≤
      ρ^(2*n)*C^2*‖h‖^2 := by
  intro q
  let T := restrictSlots (coeffTensor (iteratedFDeriv ℝ n P (c+includeBlock b (projectLeft w))))
    (Sum.elim (fun _=>o) (fun _=>b))
  have hE := fixed_output_energy T
    (allTests_restrictSlots _ _ hC) (fun i=>h i)
  have hNorm : energy (fun i=>h i)=‖h‖^2 := by
    rw [← sqrt_energy_eq_norm,Real.sq_sqrt (energy_nonneg _)]
  rw [hNorm] at hE
  let p := (innerSL ℝ h).comp (projectBlock o : E→L[ℝ]W)
  have hP' : ContDiff ℝ ∞ ((p ∘ P) ∘ (c+·)) :=
    (p.contDiff.comp hP).comp (contDiff_const.add contDiff_id)
  have hq : ContDiff ℝ ∞ q := hP'.comp (includeBlock (ι:=ι) b).contDiff
  have hCoord (d : Fin n→ι) :
      ColdStartV13.ClockProductRows.jet ρ d q (projectLeft w)=
        ρ^n*∑ k,h k*T (Sum.elim (fun _=>k) d) := by
    rw [ColdStartV13.ClockGaussianSupport.jet_eq_fderiv_smooth ρ n d q hq]
    congr 1
    change iteratedFDeriv ℝ n (((p ∘ P) ∘ (c+·)) ∘ includeBlock b) (projectLeft w)
      (fun j=>basisDir (d j)) = _
    rw [(includeBlock b).iteratedFDeriv_comp_right hP' _ (by simp)]
    change iteratedFDeriv ℝ n (fun y=>(p ∘ P) (c+y)) (includeBlock b (projectLeft w))
      (fun j=>includeBlock b (basisDir (d j))) = _
    rw [iteratedFDeriv_comp_add_left, p.iteratedFDeriv_comp_left (hP.contDiffAt) (by simp)]
    let v := iteratedFDeriv ℝ n P (c+includeBlock b (projectLeft w))
      (fun j=>includeBlock b (basisDir (d j)))
    change innerSL ℝ h (projectBlock o v)=_
    have hk (k : ι) : v (o,k)=T (Sum.elim (fun _=>k) d) := by
      change iteratedFDeriv ℝ n P (c+includeBlock b (projectLeft w))
        (fun j=>includeBlock b (basisDir (d j))) (o,k) =
        iteratedFDeriv ℝ n P (c+includeBlock b (projectLeft w)) (fun j=>basisDir (b,d j)) (o,k)
      exact congrArg (fun u=>iteratedFDeriv ℝ n P (c+includeBlock b (projectLeft w)) u (o,k))
        (funext fun _=>includeBlock_basis ..)
    simp only [innerSL_apply_apply,PiLp.inner_apply,RCLike.inner_apply,RCLike.conj_to_real,
      projectBlock_apply,hk,mul_comm]
  let e := inlWords (ι:=ι) n
  let J := fun d : Fin n→ι⊕ι=>ColdStartV13.ClockProductRows.jet ρ d (q ∘ projectLeft) w
  have hOut (d : Fin n→ι⊕ι) (hd : d∉univ.map e) : J d=0 := by
    apply ColdStartV13.ClockGaussianSupport.lifted_jet_outside
    rintro ⟨a,ha⟩
    exact hd (mem_map.mpr ⟨a,mem_univ _,ha⟩)
    exact hq
  change energy J≤_
  unfold energy
  rw [← sum_subset (subset_univ (univ.map e)) (fun d _ hd=>by rw [hOut d hd]; norm_num),sum_map]
  have hw (d : Fin n→ι) : J (e d)=ρ^n*∑ k,h k*T (Sum.elim (fun _=>k) d) := by
    rw [show J (e d)=ColdStartV13.ClockProductRows.jet ρ d q (projectLeft w)
      from ColdStartV13.ClockGaussianSupport.lifted_jet_inl ρ n d q hq w]
    exact hCoord d
  simp_rw [hw,mul_pow,← mul_sum]
  exact (mul_le_mul_of_nonneg_left hE (sq_nonneg (ρ^n))).trans_eq
    (by rw [← pow_mul,Nat.mul_comm n 2]; ring)

end
end ColdStartV13.ClockForceTest
#print axioms ColdStartV13.ClockForceTest.physical_force_test_energy
