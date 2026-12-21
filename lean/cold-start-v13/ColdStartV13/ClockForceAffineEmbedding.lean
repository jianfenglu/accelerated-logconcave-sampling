import ColdStartV13.ClockForceTest
import ColdStartV13.ClockGaussianSupport
import ColdStartV13.ClockJoinedFlow
import ColdStartV13.ImplicitRowBlockLift
import ColdStartV13.GainAxisJacobianEnergy

/-! Tested physical spatial force derivatives on a genuine two-Gaussian
block affine slice: coordinate pullback is injective, not an HS norm bound
on the untested full tensor. -/
namespace ColdStartV13.ClockForceAffineEmbedding
open Finset InnerProductSpace
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ClockForceTest ColdStartV13.ClockProductRows
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowLinearSplit ColdStartV13.ClockJoinedFlow
open ColdStartV13.ClockJoinedGaussian ColdStartV13.GainAxisJacobianEnergy
open private ColdStartV13.ClockGaussianSupport.jet_eq_fderiv_smooth from ColdStartV13.ClockGaussianSupport
open scoped ContDiff
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

set_option maxHeartbeats 560000 in
theorem embedded_force_test_energy (P : V J→V J) (hP : ContDiff ℝ ∞ P)
    (a h : V J) (E : V I→L[ℝ]V J) (b : I↪J) (hb : ∀ i,E (basisDir i)=basisDir (b i))
    (w : V I) (n : ℕ) {ρ C : ℝ}
    (hC : allTests (coeffTensor (iteratedFDeriv ℝ n P (a+E w)))
      (fun _ v=>Real.sqrt (energy v)) C) :
    let f := fun v : V I=>innerSL ℝ h (P (a+E v))
    ∑ d : Fin n→I,(jet ρ d f w)^2 ≤ ρ^(2*n)*C^2*‖h‖^2 := by
  intro f
  let T := coeffTensor (iteratedFDeriv ℝ n P (a+E w))
  let U := fun d : Fin n→J=>∑ k,h k*T (Sum.elim (fun _=>k) d)
  have hE := fixed_output_energy T hC (fun i=>h i)
  rw [show energy (fun i=>h i)=‖h‖^2 by rw [← sqrt_energy_eq_norm,Real.sq_sqrt (energy_nonneg _)]] at hE
  let e : (Fin n→I) ↪ (Fin n→J) :=
    ⟨fun d=>b ∘ d,fun _d _u he=>funext fun j=>b.injective (congrFun he j)⟩
  have hR := (energy_inj U e).trans hE
  let L := innerSL ℝ h
  have hP' : ContDiff ℝ ∞ ((L ∘ P) ∘ (a+·)) :=
    (L.contDiff.comp hP).comp (contDiff_const.add contDiff_id)
  have hf : ContDiff ℝ ∞ f := hP'.comp E.contDiff
  have hCoord (d : Fin n→I) : jet ρ d f w=ρ^n*U (e d) := by
    rw [ColdStartV13.ClockGaussianSupport.jet_eq_fderiv_smooth ρ n d f hf]
    congr 1
    change iteratedFDeriv ℝ n (((L ∘ P) ∘ (a+·)) ∘ E) w (fun j=>basisDir (d j)) = _
    rw [E.iteratedFDeriv_comp_right hP' _ (by simp)]
    change iteratedFDeriv ℝ n (fun y=>(L ∘ P) (a+y)) (E w)
      (fun j=>E (basisDir (d j))) = _
    rw [iteratedFDeriv_comp_add_left, L.iteratedFDeriv_comp_left hP.contDiffAt (by simp)]
    simp only [hb]
    let q := iteratedFDeriv ℝ n P (a+E w) (fun j=>basisDir (b (d j)))
    change innerSL ℝ h q=∑ k,h k*T (Sum.elim (fun _=>k) (b ∘ d))
    have he (k : J) : T (Sum.elim (fun _=>k) (b ∘ d))=q k := rfl
    simp only [innerSL_apply_apply,PiLp.inner_apply,RCLike.inner_apply,RCLike.conj_to_real,he]
    exact sum_congr rfl (fun _ _=>mul_comm _ _)
  simp_rw [hCoord,mul_pow,← mul_sum]
  exact (mul_le_mul_of_nonneg_left hR (sq_nonneg (ρ^n))).trans_eq
    (by rw [← pow_mul,Nat.mul_comm n 2]; ring)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "W" => V ι
local notation "X" => V (ι⊕ι)
local notation "D" => V (Option Bool×ι)

/-- Canonical injection of both Gaussian coordinate blocks, leaving
the physical center block untouched. -/
def toGainIndices : (ι⊕ι) ↪ (Option Bool×ι) where
  toFun := Sum.elim (fun i=>(some false,i)) (fun i=>(some true,i))
  inj' i j _h := by cases i <;> cases j <;> simp_all

def toGainGaussian : X→L[ℝ]D :=
  (includeBlock (some false)).comp ((ContinuousLinearMap.fst ℝ W W).comp (splitL (ι:=ι))) +
  (includeBlock (some true)).comp ((ContinuousLinearMap.snd ℝ W W).comp (splitL (ι:=ι)))

theorem toGainGaussian_basis (j : ι⊕ι) :
    toGainGaussian (basisDir j)=basisDir (toGainIndices j) := by
  have hl (i : ι) : (split (basisDir (Sum.inl i) : X)).1=basisDir i := by
    apply PiLp.ext; intro j; simp [basisDir,EuclideanSpace.single]
  have hr (i : ι) : (split (basisDir (Sum.inr i) : X)).2=basisDir i := by
    apply PiLp.ext; intro j; simp [basisDir,EuclideanSpace.single]
  have hzl (i : ι) : (split (basisDir (Sum.inr i) : X)).1=0 := by
    apply PiLp.ext; intro j; simp [basisDir,EuclideanSpace.single]
  have hzr (i : ι) : (split (basisDir (Sum.inl i) : X)).2=0 := by
    apply PiLp.ext; intro j; simp [basisDir,EuclideanSpace.single]
  cases j with
  | inl i =>
    change includeBlock (some false) (split (basisDir (.inl i) : X)).1+
      includeBlock (some true) (split (basisDir (.inl i) : X)).2=basisDir (some false,i)
    rw [hl,hzr,map_zero,add_zero,includeBlock_basis]
  | inr i =>
    change includeBlock (some false) (split (basisDir (.inr i) : X)).1+
      includeBlock (some true) (split (basisDir (.inr i) : X)).2=basisDir (some true,i)
    rw [hzl,hr,map_zero,zero_add,includeBlock_basis]

end
end ColdStartV13.ClockForceAffineEmbedding
#print axioms ColdStartV13.ClockForceAffineEmbedding.embedded_force_test_energy
#print axioms ColdStartV13.ClockForceAffineEmbedding.toGainGaussian_basis
