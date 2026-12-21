import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainNativeWindowB2Charge
import ColdStartV13.VisitNativeF2ActualHighScore
import ColdStartV13.V0808GainB2WholePreshearActual

/-! Operator norm of the exact B₂ multiplier from the actual scaled
native displacement bound. The contraction is in the physical
radius coordinates; no uniform bound on the inverse radius is used. -/
namespace ColdStartV13.V0808GainMultiplierContraction
open ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeChronologicalBridge (dArray)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.VisitNativeAugmentedTest (intoN)
open ColdStartV13.V0808GainNativeWindowB2Charge (physicalW)
open ColdStartV13.V0808GainB2WholePreshearActual.ScaledInverse (diagonal_norm)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "S" => State d n

private theorem lift_two (ν : Fin n→ℝ) (hν : ∑i,(ν i)^2≤4) :
    ‖lift (d:=d) ν‖≤2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro z
  have hs : ‖lift ν z‖^2=(∑i,(ν i)^2)*‖z‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,Finset.sum_mul]
    simp only [lift_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [hs,mul_pow]
  have hν' : ∑i,(ν i)^2≤(2:ℝ)^2 := by
    simpa only [show (2:ℝ)^2=4 by norm_num] using hν
  exact mul_le_mul_of_nonneg_right hν' (sq_nonneg _)

theorem actual (E : S≃S) (hE : Differentiable ℝ E)
    (r : Fin n→ℝ) (hr : ∀i,r i≠0) (hR : ∀i,|r i|≤1)
    (a : A) (ν : Fin n→ℝ) (hν : ∑i,(ν i)^2≤4) :
    let R := scale (d:=d) r hr
    let L := (ContinuousLinearEquiv.refl ℝ X).prodCongr R
    let g := fun y : S=>(E (L.symm y)).2-(L.symm y).2
    (∀y,‖fderiv ℝ g y‖≤1/2) →
    let N := intoN (fun x=>R.toContinuousLinearMap.comp (physicalW E a ν x))
    ∀x,‖N x‖≤1 := by
  intro R L g hG N x
  change ‖(R.toContinuousLinearMap.comp (physicalW E a ν x)).adjoint‖≤1
  rw [LinearIsometryEquiv.norm_map]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [one_mul]
  let y := E.symm (x,a)
  let w : S := (0,lift ν z)
  have hg : Differentiable ℝ g := ((differentiable_snd.comp hE).comp L.symm.differentiable).sub
    (differentiable_snd.comp L.symm.differentiable)
  have hF : g ∘ L=(fun v : S=>(E v).2-v.2) := by
    funext v
    change (E (L.symm (L v))).2-(L.symm (L v)).2=_
    rw [L.symm_apply_apply]
  have hK := ((hg (L y)).hasFDerivAt.comp y L.hasFDerivAt).fderiv
  rw [hF] at hK
  change fderiv ℝ ((Prod.snd ∘ (E : S→S)) - (Prod.snd : S→A)) y = _ at hK
  rw [((hasFDerivAt_snd.comp y (hE y).hasFDerivAt).sub hasFDerivAt_snd).fderiv] at hK
  have hRead : physicalW E a ν x z=fderiv ℝ g (L y) (L w) :=
    congrArg (fun f : S→L[ℝ]A=>f w) hK
  have hW : ‖L w‖≤2*‖z‖ := by
    change ‖((0:X),R (lift ν z))‖≤_
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    exact ((R.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (diagonal_norm r hr hR))).trans
      (((lift ν).le_opNorm z).trans (mul_le_mul_of_nonneg_right (lift_two ν hν) (norm_nonneg _)))
  rw [ContinuousLinearMap.comp_apply,hRead]
  refine ((R.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (diagonal_norm r hr hR))).trans ?_
  exact (((fderiv ℝ g (L y)).le_opNorm _).trans
    (mul_le_mul (hG _) hW (norm_nonneg _) (by norm_num))).trans_eq (by ring)

end
end ColdStartV13.V0808GainMultiplierContraction

#assert_standard_axioms ColdStartV13.V0808GainMultiplierContraction.actual
#print axioms ColdStartV13.V0808GainMultiplierContraction.actual
