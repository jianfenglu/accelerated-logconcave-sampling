import ColdStartV13.V13GainPhysicalSolution
import ColdStartV13.RegSpaceGainAffineBudget
import ColdStartV13.RegSpaceOperatorNorm
import ColdStartV13.ImplicitRowFiniteRecurrence
import ColdStartV13.ImplicitRowLeastBudget
import ColdStartV13.ImplicitRowGainKernel
import ColdStartV13.V13GainCPadding

/-!
# The actual center derivatives used by the composed physical H

The first normalized displacement coefficient costs 48ar.
Together with the true affine center coefficient this gives
the physical center derivative cap 3r, on the same witness.
-/
namespace ColdStartV13.V13GainCCenterDerivative

open Set ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowTensorSlots
open ColdStartV13.ImplicitRowFiniteRecurrence ColdStartV13.ImplicitRowLeastBudget
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowGainKernel
open ColdStartV13.RegSpaceGainAffineBudget ColdStartV13.RegSpaceOperatorNorm
open ColdStartV13.V13GainCPadding
open ColdStartV13.V13GainPhysicalSolution ColdStartV13.ImplicitRowStarCML
open scoped ContDiff

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem actual_center_derivative_norm
    {r a h : ℝ} (hr : 0<r) (ha : 0≤a) (ha₁ : a≤1/128) (hh : 0<h)
    (g : Bool→C(UnitInterval,ℝ)) (hg : ∀ s : UnitInterval,energy (fun j=>g j s)≤1)
    (Y : X (ι:=ι)→C(UnitInterval,V ι)) (hY : Differentiable ℝ Y)
    (x : X (ι:=ι)) (s : ℝ)
    (hB : (a*3)*(16*r)^1*h/h^1 ∈ budgetSet
      (rowTensor (fun y s=>inj (extend (Y y) s))
        (fun y s=>inj (extend (gainAffinePath r g y) s)) x 1)
      (fun _ w=>Real.sqrt (energy w))) :
    ‖fderiv ℝ (fun y=>extend (Y y) s) x‖≤3*r := by
  let t := projIcc (0:ℝ) 1 zero_le_one s
  let T := fun y : X (ι:=ι)=>extend (Y y) s
  let D := scalarRead (ι:=ι) (gainAffineCoefficients r fun j=>g j t)
  let Td := fun y=>inj (T y) - (inj (ι:=ι)).comp D y
  have hE (y : X (ι:=ι)) : D y=extend (gainAffinePath r g y) s :=
    (gainAffinePath_apply r g y t).symm
  have he : (a*3)*(16*r)^1*h/h^1=48*a*r := by
    rw [pow_one,pow_one,mul_div_cancel_right₀ _ hh.ne']
    ring
  have hB' : allSplits (coeffTensor (jet Td x 1)) (48*a*r) := by
    have hb := (hB.2 s).1
    rw [he] at hb
    simpa only [rowTensor,Td,T,comp_apply,hE] using hb
  have h := multilinear_norm_le_split (by decide : (0:ℕ)<1) _ (by positivity) hB'
  rw [jet,Nat.factorial_one,Nat.cast_one,inv_one,one_smul,norm_iteratedFDeriv_one] at h
  let L := ContinuousMap.evalCLM ℝ t (M:=V ι)
  have hTd : DifferentiableAt ℝ T x := L.differentiableAt.comp x (hY x)
  have hTd' : fderiv ℝ Td x=(inj (ι:=ι)).comp (fderiv ℝ T x) - (inj (ι:=ι)).comp D :=
    (((inj (ι:=ι)).hasFDerivAt.comp x hTd.hasFDerivAt).sub
      ((inj (ι:=ι)).comp D).hasFDerivAt).fderiv
  have hD : ‖(inj (ι:=ι)).comp D‖≤2*r :=
    physical_gain_affine_norm (none : Option Bool) r (fun j=>g j t) hr (hg t)
  have hn : ‖(inj (ι:=ι)).comp (fderiv ℝ T x)‖≤3*r := calc
    _ = ‖fderiv ℝ Td x + (inj (ι:=ι)).comp D‖ := by rw [hTd',sub_add_cancel]
    _ ≤ ‖fderiv ℝ Td x‖ + ‖(inj (ι:=ι)).comp D‖ := norm_add_le _ _
    _ ≤ 48*a*r+2*r := add_le_add h hD
    _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr ha₁) hr.le]
  apply opNorm_le_bound _ (by positivity)
  intro y
  rw [← includeBlock_norm (none : Option Bool)]
  change ‖((inj (ι:=ι)).comp (fderiv ℝ T x)) y‖≤3*r*‖y‖
  exact (((inj (ι:=ι)).comp (fderiv ℝ T x)).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg _))

end
end ColdStartV13.V13GainCCenterDerivative
