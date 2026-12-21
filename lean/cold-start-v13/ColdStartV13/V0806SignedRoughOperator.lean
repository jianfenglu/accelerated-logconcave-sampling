import ColdStartV13.VisitStackWholeTreeScaledInverse
import ColdStartV13.VisitNativeChronologicalBridge
import ColdStartV13.StandardAxiomAudit

/-! Restrict the original scaled input derivative to a pure-array direction.
This is the reusable calculus part of VisitStackOriginalAtPreshearWRoughBundle,
without the separate zero-gain all-array observation constructor. -/
namespace ColdStartV13.V0806SignedRoughOperator
open ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.VisitStackWholeTreeScaledInverse (diagonal_norm)
open ColdStartV13.VisitNativeChronologicalBridge (dArray dArray_slice)
open scoped BigOperators
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "S" => State d m

/-- The crude pointwise W bound follows from the genuine first stack
estimate alone. This does not replace the sharper same-Hstar Ω test;
it is for the original finite-precision tail on the same fields. -/
theorem actual (C : S≃S) (hC : Differentiable ℝ C)
    (r : Fin m→ℝ) (hr : ∀k,r k≠0) (hR : ∀k,|r k|≤1)
    {B : ℝ} (hB : 0≤B) :
    let L := (ContinuousLinearEquiv.refl ℝ X).prodCongr (scale (d:=d) r hr)
    (∀w : S,‖fderiv ℝ (fun u : S=>(C (L.symm u)).2-(L.symm u).2) w‖≤B) →
    ∀ (y : S) (v : A),‖dArray C y v-v‖≤B*‖v‖ := by
  intro L hF y v
  let I := ContinuousLinearMap.inr ℝ X A
  let f : S→A := fun w=>(C (L.symm w)).2-(L.symm w).2
  let g : A→S := fun a=>L (y.1,a)
  have hf : Differentiable ℝ f := ((hC.comp L.symm.differentiable).snd).sub L.symm.differentiable.snd
  have hG : HasFDerivAt g (L.toContinuousLinearMap.comp I) y.2 :=
    L.hasFDerivAt.comp y.2 (hasFDerivAt_prodMk_right y.1 y.2)
  have hRaw : HasFDerivAt (fun a : A=>(C (y.1,a)).2-a)
      ((dArray C y)-ContinuousLinearMap.id ℝ A) y.2 := by
    have hD : HasFDerivAt (fun a : A=>(C (y.1,a)).2) (dArray C y) y.2 := by
      have hs : DifferentiableAt ℝ (fun a : A=>(C (y.1,a)).2) y.2 :=
        (((hC y).hasFDerivAt.comp y.2 (hasFDerivAt_prodMk_right y.1 y.2)).snd).differentiableAt
      rw [dArray_slice C hC y]
      exact hs.hasFDerivAt
    exact hD.sub (hasFDerivAt_id y.2)
  have hg : g y.2=L y := rfl
  have hEq : f ∘ g = (fun a : A=>(C (y.1,a)).2-a) := by
    funext a
    change (C (L.symm (L (y.1,a)))).2-(L.symm (L (y.1,a))).2=_
    rw [L.symm_apply_apply]
  have hD := ((hf (g y.2)).hasFDerivAt.comp y.2 hG).fderiv
  have hE : (dArray C y)-ContinuousLinearMap.id ℝ A =
      (fderiv ℝ f (L y)).comp (L.toContinuousLinearMap.comp I) := by
    calc
      _=fderiv ℝ (fun a : A=>(C (y.1,a)).2-a) y.2 := hRaw.fderiv.symm
      _=fderiv ℝ (f ∘ g) y.2 := congrArg (fun F : A→A=>fderiv ℝ F y.2) hEq.symm
      _=_ := by rw [hD,hg]
  have he : dArray C y v-v = fderiv ℝ f (L y) ((0:X),scale r hr v) := by
    have h := DFunLike.congr_fun hE v
    exact h
  have hv : ‖((0:X),scale r hr v)‖≤‖v‖ := by
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    exact ((scale r hr).toContinuousLinearMap.le_opNorm v).trans
      (mul_le_of_le_one_left (norm_nonneg _) (diagonal_norm r hr hR))
  rw [he]
  refine ((fderiv ℝ f (L y)).le_opNorm _).trans ?_
  exact mul_le_mul (hF (L y)) hv (norm_nonneg _) hB

end
end ColdStartV13.V0806SignedRoughOperator

#assert_standard_axioms ColdStartV13.V0806SignedRoughOperator.actual
