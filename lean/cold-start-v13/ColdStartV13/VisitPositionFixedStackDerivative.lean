import ColdStartV13.VisitPositionFixedStackChart
import Mathlib.Analysis.Calculus.FDeriv.Prod

namespace ColdStartV13.VisitPositionFixedStackDerivative
open ContinuousLinearMap ColdStartV13.VisitPositionFixedStackChart
open scoped ContDiff
noncomputable section

variable {X A : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The manuscript's partial position derivative fixes the original
observed A′, not the raw A. In the actual chart this is exactly the
implicit triangular relation ∂A=−J⁻¹D_X A′. -/
theorem fixed_observation_input_derivative
    (e : X×A ≃ X×A) (hp : ∀ z,(e z).1=z.1)
    (he : ContDiff ℝ 1 e) (hi : ContDiff ℝ 1 e.symm)
    (x : X) (a' : A) :
    let a := input e x a'
    let J := arrayJacobian e hp he hi x a
    fderiv ℝ (fun y=>input e y a') x =
      -(J.symm.toContinuousLinearMap.comp (fderiv ℝ (fun y=>output e y a) x)) := by
  intro a J
  let F : X×A→A := fun q=>(e q).2
  let P := fderiv ℝ F (x,a)
  let g := fun y=>input e y a'
  let G := fderiv ℝ g x
  have hF : ContDiff ℝ 1 F := he.snd
  have hg : ContDiff ℝ 1 g := (hi.comp (contDiff_id.prodMk contDiff_const)).snd
  have hconst : (fun y : X=>F (y,g y))=fun _=>a' := by
    funext y
    exact output_input e hp y a'
  have hPG := ((hF.differentiable one_ne_zero (x,a)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).prodMk (hg.differentiable one_ne_zero x).hasFDerivAt)).fderiv
  have hzero : P.comp ((ContinuousLinearMap.id ℝ X).prod G)=0 := by
    change fderiv ℝ (fun y : X=>F (y,g y)) x = _ at hPG
    rw [hconst,fderiv_const_apply] at hPG
    exact hPG.symm
  have hFD : HasFDerivAt F P (x,a) := (hF.differentiable one_ne_zero (x,a)).hasFDerivAt
  have hPx : fderiv ℝ (fun y=>output e y a) x = P.comp (inl ℝ X A) := by
    change fderiv ℝ (fun y=>F (y,a)) x = _
    exact (hFD.comp x (hasFDerivAt_prodMk_left (𝕜:=ℝ) x a)).fderiv
  have hPa : J.toContinuousLinearMap=P.comp (inr ℝ X A) := by
    rw [(arrayJacobian_original e hp he hi x a).1]
    change fderiv ℝ (fun b=>F (x,b)) a = _
    exact (hFD.comp a (hasFDerivAt_prodMk_right (𝕜:=ℝ) x a)).fderiv
  rw [hPx]
  ext u
  have hz : P (u,G u)=0 := by
    have h := DFunLike.congr_fun hzero u
    exact h
  have hz' : P (u,0)+P (0,G u)=0 := by
    rw [←map_add,show ((u,0)+(0,G u):X×A)=(u,G u) by simp]
    exact hz
  have hJ : P (0,G u)=J (G u) := by
    have h := DFunLike.congr_fun hPa (G u)
    exact h.symm
  have hd : J (G u)=-(P (u,0)) := by
    rw [hJ] at hz'
    exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using hz')
  have hR := congrArg J.symm hd
  rw [J.symm_apply_apply,map_neg] at hR
  exact hR

#print axioms fixed_observation_input_derivative
end
end ColdStartV13.VisitPositionFixedStackDerivative
