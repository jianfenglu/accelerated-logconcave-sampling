import ColdStartV13.VisitStackNativeDisplacementCap
import ColdStartV13.VisitStackFixedInputPrice
import ColdStartV13.VisitStackNativeFibreChart
import ColdStartV13.VisitStackFixedReadJet

namespace ColdStartV13.VisitStackNativeFixedCap
open ContinuousLinearMap
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackMixedScale
open ColdStartV13.VisitStackArrayScale ColdStartV13.VisitStackNativeDisplacementCap
open ColdStartV13.VisitStackNativeFibreChart ColdStartV13.VisitStackFixedInputPrice
open ColdStartV13.VisitPositionFixedStackChart ColdStartV13.VisitStackFixedReadJet
open ColdStartV13.GaussianSobolev (V)
open scoped NNReal ContDiff
noncomputable section
variable {X A : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem chart_caps (e : X×A≃X×A) (hp : ∀ z,(e z).1=z.1)
    (he : ContDiff ℝ 1 e) (hi : ContDiff ℝ 1 e.symm)
    (x : X) (a : A) {T : NNReal}
    (h : LipschitzWith T (fun y : X×A=>(e y).2-y.2)) :
    ‖(arrayJacobian e hp he hi x a).toContinuousLinearMap-ContinuousLinearMap.id ℝ A‖≤T ∧
      ‖fderiv ℝ (fun y=>output e y a) x‖≤T := by
  let F := fun y : X×A=>(e y).2-y.2
  have hf : Differentiable ℝ F := (he.snd.sub contDiff_snd).differentiable one_ne_zero
  let D := fderiv ℝ F (x,a)
  have hD : ‖D‖≤T := norm_fderiv_le_of_lipschitz (𝕜:=ℝ) (x₀:=(x,a)) h
  let J := arrayJacobian e hp he hi x a
  have hF := (hf (x,a)).hasFDerivAt
  have hX : fderiv ℝ (fun y=>output e y a) x=D.comp (inl ℝ X A) := by
    have hL := (hF.comp x (hasFDerivAt_prodMk_left (𝕜:=ℝ) x a)).fderiv
    change fderiv ℝ (fun y=>output e y a-a) x = D.comp (inl ℝ X A) at hL
    have hdO : ContDiff ℝ 1 (fun y : X=>output e y a) :=
      he.snd.comp (contDiff_id.prodMk (contDiff_const (c:=a)))
    have hO := (hdO.differentiable one_ne_zero x).hasFDerivAt
    have hC := (hO.sub (hasFDerivAt_const a x)).fderiv
    change fderiv ℝ (fun y=>output e y a-a) x =
      fderiv ℝ (fun y=>output e y a) x-0 at hC
    rw [sub_zero] at hC
    exact hC.symm.trans hL
  have hJ : J.toContinuousLinearMap-ContinuousLinearMap.id ℝ A=D.comp (inr ℝ X A) := by
    have hL := (hF.comp a (hasFDerivAt_prodMk_right (𝕜:=ℝ) x a)).fderiv
    have hdO : ContDiff ℝ 1 (fun y : A=>output e x y) :=
      he.snd.comp ((contDiff_const (c:=x)).prodMk contDiff_id)
    have hO := (hdO.differentiable one_ne_zero a).hasFDerivAt
    have hC := (hO.sub (hasFDerivAt_id (𝕜:=ℝ) a)).fderiv
    change fderiv ℝ (fun y=>output e x y-y) a =
      fderiv ℝ (fun y=>output e x y) a-ContinuousLinearMap.id ℝ A at hC
    have hJ₀ := (arrayJacobian_original e hp he hi x a).1
    change J.toContinuousLinearMap=fderiv ℝ (fun y=>output e x y) a at hJ₀
    change fderiv ℝ (fun y=>output e x y-y) a = D.comp (inr ℝ X A) at hL
    rw [hJ₀]
    exact hC.symm.trans hL
  have hInL : ‖inl ℝ X A‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    simp [inl_apply,Prod.norm_def]
  have hInR : ‖inr ℝ X A‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    simp [inr_apply,Prod.norm_def]
  rw [show (arrayJacobian e hp he hi x a).toContinuousLinearMap-ContinuousLinearMap.id ℝ A =
    D.comp (inr ℝ X A) from hJ,hX]
  exact ⟨(ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hD hInR (norm_nonneg _) T.coe_nonneg).trans_eq (mul_one _)),
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hD hInL (norm_nonneg _) T.coe_nonneg).trans_eq (mul_one _))⟩

#print axioms chart_caps
end
end ColdStartV13.VisitStackNativeFixedCap
