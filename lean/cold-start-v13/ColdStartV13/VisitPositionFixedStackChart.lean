import ColdStartV13.VisitWeightedStackInverseDerivative
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace ColdStartV13.VisitPositionFixedStackChart
open ContinuousLinearMap
open scoped ContDiff
noncomputable section
variable {X A : Type*}

def output (e : X×A ≃ X×A) (x : X) (a : A) : A := (e (x,a)).2
def input (e : X×A ≃ X×A) (x : X) (a' : A) : A := (e.symm (x,a')).2

theorem inverse_position (e : X×A ≃ X×A) (hp : ∀ z,(e z).1=z.1) (z : X×A) :
    (e.symm z).1=z.1 := by
  have h := hp (e.symm z)
  rw [e.apply_symm_apply] at h
  exact h.symm

theorem input_output (e : X×A ≃ X×A) (hp : ∀ z,(e z).1=z.1) (x : X) :
    Function.LeftInverse (input e x) (output e x) := by
  intro a
  unfold input output
  have h : (x,(e (x,a)).2)=e (x,a) := Prod.ext (hp (x,a)).symm rfl
  rw [h,e.symm_apply_apply]

theorem output_input (e : X×A ≃ X×A) (hp : ∀ z,(e z).1=z.1) (x : X) :
    Function.LeftInverse (output e x) (input e x) := by
  intro a
  unfold input output
  have h : (x,(e.symm (x,a)).2)=e.symm (x,a) := Prod.ext (inverse_position e hp (x,a)).symm rfl
  rw [h,e.apply_symm_apply]

variable [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem slice_contDiff {m : WithTop ℕ∞} (e : X×A ≃ X×A)
    (he : ContDiff ℝ m e) (hi : ContDiff ℝ m e.symm) (x : X) :
    ContDiff ℝ m (output e x) ∧ ContDiff ℝ m (input e x) :=
  ⟨(he.comp (contDiff_const.prodMk contDiff_id)).snd,
   (hi.comp (contDiff_const.prodMk contDiff_id)).snd⟩

/-- The array Jacobian with X frozen is the true inverse pair on each
affine fibre. This wrapper keeps the observation array and the input
array distinct and does not model the Jacobian as independent of X. -/
def arrayJacobian (e : X×A ≃ X×A) (hp : ∀ z,(e z).1=z.1)
    (he : ContDiff ℝ 1 e) (hi : ContDiff ℝ 1 e.symm) (x : X) (a : A) : A≃L[ℝ]A := by
  let F := output e x
  let G := input e x
  let L := fderiv ℝ F a
  let K := fderiv ℝ G (F a)
  have hf := (slice_contDiff e he hi x).1.differentiable one_ne_zero
  have hg := (slice_contDiff e he hi x).2.differentiable one_ne_zero
  have h1 : G ∘ F=id := funext (input_output e hp x)
  have h2 : F ∘ G=id := funext (output_input e hp x)
  have hLK : K.comp L=ContinuousLinearMap.id ℝ A := by
    have h := fderiv_comp a (hg (F a)) (hf a)
    rw [h1,fderiv_id] at h
    exact h.symm
  have hKL : L.comp K=ContinuousLinearMap.id ℝ A := by
    have h := fderiv_comp (F a) (hf (G (F a))) (hg (F a))
    have ha : G (F a)=a := input_output e hp x a
    rw [h2,fderiv_id,ha] at h
    exact h.symm
  refine ContinuousLinearEquiv.equivOfInverse L K (fun a=>?_) (fun a=>?_)
  · exact DFunLike.congr_fun hLK a
  · exact DFunLike.congr_fun hKL a

theorem arrayJacobian_original (e : X×A ≃ X×A) (hp : ∀ z,(e z).1=z.1)
    (he : ContDiff ℝ 1 e) (hi : ContDiff ℝ 1 e.symm) (x : X) (a : A) :
    (arrayJacobian e hp he hi x a).toContinuousLinearMap=fderiv ℝ (output e x) a ∧
      (arrayJacobian e hp he hi x a).symm.toContinuousLinearMap =
        fderiv ℝ (input e x) (output e x a) :=
  ⟨rfl,rfl⟩

#print axioms arrayJacobian_original
end
end ColdStartV13.VisitPositionFixedStackChart
