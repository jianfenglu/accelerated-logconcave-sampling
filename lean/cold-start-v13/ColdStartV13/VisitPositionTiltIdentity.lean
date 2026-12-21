import ColdStartV13.WeightedRowBochner

/-! Exact reference-position integration by parts for a log tilt on
a retained momentum fibre. The position test can be compactly
supported while the Hessian field itself need not be compact. -/
namespace ColdStartV13.VisitPositionTiltIdentity

open Real MeasureTheory MeasureTheory.Measure Finset
open ColdStartV13.GaussianGibbsIBP (gibbs)
open ColdStartV13.GaussianSobolev (V partialD basisDir)
open ColdStartV13.WeightedRowBochner
open private partial_contDiff partial_compact partial_mul from ColdStartV13.GaussianSobolev
open scoped ContDiff

noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 180000 in
theorem tilted_position_column (J K : V I → ℝ) (hJ : ContDiff ℝ 1 J) (hK : ContDiff ℝ 1 K)
    (hZ : Integrable (fun x => exp (-(J x-K x))) (volume : Measure (V I)))
    {q f : V I → ℝ} (hq : ContDiff ℝ 1 q) (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (i : I) :
    let ν := gibbs (J-K)
    Integrable (fun x => q x*partialD i f x) ν ∧
    Integrable (fun x => adjoint J i q x*f x) ν ∧
    Integrable (fun x => q x*partialD i K x*f x) ν ∧
    (∫ x, q x*partialD i f x ∂ν) =
      (∫ x, adjoint J i q x*f x ∂ν)-(∫ x, q x*partialD i K x*f x ∂ν) := by
  let W := J-K
  let ν := gibbs W
  have hW : ContDiff ℝ 1 W := hJ.sub hK
  have : IsProbabilityMeasure ν := isProbabilityMeasure_tilted hZ
  have hD : Integrable (fun x => q x*partialD i f x) ν :=
    (hq.continuous.mul (partial_contDiff (k:=0) hf i).continuous).integrable_of_hasCompactSupport
      ((partial_compact hfc i).mul_left)
  have hAdj : Continuous (adjoint J i q) := by
    unfold adjoint
    exact ((partial_contDiff (k:=0) hJ i).continuous.mul hq.continuous).sub
      (partial_contDiff (k:=0) hq i).continuous
  have hA : Integrable (fun x => adjoint J i q x*f x) ν :=
    (hAdj.mul hf.continuous).integrable_of_hasCompactSupport hfc.mul_left
  have hU : Integrable (fun x => q x*partialD i K x*f x) ν :=
    ((hq.continuous.mul (partial_contDiff (k:=0) hK i).continuous).mul hf.continuous).integrable_of_hasCompactSupport
      hfc.mul_left
  refine ⟨hD,hA,hU,?_⟩
  have hIBP := weighted_adjoint_pair W hW hZ i (hq.mul hf) contDiff_const hfc.mul_left
    (g:=fun _ : V I => (1:ℝ))
  have hEq : ∀ x, adjoint W i (fun x => q x*f x) x =
      adjoint J i q x*f x - q x*partialD i K x*f x - q x*partialD i f x := by
    intro x
    have hjk : partialD i W x = partialD i J x - partialD i K x := by
      unfold W partialD
      rw [fderiv_sub (hJ.differentiable (by decide) x) (hK.differentiable (by decide) x)]
      rfl
    have hqf := partial_mul (hq.differentiable (by decide) x) (hf.differentiable (by decide) x) i
    simp only [adjoint,hjk,hqf]
    ring
  have hc (x : V I) : partialD i (fun _ : V I => (1:ℝ)) x = 0 := by unfold partialD; simp
  simp only [mul_one,hc,mul_zero,integral_zero,hEq] at hIBP
  change (∫ x, adjoint J i q x * f x - q x * partialD i K x * f x - q x * partialD i f x ∂ν) = 0 at hIBP
  have hS := integral_sub (hA.sub hU) hD
  change (∫ x, adjoint J i q x*f x-q x*partialD i K x*f x-q x*partialD i f x ∂ν) =
    (∫ x, adjoint J i q x*f x-q x*partialD i K x*f x ∂ν)-(∫ x, q x*partialD i f x ∂ν) at hS
  rw [hS,integral_sub hA hU] at hIBP
  linarith

set_option maxHeartbeats 240000 in
theorem tilted_position_matrix {A : Type*} [Fintype A] (J K : V I → ℝ)
    (hJ : ContDiff ℝ 1 J) (hK : ContDiff ℝ 1 K)
    (hZ : Integrable (fun x => exp (-(J x-K x))) (volume : Measure (V I)))
    (R : A → I → V I → ℝ) (f : A → V I → ℝ)
    (hR : ∀ a i, ContDiff ℝ 1 (R a i)) (hf : ∀ a, ContDiff ℝ 1 (f a))
    (hfc : ∀ a, HasCompactSupport (f a)) :
    let ν := gibbs (J-K)
    (∫ x, ∑ a, ∑ i, R a i x*partialD i (f a) x ∂ν) =
      (∫ x, ∑ a, ∑ i, adjoint J i (R a i) x * f a x ∂ν) -
        (∫ x, ∑ a, ∑ i, R a i x*partialD i K x*f a x ∂ν) := by
  let ν := gibbs (J-K)
  let U := fun a i x => R a i x*partialD i (f a) x
  let A₁ := fun a i x => adjoint J i (R a i) x*f a x
  let T := fun a i x => R a i x*partialD i K x*f a x
  have hL (a : A) (i : I) := tilted_position_column J K hJ hK hZ (hR a i) (hf a) (hfc a) i
  have hSum (v : A → I → V I → ℝ) (hv : ∀ a i, Integrable (v a i) ν) :
      (∫ x, ∑ a, ∑ i, v a i x ∂ν) = ∑ a, ∑ i, ∫ x, v a i x ∂ν := by
    rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun i _ => hv a i))]
    apply sum_congr rfl
    intro a _
    exact integral_finsetSum _ (fun i _ => hv a i)
  change (∫ x, ∑ a, ∑ i, U a i x ∂ν) =
    (∫ x, ∑ a, ∑ i, A₁ a i x ∂ν)-(∫ x, ∑ a, ∑ i, T a i x ∂ν)
  rw [hSum U (fun a i => (hL a i).1), hSum A₁ (fun a i => (hL a i).2.1),
    hSum T (fun a i => (hL a i).2.2.1),←sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  rw [←sum_sub_distrib]
  exact sum_congr rfl fun i _ => (hL a i).2.2.2

end
end ColdStartV13.VisitPositionTiltIdentity

open ColdStartV13.VisitPositionTiltIdentity
#print axioms tilted_position_column
#print axioms tilted_position_matrix
