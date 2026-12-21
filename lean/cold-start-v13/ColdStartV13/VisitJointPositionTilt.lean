import ColdStartV13.VisitPositionTiltIdentity
import ColdStartV13.VisitJointTiltFubini

/-! Move the position derivative under the genuine joint log-tilted
position/momentum law, retaining the term involving the real
position-relative score of that law. -/
namespace ColdStartV13.VisitJointPositionTilt
open Real MeasureTheory MeasureTheory.Measure Finset
open ColdStartV13.GaussianGibbsIBP (gibbs)
open ColdStartV13.GaussianSobolev (V partialD)
open ColdStartV13.WeightedRowBochner (adjoint)
open ColdStartV13.VisitPositionTiltIdentity ColdStartV13.VisitJointTiltFubini
open scoped ContDiff ENNReal

noncomputable section
variable {I A Y : Type*} [Fintype I] [DecidableEq I] [Fintype A] [MeasurableSpace Y]

def jointPositionLog (J : V I → ℝ) (K : V I → Y → ℝ) (z : V I×Y) :=
  -(J z.1-K z.1 z.2)

def jointPositionRead (R : A → I → V I → Y → ℝ) (f : A → V I → Y → ℝ) (z : V I×Y) :=
  ∑ a, ∑ i, R a i z.1 z.2*partialD i (fun x => f a x z.2) z.1

def jointPositionAdjoint (J : V I → ℝ) (R : A → I → V I → Y → ℝ) (f : A → V I → Y → ℝ) (z : V I×Y) :=
  ∑ a, ∑ i, adjoint J i (fun x => R a i x z.2) z.1 * f a z.1 z.2

def jointPositionScore (K : V I → Y → ℝ) (R : A → I → V I → Y → ℝ)
    (f : A → V I → Y → ℝ) (z : V I×Y) :=
  ∑ a, ∑ i, R a i z.1 z.2*partialD i (fun x => K x z.2) z.1*f a z.1 z.2

set_option maxHeartbeats 230000 in
theorem joint_position_adjoint (γ : Measure Y) [SFinite γ]
    (J : V I → ℝ) (K : V I → Y → ℝ) (hJ : ContDiff ℝ 1 J)
    (hK : ∀ y, ContDiff ℝ 1 (fun x => K x y))
    (R : A → I → V I → Y → ℝ) (f : A → V I → Y → ℝ)
    (hR : ∀ y a i, ContDiff ℝ 1 (fun x => R a i x y))
    (hf : ∀ y a, ContDiff ℝ 1 (fun x => f a x y))
    (hfc : ∀ y a, HasCompactSupport (fun x => f a x y))
    (hZ : Integrable (fun z => exp (jointPositionLog J K z)) ((volume : Measure (V I)).prod γ))
    (hRd : Integrable (fun z => exp (jointPositionLog J K z)*jointPositionRead R f z)
      ((volume : Measure (V I)).prod γ))
    (hA : Integrable (fun z => exp (jointPositionLog J K z)*jointPositionAdjoint J R f z)
      ((volume : Measure (V I)).prod γ))
    (hS : Integrable (fun z => exp (jointPositionLog J K z)*jointPositionScore K R f z)
      ((volume : Measure (V I)).prod γ)) :
    let ν := ((volume : Measure (V I)).prod γ).tilted (jointPositionLog J K)
    (∫ z, jointPositionRead R f z ∂ν) =
      (∫ z, jointPositionAdjoint J R f z ∂ν)-(∫ z, jointPositionScore K R f z ∂ν) := by
  let μ : Measure (V I) := volume
  let U := jointPositionLog J K
  have hL := joint_tilt_fubini μ γ U (jointPositionRead R f) hZ hRd
  have hR₁ := joint_tilt_fubini μ γ U (jointPositionAdjoint J R f) hZ hA
  have hR₂ := joint_tilt_fubini μ γ U (jointPositionScore K R f) hZ hS
  change (∫ z, jointPositionRead R f z ∂(μ.prod γ).tilted U) =
    (∫ z, jointPositionAdjoint J R f z ∂(μ.prod γ).tilted U) -
      (∫ z, jointPositionScore K R f z ∂(μ.prod γ).tilted U)
  rw [hL.2,hR₁.2,hR₂.2,←integral_sub hR₁.1 hR₂.1]
  apply integral_congr_ae
  filter_upwards [hZ.prod_left_ae] with y hy
  let Z := (∫ z, exp (U z) ∂μ.prod γ)
  let w := (∫ x, exp (U (x,y)) ∂μ)/Z
  let W₀ := (fun x : V I => K x y)
  let ν := gibbs (J-W₀)
  change w*(∫ x, jointPositionRead R f (x,y) ∂ν) =
    w*(∫ x, jointPositionAdjoint J R f (x,y) ∂ν) -
      w*(∫ x, jointPositionScore K R f (x,y) ∂ν)
  rw [←mul_sub]
  exact congrArg (fun r : ℝ => w*r) (tilted_position_matrix J W₀ hJ (hK y) hy
    (fun a i x => R a i x y) (fun a x => f a x y) (hR y) (hf y) (hfc y))

end
end ColdStartV13.VisitJointPositionTilt

open ColdStartV13.VisitJointPositionTilt
#print axioms joint_position_adjoint
