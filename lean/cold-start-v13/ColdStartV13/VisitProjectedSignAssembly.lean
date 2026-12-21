import ColdStartV13.VisitJointPositionTilt
import ColdStartV13.VisitRetainedOUAdjoint

/-! Full scalar signed-window position IBP/OU transfer. This is the
source identity for one coordinate summand, with the actual normalized
joint lower log density and projected mark as explicit hypotheses. -/
namespace ColdStartV13.VisitProjectedSignAssembly
open MeasureTheory ProbabilityTheory Real Filter MeasureTheory.Measure
open ColdStartV13.GaussianSobolev (V partialD)
open ColdStartV13.GaussianGibbsIBP (gibbs)
open ColdStartV13.WeightedRowBochner (adjoint)
open ColdStartV13.VisitPositionTiltIdentity ColdStartV13.VisitJointTiltFubini
open ColdStartV13.VisitOUPositionAdjoint ColdStartV13.VisitRetainedOUProjection
open ColdStartV13.VisitRetainedOUAdjoint
open scoped ENNReal ContDiff
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Γ" => (stdGaussian (V I))
local notation "S" => (V I×V I)
local notation "Ω" => S×V I

def jointLog (J : V I → ℝ) (K : ℝ → S → ℝ) (p : ℝ) (z : S) := -(J z.1-K p z)
def markDerivative (i : I) (f₀ : ℝ → S → ℝ) (p : ℝ) (z : S) :=
  partialD i (fun x => f₀ p (x,z.2)) z.1
def tiltDerivative (i : I) (K : ℝ → S → ℝ) (p : ℝ) (z : S) :=
  partialD i (fun x => K p (x,z.2)) z.1
def readTerm (i : I) (R : V I → ℝ → V I → ℝ) (f₀ : ℝ → S → ℝ) (p : ℝ) (z : S) :=
  R z.1 p z.2 * markDerivative i f₀ p z
def adjointTerm (J : V I → ℝ) (i : I) (R : V I → ℝ → V I → ℝ) (f₀ : ℝ → S → ℝ) (p : ℝ) (z : S) :=
  f₀ p z * referencePositionScore J i R z.1 p z.2
def correctionTerm (i : I) (K : ℝ → S → ℝ) (R : V I → ℝ → V I → ℝ) (f₀ : ℝ → S → ℝ)
    (p : ℝ) (z : S) :=
  R z.1 p z.2 * tiltDerivative i K p z * f₀ p z

set_option maxHeartbeats 210000 in
theorem joint_position_column (J : V I → ℝ) (K : ℝ → S → ℝ) {p : ℝ} (hJ : ContDiff ℝ 1 J)
    (hK : ∀ y, ContDiff ℝ 1 (fun x => K p (x,y))) (i : I)
    (R : V I → ℝ → V I → ℝ) (f₀ : ℝ → S → ℝ)
    (hR : ∀ y, ContDiff ℝ 1 (fun x => R x p y)) (hf : ∀ y, ContDiff ℝ 1 (fun x => f₀ p (x,y)))
    (hfc : ∀ y, HasCompactSupport (fun x => f₀ p (x,y)))
    (hZ : Integrable (fun z => exp (jointLog J K p z)) ((volume : Measure (V I)).prod Γ))
    (hRead : Integrable (fun z => exp (jointLog J K p z) * readTerm i R f₀ p z)
      ((volume : Measure (V I)).prod Γ))
    (hAdj : Integrable (fun z => exp (jointLog J K p z) * adjointTerm J i R f₀ p z)
      ((volume : Measure (V I)).prod Γ))
    (hScore : Integrable (fun z => exp (jointLog J K p z) * correctionTerm i K R f₀ p z)
      ((volume : Measure (V I)).prod Γ)) :
    let ν := ((volume : Measure (V I)).prod Γ).tilted (jointLog J K p)
    (∫ z, readTerm i R f₀ p z ∂ν) = (∫ z, adjointTerm J i R f₀ p z ∂ν) -
      ∫ z, correctionTerm i K R f₀ p z ∂ν := by
  let μ : Measure (V I) := volume
  let U := jointLog J K p
  have hL := joint_tilt_fubini μ Γ U (readTerm i R f₀ p) hZ hRead
  have hR₁ := joint_tilt_fubini μ Γ U (adjointTerm J i R f₀ p) hZ hAdj
  have hR₂ := joint_tilt_fubini μ Γ U (correctionTerm i K R f₀ p) hZ hScore
  change (∫ z, readTerm i R f₀ p z ∂(μ.prod Γ).tilted U) =
    (∫ z, adjointTerm J i R f₀ p z ∂(μ.prod Γ).tilted U) -
      (∫ z, correctionTerm i K R f₀ p z ∂(μ.prod Γ).tilted U)
  rw [hL.2,hR₁.2,hR₂.2,←integral_sub hR₁.1 hR₂.1]
  apply integral_congr_ae
  filter_upwards [hZ.prod_left_ae] with y hy
  let w := (∫ x, exp (U (x,y)) ∂μ)/(∫ z, exp (U z) ∂μ.prod Γ)
  let K' := fun x => K p (x,y)
  let ν := gibbs (J-K')
  change w*(∫ x, R x p y*markDerivative i f₀ p (x,y) ∂ν) =
    w*(∫ x, f₀ p (x,y)*adjoint J i (fun z => R z p y) x ∂ν) -
      w*(∫ x, R x p y*tiltDerivative i K p (x,y)*f₀ p (x,y) ∂ν)
  rw [←mul_sub]
  have he := (tilted_position_column J K' hJ (hK y) hy (hR y) (hf y) (hfc y) i).2.2.2
  apply congrArg (fun z : ℝ => w*z)
  have hComm : (∫ x, f₀ p (x,y)*adjoint J i (fun z => R z p y) x ∂ν) =
      ∫ x, adjoint J i (fun z => R z p y) x*f₀ p (x,y) ∂ν :=
    integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  rw [hComm]
  exact he

theorem projected_sign_window {ρ : Measure ℝ} [SFinite ρ]
    (μ : Measure S) [IsProbabilityMeasure μ] (t χ : ℝ → ℝ)
    (J : V I → ℝ) (K : ℝ → S → ℝ) (i : I) (f : S → ℝ) (f₀ : ℝ → S → ℝ)
    (R : V I → ℝ → V I → ℝ)
    (hLocal : ∀ᵐ p ∂ρ,
      (∫ z, readTerm i R f₀ p z ∂retainedLower μ (t p)) =
       (∫ z, adjointTerm J i R f₀ p z ∂retainedLower μ (t p)) -
       ∫ z, correctionTerm i K R f₀ p z ∂retainedLower μ (t p))
    (hR : ∀ p o, Differentiable ℝ (fun z => R z p o)) (hF : MemLp f 2 μ)
    (hProj : ∀ᵐ p ∂ρ, StronglyMeasurable (f₀ p) ∧
      ((μ.prod Γ)[fun z : Ω => f z.1 |
        (inferInstance : MeasurableSpace S).comap (retainedRead (t p))] =ᵐ[μ.prod Γ]
        fun z : Ω => f₀ p (retainedRead (t p) z)))
    (hScore : ∀ᵐ p ∂ρ, StronglyMeasurable (fun y : S => referencePositionScore J i R y.1 p y.2) ∧
      MemLp (fun y : S => referencePositionScore J i R y.1 p y.2) 2 (retainedLower μ (t p)))
    (hProd : Integrable (fun q : ℝ×Ω => f q.2.1*(χ q.1*referencePositionScore J i R
      q.2.1.1 q.1 (retainedRead (t q.1) q.2).2)) (ρ.prod (μ.prod Γ)))
    (hData : ∀ᵐ y : S ∂μ, derivativeEnvelope (ρ.prod Γ) (projectedPositionRows χ t R y.2) y.1)
    (hAd : Integrable (fun p => χ p*(∫ z, adjointTerm J i R f₀ p z ∂retainedLower μ (t p))) ρ)
    (hCo : Integrable (fun p => χ p*(∫ z, correctionTerm i K R f₀ p z ∂retainedLower μ (t p))) ρ) :
    (∫ p, χ p*(∫ z, readTerm i R f₀ p z ∂retainedLower μ (t p)) ∂ρ) =
      (∫ y : S, f y*adjoint J i (fun x' => ∫ w : ℝ×V I,
        projectedPositionRows χ t R y.2 x' w ∂ρ.prod Γ) y.1 ∂μ) -
      ∫ p, χ p*(∫ z, correctionTerm i K R f₀ p z ∂retainedLower μ (t p)) ∂ρ := by
  have hEq : (fun p => χ p*(∫ z, readTerm i R f₀ p z ∂retainedLower μ (t p))) =ᵐ[ρ]
      fun p => χ p*(∫ z, adjointTerm J i R f₀ p z ∂retainedLower μ (t p)) -
            χ p*(∫ z, correctionTerm i K R f₀ p z ∂retainedLower μ (t p)) := by
    filter_upwards [hLocal] with p hp
    rw [hp,mul_sub]
  rw [integral_congr_ae hEq,integral_sub hAd hCo]
  congr 1
  exact retained_selected_position_adjoint ρ μ t χ J i f f₀ R hR hF hProj hScore hProd hData

end
end ColdStartV13.VisitProjectedSignAssembly

open ColdStartV13.VisitProjectedSignAssembly
#print axioms joint_position_column
#print axioms projected_sign_window
