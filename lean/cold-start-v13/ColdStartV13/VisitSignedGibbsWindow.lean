import ColdStartV13.VisitProjectedSignAssembly

/-! Actual joint Gibbs law supplies the signed local relation; the
selected precision window does not assume this integration-by-parts
identity independently. -/
namespace ColdStartV13.VisitSignedGibbsWindow
open MeasureTheory ProbabilityTheory Real Filter MeasureTheory.Measure
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.WeightedRowBochner (adjoint)
open ColdStartV13.VisitOUPositionAdjoint ColdStartV13.VisitRetainedOUProjection
open ColdStartV13.VisitProjectedSignAssembly
open scoped ENNReal ContDiff
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Γ" => (stdGaussian (V I))
local notation "S" => (V I×V I)
local notation "Ω" => S×V I

theorem signed_window_from_normalized_joint_density {ρ : Measure ℝ} [SFinite ρ]
    (μ : Measure S) [IsProbabilityMeasure μ] (t χ : ℝ → ℝ)
    (J : V I → ℝ) (K : ℝ → S → ℝ) (i : I) (f : S → ℝ) (f₀ : ℝ → S → ℝ)
    (R : V I → ℝ → V I → ℝ)
    (hJ : ContDiff ℝ 1 J)
    (hLocalData : ∀ᵐ p ∂ρ,
      retainedLower μ (t p) = ((volume : Measure (V I)).prod Γ).tilted (jointLog J K p) ∧
      (∀ y, ContDiff ℝ 1 (fun x => K p (x,y))) ∧
      (∀ y, ContDiff ℝ 1 (fun x => R x p y)) ∧
      (∀ y, ContDiff ℝ 1 (fun x => f₀ p (x,y))) ∧
      (∀ y, HasCompactSupport (fun x => f₀ p (x,y))) ∧
      Integrable (fun z => exp (jointLog J K p z)) ((volume : Measure (V I)).prod Γ) ∧
      Integrable (fun z => exp (jointLog J K p z)*readTerm i R f₀ p z)
        ((volume : Measure (V I)).prod Γ) ∧
      Integrable (fun z => exp (jointLog J K p z)*adjointTerm J i R f₀ p z)
        ((volume : Measure (V I)).prod Γ) ∧
      Integrable (fun z => exp (jointLog J K p z)*correctionTerm i K R f₀ p z)
        ((volume : Measure (V I)).prod Γ))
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
  apply projected_sign_window μ t χ J K i f f₀ R _ hR hF hProj hScore hProd hData hAd hCo
  filter_upwards [hLocalData] with p hp
  obtain ⟨hLaw,hK,hRd,hFd,hFc,hZ,hRead,hAdj,hCorr⟩ := hp
  simp only [hLaw]
  exact joint_position_column J K hJ hK i R f₀ hRd hFd hFc hZ hRead hAdj hCorr

end
end ColdStartV13.VisitSignedGibbsWindow

open ColdStartV13.VisitSignedGibbsWindow
#print axioms signed_window_from_normalized_joint_density
