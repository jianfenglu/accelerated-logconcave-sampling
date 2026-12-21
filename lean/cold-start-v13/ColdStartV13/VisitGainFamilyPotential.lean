import ColdStartV13.VisitGainFamilyObservation
import ColdStartV13.HeatShortTimeDrops

/-! True Gaussian observation density, differentiability and curvature
comparison for an arbitrary admissible relative gain. No latent prior
moments or abstract candidate potential are assumed. -/
namespace ColdStartV13.VisitGainFamilyPotential
open MeasureTheory ProbabilityTheory Real InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGainFamilyObservation ColdStartV13.HeatShortTimeDrops ColdStartV13.HeatTail
open ColdStartV13.GaussianConvolution ColdStartV13.GaussianGibbsIBP
open scoped RealInnerProductSpace ContDiff
noncomputable section
variable {I : Type*} [Fintype I]
local notation "Γ" => (stdGaussian (V I))

def gainPrior (μ : Measure (V I)) (a : ℝ) : Measure (V I) :=
  μ.map (fun y => a • y)

def gainPotential (μ : Measure (V I)) (a : ℝ) : V I → ℝ :=
  smoothedPotential (gainPrior μ a) √(1-a^2)

instance (μ : Measure (V I)) [IsProbabilityMeasure μ] (a : ℝ) : IsProbabilityMeasure (gainPrior μ a) := by
  unfold gainPrior
  exact (Measure.isProbabilityMeasure_map_iff
    (show AEMeasurable (fun x : V I => a • x) μ from by fun_prop)).mpr inferInstance

theorem gainLaw_eq_heatLaw (μ : Measure (V I)) [IsProbabilityMeasure μ] (a : ℝ) :
    gainLaw μ a = heatLaw (gainPrior μ a) (1-a^2) := by
  have hMe : Measurable (fun x : V I => a • x) := by fun_prop
  have hN : Measurable (fun z : V I × V I => z.1+√(1-a^2) • z.2) := by fun_prop
  unfold gainLaw heatLaw gainPrior
  let O := fun z : V I × V I => z.1+√(1-a^2) • z.2
  change _ = ((μ.map _).prod Γ).map O
  symm
  calc
    _ = ((μ.map (fun x : V I => a • x)).prod ((Γ).map id)).map O := by rw [Measure.map_id]
    _ = _ := by rw [Measure.map_prod_map _ _ hMe measurable_id,
      Measure.map_map hN (hMe.prodMap measurable_id)]; rfl

theorem gainPotential_eq_gibbs (μ : Measure (V I)) [IsProbabilityMeasure μ] {a : ℝ}
    (h : 0 < 1-a^2) :
    Integrable (fun x => exp (-gainPotential μ a x)) (volume : Measure (V I)) ∧
      gainLaw μ a = gibbs (gainPotential μ a) := by
  rw [gainLaw_eq_heatLaw]
  exact heatLaw_eq_gibbs_smoothed (gainPrior μ a) h

theorem gainPotential_contDiff (μ : Measure (V I)) [IsProbabilityMeasure μ] {a : ℝ}
    (h : 0 < 1-a^2) : ContDiff ℝ 2 (gainPotential μ a) :=
  smoothedPotential_contDiff (gainPrior μ a) (sqrt_pos.mpr h)

theorem gainPotential_hessian_upper (μ : Measure (V I)) [IsProbabilityMeasure μ] {a : ℝ}
    (h : 0 < 1-a^2) (x z : V I) :
    fderiv ℝ (fderiv ℝ (gainPotential μ a)) x z z ≤ (1-a^2)⁻¹*‖z‖^2 := by
  let u := 1-a^2
  have he := posterior_hessian_eq (gainPrior μ a) (sqrt_pos.mpr h) x z z
  change fderiv ℝ (fderiv ℝ (gainPotential μ a)) x z z =
    (√u^2)⁻¹ * ⟪z,z⟫ - (√u^4)⁻¹*covarianceBilin (posterior (gainPrior μ a) √u x) z z at he
  rw [Real.sq_sqrt h.le,real_inner_self_eq_norm_sq] at he
  exact he.trans_le (sub_le_self _ (mul_nonneg (by positivity) (covarianceBilin_self_nonneg z)))

theorem gainPotential_relative_lower (μ : Measure (V I)) [IsProbabilityMeasure μ] {a M : ℝ}
    (h : 0 < 1-a^2) (hM : (1-a^2)⁻¹ ≤ 1+M) (x z : V I) :
    -M*‖z‖^2 ≤ ‖z‖^2 - fderiv ℝ (fderiv ℝ (gainPotential μ a)) x z z := by
  have hU := (gainPotential_hessian_upper μ h x z).trans (mul_le_mul_of_nonneg_right hM (sq_nonneg _))
  linarith

end
end ColdStartV13.VisitGainFamilyPotential

open ColdStartV13.VisitGainFamilyPotential
#print axioms gainPotential_eq_gibbs
#print axioms gainPotential_relative_lower
