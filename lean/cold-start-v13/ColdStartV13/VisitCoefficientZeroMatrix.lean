import ColdStartV13.VisitCoefficientMaterialBill
open Set Finset MeasureTheory
namespace ColdStartV13.VisitCoefficientZeroMatrix
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientNativeTwoFields ColdStartV13.VisitCoefficientMaterialAdjoint
open ColdStartV13.VisitCoefficientScheduledMaterial ColdStartV13.VisitCoefficientLieDivergence
open ColdStartV13.VisitCoefficientFinitePricing ColdStartV13.VisitCoefficientActiveBudget
open scoped ENNReal
noncomputable section
variable {d m : ℕ} {I : Type} [Fintype I] [DecidableEq I]
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "W" => V I

theorem actual (μ : Measure X) (β : ℝ) (e h : Fin m→ℝ) (B : I→Y→ℝ) (T : Y→W) (P : Y→L[ℝ]W) (k : I) (y : Y) :
    material μ β e h B T P (fun _=>0) k y=VisitCoefficientScheduledMaterial.motion μ β e h B k y := by
  have h₀ : Nrow T P (fun _=>0) k=0 := by funext v;simp [Nrow]
  have h₁ : correctedRow μ β e h (0 : Y→Y)=0 := by funext v;simp [correctedRow]
  simp [material,h₀,h₁,rowAdjoint,ClockWeightedDivergence.divergence]

theorem priced (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hβ : β^2<1) (e h : Fin m→ℝ)
    (B : I→Y→ℝ) (hB : ∀k,ContDiff ℝ 1 (B k)) (T : Y→W) (P : Y→L[ℝ]W) (ρ : Measure Y) :
    let f := fun y=>∑ k,(VisitCoefficientScheduledMaterial.motion μ β e h B k y)^2
    Priced ρ (fun y=>∑ k,(material μ β e h B T P (fun _=>0) k y)^2) (∫⁻ y,ENNReal.ofReal (f y) ∂ρ) := by
  intro f
  simp only [actual]
  intro h₀
  have hn (y) : 0≤f y := sum_nonneg (fun _ _=>sq_nonneg _)
  have hi : Integrable f ρ := by
    refine ⟨(motion_meas μ hβ e h B hB).aestronglyMeasurable,?_⟩
    change (∫⁻ y,‖f y‖ₑ ∂ρ)<∞
    simpa only [Real.enorm_eq_ofReal (hn _)] using lt_top_iff_ne_top.mpr h₀
  exact ⟨hi,le_of_eq (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn))⟩
end
end ColdStartV13.VisitCoefficientZeroMatrix
#print axioms ColdStartV13.VisitCoefficientZeroMatrix.priced
