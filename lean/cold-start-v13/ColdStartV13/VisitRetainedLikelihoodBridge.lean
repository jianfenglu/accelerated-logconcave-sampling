import ColdStartV13.VisitRetainedPositionScore
import ColdStartV13.VisitSpareMehlerProjection

/-! The retained upper relative log likelihood includes its position
marginal; the lower log is obtained by the true OU momentum step.
The observation normalizer removed is exactly the standard-normal one. -/
namespace ColdStartV13.VisitRetainedLikelihoodBridge
open MeasureTheory ProbabilityTheory Real Filter
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitRetainedPositionScore
open ColdStartV13.VisitSpareMehlerMark ColdStartV13.VisitSpareMehlerProjection
open ColdStartV13.VisitSpareMehlerDerivative (mehlerNormalizer)
open ColdStartV13.RetainedWarmLikelihood (ell ell_contDiff)
open ColdStartV13.OUIntegratedMark (clock)
open private clock_pos from ColdStartV13.OUIntegratedMark
noncomputable section

variable {I : Type*} [Fintype I]
local notation "X" => V I
local notation "Γ" => stdGaussian X

def relativeJointLog (κ : Kernel X X) (A : X → ℝ) (β : ℝ) (x o : X) : ℝ :=
  A x+ell (κ x) β o

def gaussianObservationOffset (t : ℝ) (o : X) : ℝ :=
  Real.log (∫ z, Real.exp (clockLogLikelihood t o z) ∂Γ)

theorem tied_likelihood_lower_log (κ : Kernel X X) [IsMarkovKernel κ] (A : X → ℝ)
    {t β : ℝ} (ht : 0<t) (hβ₀ : 0<β) (hβ : β^2<1) (x o : X) :
    lowerLog Γ (relativeJointLog κ A β) t o x - gaussianObservationOffset t o =
      relativeJointLog κ A (exp (-t)*β) x o := by
  let L := clockLogLikelihood t o
  let a := exp (-t)
  let σ := √(1-a^2)
  let μ := κ x
  let Z := ∫ z, exp (L z) ∂Γ
  have hL : Continuous L := by unfold L clockLogLikelihood; fun_prop
  have hZ₀ : Integrable (fun z => exp (L z)) Γ :=
    Integrable.of_bound (Real.continuous_exp.comp hL).stronglyMeasurable.aestronglyMeasurable 1
      (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (exp_nonneg _), exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (mul_nonneg (by norm_num) (clock_pos ht).le))
  have hZ : 0 < Z := integral_exp_pos hZ₀
  let Y := fun z : X => a • o + σ • z
  have hY : Measurable Y := by unfold Y; fun_prop
  have hLaw : (stdGaussian X).tilted L = (stdGaussian X).map Y := by
    have h := std_reference_ou_posterior ht o
    unfold GaussianConvolution.posterior at h
    rw [Real.sq_sqrt (clock_pos ht).le] at h
    exact h
  have hNum : (∫ z, exp (L z)*exp (ell μ β z) ∂Γ) =
      Z * (∫ w, exp (ell μ β (Y w)) ∂Γ) := by
    rw [← integral_map hY.aemeasurable (show AEStronglyMeasurable
      (fun z => exp (ell μ β z)) _ from (Real.continuous_exp.comp (ell_contDiff μ hβ).continuous).aestronglyMeasurable),
      ← hLaw,integral_tilted,←integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    change exp (L z)*exp (ell μ β z) = Z * (exp (L z)/Z*exp (ell μ β z))
    field_simp [hZ.ne']
  have hD : (∫ z, weightedLikelihood (relativeJointLog κ A β) t o x z ∂Γ) =
      exp (A x) * (Z*exp (ell μ (a*β) o)) := by
    rw [actual_lower_gain_likelihood μ (exp_pos _) (exp_lt_one_iff.mpr (neg_neg_of_pos ht)) hβ₀ hβ o]
    change _ = exp (A x)*(Z*∫ u, exp (ell μ β (Y u)) ∂Γ)
    rw [←hNum,←integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    change exp (A x+ell μ β z+L z) = exp (A x)*(exp (L z)*exp (ell μ β z))
    rw [Real.exp_add,Real.exp_add]
    ring
  change Real.log (∫ z, weightedLikelihood (relativeJointLog κ A β) t o x z ∂Γ) -
    Real.log Z = A x + ell μ (a*β) o
  rw [hD,Real.log_mul (exp_pos _).ne' (mul_pos hZ (exp_pos _)).ne',
    Real.log_mul hZ.ne' (exp_pos _).ne',Real.log_exp,Real.log_exp]
  ring

end
end ColdStartV13.VisitRetainedLikelihoodBridge
