import ColdStartV13.VisitRetainedPositionScore
import ColdStartV13.OUGradientBudget
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! L² contraction of the true retained position score under the actual
Gaussian perspective read. There is no OU damping coefficient on the
position coordinate. -/
namespace ColdStartV13.VisitActualPositionFibreBudget
open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open ColdStartV13.VisitRetainedPositionScore ColdStartV13.OUGradientBudget
open ColdStartV13.OUIntegratedMark ColdStartV13.HeatMarkCoupling
open scoped ENNReal Gradient MeasureTheory ProbabilityTheory
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem actual_ou_mark_fibre_l2
    (ν : Measure E) [IsProbabilityMeasure ν] {f : E→F}
    (hF : StronglyMeasurable f) (hLp : MemLp f 2 ν)
    {t : ℝ} (ht : 0<t) :
    (∫ z : (E×E)×E, ‖ouMark ν f t (ouObserved t z)‖^2 ∂coupledLaw ν) ≤
      ∫ z : (E×E)×E, ‖f (priorPoint z)‖^2 ∂coupledLaw ν := by
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  let μ := coupledLaw ν
  have hM : MemLp (fun z : (E×E)×E => f (priorPoint z)) 2 μ := by
    change MemLp (fun z : (E×E)×E => f z.1.1) 2 ((ν.prod (stdGaussian E)).prod (stdGaussian E))
    exact (hLp.comp_fst (stdGaussian E)).comp_fst (stdGaussian E)
  have hI : Integrable (fun z : (E×E)×E => ‖f (priorPoint z)‖^(2:ℝ)) μ := by
    simp_rw [Real.rpow_two]
    exact hM.integrable_norm_pow (p:=2) (by norm_num)
  let m := (inferInstance : MeasurableSpace E).comap (ouObserved (E:=E) t)
  have hCE := ouMark_eq_condExp hF (hLp.integrable (by norm_num)) ht
  have hB := integral_norm_condExp_rpow_le (m:=m) (μ:=μ) (p:=2) (by norm_num) hI
  simp_rw [Real.rpow_two] at hB
  have hEq : (∫ z, ‖μ[(fun z => f (priorPoint z)) | m] z‖^2 ∂μ) =
      ∫ z, ‖ouMark ν f t (ouObserved t z)‖^2 ∂μ :=
    integral_congr_ae (hCE.mono (fun _ h => congrArg (fun y : F => ‖y‖^2) h))
  rw [hEq] at hB
  exact hB

theorem actual_position_fibre_l2 (γ : Measure E) [IsProbabilityMeasure γ]
    (ℓ : F→E→ℝ) (x : F) {t : ℝ} (ht : 0<t)
    (hℓ : ∀ᵐ o ∂γ, Differentiable ℝ (fun x' => ℓ x' o))
    (hUpper : Integrable (fun o => Real.exp (ℓ x o)) γ)
    (hEnv : ∀ y, derivativeEnvelope γ ℓ t y x)
    (hF : StronglyMeasurable (upperPositionScore ℓ x))
    (hLp : MemLp (upperPositionScore ℓ x) 2 (γ.tilted (ℓ x))) :
    let ν := γ.tilted (ℓ x)
    (∫ z : (E×E)×E, ‖gradient (lowerLog γ ℓ t (ouObserved t z)) x‖^2 ∂coupledLaw ν) ≤
      ∫ z : (E×E)×E, ‖upperPositionScore ℓ x (priorPoint z)‖^2 ∂coupledLaw ν := by
  intro ν
  let : IsProbabilityMeasure ν := isProbabilityMeasure_tilted hUpper
  have he (z : (E×E)×E) := position_score_mark_exact γ ℓ ht (ouObserved t z) x hℓ hUpper
    (hEnv (ouObserved t z))
  simp_rw [he]
  exact actual_ou_mark_fibre_l2 ν hF hLp ht

end
end ColdStartV13.VisitActualPositionFibreBudget
open ColdStartV13.VisitActualPositionFibreBudget
