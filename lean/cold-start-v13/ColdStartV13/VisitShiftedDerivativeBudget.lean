import ColdStartV13.VisitMomentumClock
import ColdStartV13.VisitOUDerivativeBudget

/-! Sharp shift factor in the manuscript's Appendix B derivative transfer. -/
namespace ColdStartV13.VisitShiftedDerivativeBudget
open MeasureTheory ProbabilityTheory Real Set
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGaussianBesselDerivative (axis)
open ColdStartV13.OUGradientBudget (observedPair)
open ColdStartV13.VisitOUDerivativeBudget
open ColdStartV13.VisitMomentumClock ColdStartV13.VisitPrecisionGap
open scoped ENNReal ContDiff
noncomputable section

theorem shifted_ou_time_and_noise {c p v a : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128)
    (ha : 10 ≤ a) (hp : p ∈ Icc a (a+1)) (hv : v ∈ Icc (a+2) (a+3)) :
    let t := ouPrecisionClock c v p
    0 < t ∧ (√(1-exp (-2*t)))⁻¹^2 ≤ 4*v^2 := by
  let t := ouPrecisionClock c v p
  have hpv : p ≤ v := by linarith [hp.2,hv.1]
  have hv0 : 0 ≤ v := by linarith [hv.1]
  have hv' : a+1 < v := by linarith [hv.1]
  have ht : 0 < t :=
    clock_image_positive hc₀ hc₁ ha (by linarith) hv' ⟨p,hp,rfl⟩
  have hExp : exp (-2*t) = (relativeGain c p v)^2 := by
    rw [show (-2:ℝ)*t = -t + -t by ring,exp_add,
      show exp (-t) = relativeGain c p v from clock_gain_matches hc₀ hc₁ (ha.trans hp.1) hpv, pow_two]
  refine ⟨ht,?_⟩
  rw [hExp]
  have hB := shifted_block_noise_norm hc₀ hc₁ ha hp hv
  calc
    _ ≤ (2*v)^2 := by gcongr
    _ = _ := by ring

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
local notation "Γ" => (stdGaussian (V I))

theorem actual_shifted_derivative_budget (ν : Measure (V I)) [IsProbabilityMeasure ν]
    {c p v a : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128)
    (ha : 10 ≤ a) (hp : p ∈ Icc a (a+1)) (hv : v ∈ Icc (a+2) (a+3))
    (g : A → V I → ℝ) (hG : ∀ i, ContDiff ℝ 1 (g i))
    (hNorm : ∀ i, MemLp (g i) 2 ((ν.prod Γ).map (observedPair (ouPrecisionClock c v p))))
    (hD : ∀ j i, Integrable (fun z : V I×V I =>
      fderiv ℝ (g j) (observedPair (ouPrecisionClock c v p) z) (axis i)) (ν.prod Γ)) :
    let t := ouPrecisionClock c v p
    let νlow := (ν.prod Γ).map (observedPair t)
    (∫ x, ∑ j, ∑ i, (∫ z, fderiv ℝ (g j) (observedPair t (x,z)) (axis i) ∂Γ)^2 ∂ν) ≤
      (4*v^2)*(∫ o, ∑ j, (g j o)^2 ∂νlow) := by
  obtain ⟨ht,hC⟩ := shifted_ou_time_and_noise hc₀ hc₁ ha hp hv
  exact (actual_ou_derivative_budget ν ht g hG hNorm hD).trans <|
    mul_le_mul_of_nonneg_right hC (integral_nonneg fun o =>
      Finset.sum_nonneg fun j _ => sq_nonneg (g j o))

end
end ColdStartV13.VisitShiftedDerivativeBudget

open ColdStartV13.VisitShiftedDerivativeBudget
#print axioms shifted_ou_time_and_noise
#print axioms actual_shifted_derivative_budget
