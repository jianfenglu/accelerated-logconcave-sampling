import ColdStartV13.VisitGaussianBesselDerivative
import ColdStartV13.VisitRetainedOUProjection
import ColdStartV13.VisitShiftedDerivativeBudget
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! Actual integrated Gaussian Bessel estimate after moving the
position derivative. The RHS is under the true OU lower marginal,
not a separate reference distribution. -/
namespace ColdStartV13.VisitRetainedDerivativeBudget
open Real MeasureTheory ProbabilityTheory Finset Filter
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.OUGradientBudget
open ColdStartV13.VisitRetainedOUProjection ColdStartV13.VisitShiftedDerivativeBudget
open ColdStartV13.VisitMomentumClock
open ColdStartV13.VisitGaussianBesselDerivative (axis lowerRow row_affine_gaussian_smoothing_bound)
open scoped ENNReal ContDiff
noncomputable section
variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
local notation "Γ" => (stdGaussian (V I))
local notation "S" => (V I×V I)
local notation "Ω" => S×V I

def readDerivative (g : A → S → ℝ) (a : A) (i : I) (q : S) :=
  fderiv ℝ (fun w => g a (q.1,w)) q.2 (axis i)

set_option maxHeartbeats 230000 in
theorem retained_ou_derivative_budget (ν : Measure S) [IsProbabilityMeasure ν]
    {t : ℝ} (ht : 0 < t) (g : A → S → ℝ) (hM : ∀ a, StronglyMeasurable (g a))
    (hG : ∀ a x, ContDiff ℝ 1 (fun o => g a (x,o)))
    (hNorm : ∀ a, MemLp (g a) 2 (retainedLower ν t))
    (hD : ∀ a i, Integrable (fun z : Ω => readDerivative g a i (retainedRead t z))
      (ν.prod Γ)) :
    let σ := √(1-exp (-2*t))
    let νlow := retainedLower ν t
    (∫ x, ∑ a, ∑ i, (∫ z, readDerivative g a i (retainedRead t (x,z)) ∂Γ)^2 ∂ν) ≤
      σ⁻¹^2*(∫ o, ∑ a, (g a o)^2 ∂νlow) := by
  let σ := √(1-exp (-2*t))
  let νlow := retainedLower ν t
  have hσ : 0 < σ := by
    apply sqrt_pos.mpr
    simpa only [sub_pos,exp_zero] using exp_lt_exp.mpr (show -2*t < 0 by linarith)
  have hObs : Measurable (retainedRead (I:=I) t) := retainedRead_fixed_measurable t
  have hPi (a : A) : MemLp (fun z : Ω => g a (retainedRead t z)) 2 (ν.prod Γ) :=
    (memLp_map_measure_iff (hM a).aestronglyMeasurable hObs.aemeasurable).mp (hNorm a)
  have hP (a : A) : Integrable (fun z : Ω => (g a (retainedRead t z))^2) (ν.prod Γ) :=
    (memLp_two_iff_integrable_sq (hPi a).aestronglyMeasurable).mp (hPi a)
  have hS : Integrable (fun z : Ω => ∑ a, (g a (retainedRead t z))^2) (ν.prod Γ) :=
    integrable_finsetSum _ fun a _ => hP a
  let U := fun x : S => ∑ a, ∑ i, (∫ z, readDerivative g a i (retainedRead t (x,z)) ∂Γ)^2
  let M := fun x : S => ∫ z, ∑ a, (g a (retainedRead t (x,z)))^2 ∂Γ
  have hUI : AEStronglyMeasurable U ν := by
    let D (a : A) (i : I) := fun x : S => ∫ z, readDerivative g a i (retainedRead t (x,z)) ∂Γ
    have hEq : U = ∑ a, ∑ i, (D a i)^2 := by
      funext x
      simp only [U,D,Finset.sum_apply,Pi.pow_apply]
    rw [hEq]
    exact Finset.aestronglyMeasurable_sum Finset.univ fun a _ =>
        Finset.aestronglyMeasurable_sum Finset.univ fun i _ =>
          (hD a i).integral_prod_left.aestronglyMeasurable.pow 2
  have hMI : Integrable M ν := hS.integral_prod_left
  have hPA : ∀ᵐ x ∂ν, ∀ a, Integrable (fun z => (g a (retainedRead t (x,z)))^2) Γ := by
    rw [ae_all_iff]
    exact fun a => (hP a).prod_right_ae
  have hDA : ∀ᵐ x ∂ν, ∀ a i, Integrable (fun z => readDerivative g a i (retainedRead t (x,z))) Γ := by
    simp only [ae_all_iff]
    exact fun a i => (hD a i).prod_right_ae
  have hBound : ∀ᵐ x ∂ν, U x ≤ σ⁻¹^2*M x := by
    filter_upwards [hPA,hDA] with x hx hy
    have hh (z : V I) : retainedRead t (x,z) = (x.1,lowerRow (exp (-t)) σ x.2 z) := by
      change (x.1,observedPair t (x.2,z)) = _
      rw [observedPair_eq_ou ht.le]
      rfl
    have hL (a : A) : MemLp (fun z => g a (retainedRead t (x,z))) 2 Γ :=
      (memLp_two_iff_integrable_sq ((hM a).measurable.comp
        (hObs.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable).mpr (hx a)
    simp_rw [hh] at hL hy
    have hX := row_affine_gaussian_smoothing_bound hσ x.2 (fun a z => g a (x.1,z))
      (fun a => (hG a x.1).differentiable (by decide)) hL hy
    simpa only [U,M,hh,readDerivative] using hX
  have hUI' : Integrable U ν :=
    (hMI.const_mul (σ⁻¹^2)).mono' hUI (hBound.mono fun x hx => by
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact hx)
  have hInt : (∫ x, M x ∂ν) = ∫ o, ∑ a, (g a o)^2 ∂νlow := by
    have hF : StronglyMeasurable (fun o => ∑ a, (g a o)^2) :=
      (Finset.measurable_sum _ fun a _ => (hM a).measurable.pow_const 2).stronglyMeasurable
    unfold M
    rw [←integral_prod _ hS]
    exact (integral_map hObs.aemeasurable hF.aestronglyMeasurable).symm
  calc
    _ ≤ ∫ x, σ⁻¹^2*M x ∂ν := integral_mono_ae hUI' (hMI.const_mul _) hBound
    _ = _ := by rw [integral_const_mul,hInt]


theorem retained_shifted_derivative_budget (ν : Measure S) [IsProbabilityMeasure ν]
    {c p v a : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128)
    (ha : 10 ≤ a) (hp : p ∈ Set.Icc a (a+1)) (hv : v ∈ Set.Icc (a+2) (a+3))
    (g : A → S → ℝ) (hM : ∀ j, StronglyMeasurable (g j))
    (hG : ∀ j x, ContDiff ℝ 1 (fun o => g j (x,o)))
    (hNorm : ∀ j, MemLp (g j) 2 (retainedLower ν (ouPrecisionClock c v p)))
    (hD : ∀ j i, Integrable (fun z : Ω =>
      readDerivative g j i (retainedRead (ouPrecisionClock c v p) z)) (ν.prod Γ)) :
    let t := ouPrecisionClock c v p
    let νlow := retainedLower ν t
    (∫ x, ∑ j, ∑ i, (∫ z, readDerivative g j i (retainedRead t (x,z)) ∂Γ)^2 ∂ν) ≤
      (4*v^2)*(∫ o, ∑ j, (g j o)^2 ∂νlow) := by
  obtain ⟨ht,hC⟩ := shifted_ou_time_and_noise hc₀ hc₁ ha hp hv
  exact (retained_ou_derivative_budget ν ht g hM hG hNorm hD).trans <|
    mul_le_mul_of_nonneg_right hC (integral_nonneg fun o =>
      Finset.sum_nonneg fun j _ => sq_nonneg (g j o))

end
end ColdStartV13.VisitRetainedDerivativeBudget

open ColdStartV13.VisitRetainedDerivativeBudget
#print axioms retained_ou_derivative_budget

#print axioms retained_shifted_derivative_budget
