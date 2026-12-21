import ColdStartV13.VisitGaussianBesselDerivative
import ColdStartV13.OUGradientBudget
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! Actual integrated Gaussian Bessel estimate after moving the
position derivative. The RHS is under the true OU lower marginal,
not a separate reference distribution. -/
namespace ColdStartV13.VisitOUDerivativeBudget
open Real MeasureTheory ProbabilityTheory Finset Filter
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.OUGradientBudget
open ColdStartV13.VisitGaussianBesselDerivative (axis lowerRow row_affine_gaussian_smoothing_bound)
open scoped ENNReal ContDiff
noncomputable section
variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
local notation "Γ" => (stdGaussian (V I))

set_option maxHeartbeats 230000 in
theorem actual_ou_derivative_budget (ν : Measure (V I)) [IsProbabilityMeasure ν]
    {t : ℝ} (ht : 0 < t) (g : A → V I → ℝ) (hG : ∀ a, ContDiff ℝ 1 (g a))
    (hNorm : ∀ a, MemLp (g a) 2 ((ν.prod Γ).map (observedPair t)))
    (hD : ∀ a i, Integrable (fun z : V I×V I => fderiv ℝ (g a) (observedPair t z) (axis i))
      (ν.prod Γ)) :
    let σ := √(1-exp (-2*t))
    let νlow := (ν.prod Γ).map (observedPair t)
    (∫ x, ∑ a, ∑ i, (∫ z, fderiv ℝ (g a) (observedPair t (x,z)) (axis i) ∂Γ)^2 ∂ν) ≤
      σ⁻¹^2*(∫ o, ∑ a, (g a o)^2 ∂νlow) := by
  let σ := √(1-exp (-2*t))
  let νlow := (ν.prod Γ).map (observedPair t)
  have hσ : 0 < σ := by
    apply sqrt_pos.mpr
    simpa only [sub_pos,exp_zero] using exp_lt_exp.mpr (show -2*t < 0 by linarith)
  have hObs : Measurable (observedPair (E:=V I) t) := by unfold observedPair; fun_prop
  have hPi (a : A) : MemLp (fun z : V I×V I => g a (observedPair t z)) 2 (ν.prod Γ) :=
    (memLp_map_measure_iff (hG a).continuous.aestronglyMeasurable hObs.aemeasurable).mp (hNorm a)
  have hP (a : A) : Integrable (fun z : V I×V I => (g a (observedPair t z))^2) (ν.prod Γ) :=
    (memLp_two_iff_integrable_sq (hPi a).aestronglyMeasurable).mp (hPi a)
  have hS : Integrable (fun z : V I×V I => ∑ a, (g a (observedPair t z))^2) (ν.prod Γ) :=
    integrable_finsetSum _ fun a _ => hP a
  let U := fun x : V I => ∑ a, ∑ i, (∫ z, fderiv ℝ (g a) (observedPair t (x,z)) (axis i) ∂Γ)^2
  let M := fun x : V I => ∫ z, ∑ a, (g a (observedPair t (x,z)))^2 ∂Γ
  have hUI : AEStronglyMeasurable U ν := by
    let D (a : A) (i : I) := fun x : V I => ∫ z, fderiv ℝ (g a) (observedPair t (x,z)) (axis i) ∂Γ
    have hEq : U = ∑ a, ∑ i, (D a i)^2 := by
      funext x
      simp only [U,D,Finset.sum_apply,Pi.pow_apply]
    rw [hEq]
    exact Finset.aestronglyMeasurable_sum Finset.univ fun a _ =>
        Finset.aestronglyMeasurable_sum Finset.univ fun i _ =>
          (hD a i).integral_prod_left.aestronglyMeasurable.pow 2
  have hMI : Integrable M ν := hS.integral_prod_left
  have hPA : ∀ᵐ x ∂ν, ∀ a, Integrable (fun z => (g a (observedPair t (x,z)))^2) Γ := by
    rw [ae_all_iff]
    exact fun a => (hP a).prod_right_ae
  have hDA : ∀ᵐ x ∂ν, ∀ a i, Integrable (fun z => fderiv ℝ (g a) (observedPair t (x,z)) (axis i)) Γ := by
    simp only [ae_all_iff]
    exact fun a i => (hD a i).prod_right_ae
  have hBound : ∀ᵐ x ∂ν, U x ≤ σ⁻¹^2*M x := by
    filter_upwards [hPA,hDA] with x hx hy
    have hh (z : V I) : observedPair t (x,z) = lowerRow (exp (-t)) σ x z :=
      observedPair_eq_ou ht.le (x,z)
    have hL (a : A) : MemLp (fun z => g a (observedPair t (x,z))) 2 Γ :=
      (memLp_two_iff_integrable_sq ((hG a).continuous.measurable.comp
        (hObs.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable).mpr (hx a)
    simp_rw [hh] at hL hy
    have hX := row_affine_gaussian_smoothing_bound hσ x g
      (fun a => (hG a).differentiable (by decide)) hL hy
    simpa only [U,M,hh] using hX
  have hUI' : Integrable U ν :=
    (hMI.const_mul (σ⁻¹^2)).mono' hUI (hBound.mono fun x hx => by
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact hx)
  have hInt : (∫ x, M x ∂ν) = ∫ o, ∑ a, (g a o)^2 ∂νlow := by
    have hF : StronglyMeasurable (fun o => ∑ a, (g a o)^2) :=
      (continuous_finsetSum _ fun a _ => (hG a).continuous.pow 2).stronglyMeasurable
    unfold M
    rw [←integral_prod _ hS]
    exact (integral_map hObs.aemeasurable hF.aestronglyMeasurable).symm
  calc
    _ ≤ ∫ x, σ⁻¹^2*M x ∂ν := integral_mono_ae hUI' (hMI.const_mul _) hBound
    _ = _ := by rw [integral_const_mul,hInt]

end
end ColdStartV13.VisitOUDerivativeBudget

open ColdStartV13.VisitOUDerivativeBudget
#print axioms actual_ou_derivative_budget
