import ColdStartV13.VisitGaussianBesselDerivative

/-!
# Averaged Gaussian smoothing derivative price

The upper row can have any law. The lower law is the explicit image
of this law times independent standard Gaussian noise. The local
Appendix-B derivative estimate is integrated over the exact channel.
No claim that the manuscript score fields meet the hypotheses is made.
-/

namespace ColdStartV13.VisitGaussianSmoothing

open MeasureTheory ProbabilityTheory Finset
open VisitGaussianBesselDerivative VisitGaussianBessel VisitPrecisionGap
open scoped RealInnerProductSpace

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ]

def lowerLaw (μ : Measure (V (ι:=ι))) (r σ : ℝ) : Measure (V (ι:=ι)) :=
  (μ.prod (gamma _)).map (fun p => lowerRow r σ p.1 p.2)

def averagedDeriv (r σ : ℝ) (g : V (ι:=ι) → ℝ) (x : V (ι:=ι)) (i : ι) : ℝ :=
  ∫ z, fderiv ℝ g (lowerRow r σ x z) (axis i) ∂gamma _

theorem averaged_gaussian_smoothing (μ : Measure (V (ι:=ι))) [IsProbabilityMeasure μ]
    {r σ : ℝ} (hσ : 0 < σ) (g : κ → V (ι:=ι) → ℝ)
    (hg : ∀ j, Differentiable ℝ (g j))
    (hSq : Integrable (fun y => ∑ j, (g j y)^2) (lowerLaw μ r σ))
    (hL2 : ∀ᵐ x ∂μ, ∀ j, MemLp (fun z => g j (lowerRow r σ x z)) 2 (gamma _))
    (hD : ∀ᵐ x ∂μ, ∀ j i, Integrable
      (fun z => fderiv ℝ (g j) (lowerRow r σ x z) (axis i)) (gamma _)) :
    (∫ x, ∑ j, ∑ i, (averagedDeriv r σ (g j) x i)^2 ∂μ) ≤
      σ⁻¹^2 * ∫ y, ∑ j, (g j y)^2 ∂lowerLaw μ r σ := by
  let f : V (ι:=ι) → ℝ := fun y => ∑ j, (g j y)^2
  let T : V (ι:=ι) × V (ι:=ι) → V (ι:=ι) := fun p => lowerRow r σ p.1 p.2
  have hT : Measurable T := by unfold T lowerRow; fun_prop
  have hf : Measurable f := Finset.measurable_sum _ (fun j _ => (hg j).continuous.measurable.pow_const _)
  have hI : Integrable (fun p => f (T p)) (μ.prod (gamma _)) :=
    hSq.comp_measurable hT
  have hJ := hI.integral_prod_left.const_mul (σ⁻¹^2)
  have hLe :
      (∫ x, ∑ j, ∑ i, (averagedDeriv r σ (g j) x i)^2 ∂μ) ≤
        ∫ x, σ⁻¹^2*(∫ z, f (T (x,z)) ∂gamma _) ∂μ := by
    refine integral_mono_of_nonneg (ae_of_all _ fun x => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => sq_nonneg _) hJ ?_
    filter_upwards [hL2,hD] with x hLX hDX
    exact row_affine_gaussian_smoothing_bound hσ x g hg hLX hDX
  refine hLe.trans_eq ?_
  rw [integral_const_mul,← integral_prod _ hI,lowerLaw,
    integral_map hT.aemeasurable hf.aestronglyMeasurable]

theorem shifted_precision_averaged_smoothing (μ : Measure (V (ι:=ι))) [IsProbabilityMeasure μ]
    {c p v a : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128) (ha : 10 ≤ a)
    (hp : p ∈ Set.Icc a (a+1)) (hv : v ∈ Set.Icc (a+2) (a+3)) (g : κ → V (ι:=ι) → ℝ)
    (hg : ∀ j, Differentiable ℝ (g j)) :
    let r := relativeGain c p v
    let σ := √(1-r^2)
    Integrable (fun y => ∑ j, (g j y)^2) (lowerLaw μ r σ) →
    (∀ᵐ x ∂μ, ∀ j, MemLp (fun z => g j (lowerRow r σ x z)) 2 (gamma _)) →
    (∀ᵐ x ∂μ, ∀ j i, Integrable
      (fun z => fderiv ℝ (g j) (lowerRow r σ x z) (axis i)) (gamma _)) →
    (∫ x, ∑ j, ∑ i, (averagedDeriv r σ (g j) x i)^2 ∂μ) ≤
      (2*v)^2 * ∫ y, ∑ j, (g j y)^2 ∂lowerLaw μ r σ := by
  dsimp only
  intro hS hL2 hD
  have hv₀ : 0 < v := by linarith [hv.1]
  have hGap := shifted_block_gap hc₀ hc₁ ha hp hv
  have hσ := Real.sqrt_pos.mpr ((by positivity : 0 < 1/(4*v^2)).trans_le hGap)
  refine (averaged_gaussian_smoothing μ hσ g hg hS hL2 hD).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (shifted_block_noise_norm hc₀ hc₁ ha hp hv) 2)
    (integral_nonneg fun _ => sum_nonneg fun _ _ => sq_nonneg _)

end
end ColdStartV13.VisitGaussianSmoothing
