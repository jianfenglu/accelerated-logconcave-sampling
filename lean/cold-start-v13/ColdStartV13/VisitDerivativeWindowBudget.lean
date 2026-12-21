import ColdStartV13.VisitRetainedDerivativeBudget
import Mathlib.Probability.Moments.Variance

/-! Precision Jensen for the actual coordinate-wise Gaussian derivatives.
The precision window can be restricted by the source sign selector,
with total mass at most one (normalization is not assumed). -/
namespace ColdStartV13.VisitDerivativeWindowBudget
open MeasureTheory ProbabilityTheory Real Set Filter
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitMomentumClock ColdStartV13.VisitRetainedOUProjection
open ColdStartV13.VisitRetainedDerivativeBudget
open scoped ENNReal ContDiff
noncomputable section
variable {X B : Type*} [MeasurableSpace X] [Fintype B]

set_option maxHeartbeats 240000 in
theorem coordinate_window_jensen (ν : Measure X) [IsProbabilityMeasure ν]
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hMass : ρ.real univ ≤ 1) (D : B → ℝ → X → ℝ)
    (hD : ∀ b, MemLp (fun q : ℝ×X => D b q.1 q.2) 2 (ρ.prod ν)) :
    Integrable (fun x => ∑ b, (∫ p, D b p x ∂ρ)^2) ν ∧
    (∫ x, ∑ b, (∫ p, D b p x ∂ρ)^2 ∂ν) ≤
      ∫ p, ∫ x, ∑ b, (D b p x)^2 ∂ν ∂ρ := by
  let E := fun q : ℝ×X => ∑ b, (D b q.1 q.2)^2
  have hD₂ (b : B) : Integrable (fun q : ℝ×X => (D b q.1 q.2)^2) (ρ.prod ν) :=
    (memLp_two_iff_integrable_sq (hD b).aestronglyMeasurable).mp (hD b)
  have hE : Integrable E (ρ.prod ν) := integrable_finsetSum _ fun b _ => hD₂ b
  have hRow : ∀ᵐ x ∂ν, ∀ b, MemLp (fun p => D b p x) 2 ρ := by
    rw [ae_all_iff]
    intro b
    have hI := (hD₂ b).prod_left_ae
    have hM := ((hD b).integrable (by norm_num)).prod_left_ae
    filter_upwards [hI,hM] with x hx hy
    exact (memLp_two_iff_integrable_sq hy.aestronglyMeasurable).mpr hx
  let A := fun x => ∑ b, (∫ p, D b p x ∂ρ)^2
  let P := fun x => ∫ p, E (p,x) ∂ρ
  have hAI : AEStronglyMeasurable A ν := by
    let W := fun (b : B) (x : X) => ∫ p, D b p x ∂ρ
    have hAeq : A = ∑ b, (W b)^2 := by
      funext x
      simp only [A,W,Finset.sum_apply,Pi.pow_apply]
    rw [hAeq]
    exact Finset.aestronglyMeasurable_sum _ fun b _ =>
        (((hD b).integrable (by norm_num)).integral_prod_right).aestronglyMeasurable.pow 2
  have hP : Integrable P ν := hE.integral_prod_right
  have hBound : ∀ᵐ x ∂ν, A x ≤ P x := by
    filter_upwards [hRow] with x hx
    unfold P
    rw [show (fun p => E (p,x)) = fun p => ∑ b, (D b p x)^2 by rfl,
      integral_finsetSum _ (fun b _ => (memLp_two_iff_integrable_sq (hx b).aestronglyMeasurable).mp (hx b))]
    apply Finset.sum_le_sum
    intro b _
    have hpq : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
    have hAbs : MemLp (fun p => |D b p x|) 2 ρ := (hx b).abs
    have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=ρ) hpq
      (ae_of_all _ fun p => abs_nonneg (D b p x)) (ae_of_all _ fun _ => (zero_le_one : (0:ℝ) ≤ 1))
      (by simpa only [ENNReal.ofReal_ofNat] using hAbs) (memLp_const (1:ℝ))
    have hB : (∫ p, |D b p x| ∂ρ) ≤ √(∫ p, (D b p x)^2 ∂ρ)*√(ρ.real univ) := by
      simp only [mul_one,Real.rpow_two,sq_abs,one_pow,integral_const,smul_eq_mul] at hH
      rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow]
      exact hH
    have hQ : |∫ p, D b p x ∂ρ| ≤ √(∫ p, (D b p x)^2 ∂ρ) := by
      refine abs_integral_le_integral_abs.trans (hB.trans ?_)
      simpa only [mul_one,Real.sqrt_one] using
        mul_le_mul_of_nonneg_left (sqrt_le_sqrt hMass) (sqrt_nonneg (∫ p, (D b p x)^2 ∂ρ))
    calc
      _ = |∫ p, D b p x ∂ρ|^2 := (sq_abs _).symm
      _ ≤ (√(∫ p, (D b p x)^2 ∂ρ))^2 := pow_le_pow_left₀ (abs_nonneg _) hQ 2
      _ = _ := sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have hAI' : Integrable A ν :=
    hP.mono' hAI (hBound.mono fun x hx => by
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact hx)
  refine ⟨hAI', (integral_mono_ae hAI' hP hBound).trans_eq ?_⟩
  exact (integral_prod_symm E hE).symm.trans (integral_prod E hE)

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
local notation "Γ" => (stdGaussian (V I))
local notation "S" => (V I×V I)
local notation "Ω" => S×V I

def windowDerivative (g : ℝ → A → S → ℝ) (c v p : ℝ) (k : A×I) (y : S) : ℝ :=
  ∫ z, readDerivative (g p) k.1 k.2 (retainedRead (ouPrecisionClock c v p) (y,z)) ∂Γ

set_option maxHeartbeats 230000 in
theorem retained_shifted_window_budget (ν : Measure S) [IsProbabilityMeasure ν]
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hMass : ρ.real univ ≤ 1)
    {c v a : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128) (ha : 10 ≤ a)
    (hp : ∀ᵐ p ∂ρ, p ∈ Icc a (a+1)) (hv : v ∈ Icc (a+2) (a+3))
    (g : ℝ → A → S → ℝ)
    (hG : ∀ᵐ p ∂ρ, (∀ j, StronglyMeasurable (g p j)) ∧
      ∀ j x, ContDiff ℝ 1 (fun o => g p j (x,o)))
    (hNorm : ∀ᵐ p ∂ρ, ∀ j, MemLp (g p j) 2 (retainedLower ν (ouPrecisionClock c v p)))
    (hD : ∀ᵐ p ∂ρ, ∀ j i, Integrable (fun z : Ω =>
      readDerivative (g p) j i (retainedRead (ouPrecisionClock c v p) z)) (ν.prod Γ))
    (hKernel : ∀ k : A×I, MemLp
      (fun q : ℝ×S => windowDerivative g c v q.1 k q.2) 2 (ρ.prod ν))
    (hInt : Integrable (fun p => ∫ o, ∑ j, (g p j o)^2
      ∂retainedLower ν (ouPrecisionClock c v p)) ρ) :
    (∫ y, ∑ k : A×I, (∫ p, windowDerivative g c v p k y ∂ρ)^2 ∂ν) ≤
      (4*v^2)*(∫ p, ∫ o, ∑ j, (g p j o)^2 ∂retainedLower ν (ouPrecisionClock c v p) ∂ρ) := by
  have hW := (coordinate_window_jensen ν ρ hMass (fun k p => windowDerivative g c v p k) hKernel).2
  have hJoint : Integrable (fun q : ℝ×S => ∑ k : A×I, (windowDerivative g c v q.1 k q.2)^2)
      (ρ.prod ν) := integrable_finsetSum _ fun k _ =>
        (memLp_two_iff_integrable_sq (hKernel k).aestronglyMeasurable).mp (hKernel k)
  refine hW.trans ?_
  rw [←integral_const_mul]
  apply integral_mono_ae hJoint.integral_prod_left (hInt.const_mul _)
  filter_upwards [hp,hG,hNorm,hD] with p hps hGs hNs hDs
  have hh := retained_shifted_derivative_budget ν hc₀ hc₁ ha hps hv (g p) hGs.1 hGs.2 hNs hDs
  simpa only [windowDerivative,Fintype.sum_prod_type] using hh

end
end ColdStartV13.VisitDerivativeWindowBudget

open ColdStartV13.VisitDerivativeWindowBudget
#print axioms coordinate_window_jensen
#print axioms retained_shifted_window_budget
