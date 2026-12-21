import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The signed Appendix B remainder uses the Hessian form shifted by a
scalar identity. This proof uses positivity of a quadratic polynomial,
so no measurable choice of an eigendecomposition or square root is needed. -/
namespace ColdStartV13.VisitShiftedMomentumPair

open Real MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace ENNReal

noncomputable section
variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ω]

def shiftedCost (k : ℝ) (Q : E →L[ℝ] E) (z : E) : ℝ :=
  ⟪z,Q z⟫ + k*‖z‖^2

private theorem quadratic_discriminant {A B C : ℝ} (hA : 0 ≤ A)
    (h : ∀ t : ℝ, 0 ≤ A*t^2 + 2*C*t + B) : C^2 ≤ A*B := by
  rcases hA.eq_or_lt with hA | hA
  · have hC : C = 0 := by
      by_contra hc
      have hh := h (-(B+1)/(2*C))
      have ht : 2*C*(-(B+1)/(2*C))+B = -1 := by field_simp; ring
      rw [←hA,zero_mul,zero_add,ht] at hh
      linarith
    rw [←hA,hC]
    simp
  · have hh := mul_nonneg hA.le (h (-C/A))
    have he : A*(A*(-C/A)^2+2*C*(-C/A)+B) = A*B-C^2 := by
      field_simp
      ring
    rw [he] at hh
    linarith

private theorem positive_operator_cross {S : E →L[ℝ] E} (hs : S.IsSymmetric)
    (hS : ∀ z, 0 ≤ ⟪z,S z⟫) (x y : E) :
    |⟪x,S y⟫| ≤ √⟪x,S x⟫*√⟪y,S y⟫ := by
  have hSym : ⟪y,S x⟫ = ⟪x,S y⟫ := (real_inner_comm (S x) y).trans (hs x y)
  have hpol (t : ℝ) : 0 ≤ ⟪x,S x⟫*t^2+2*⟪x,S y⟫*t+⟪y,S y⟫ := by
    have h := hS (t • x+y)
    simp only [map_add,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,hSym] at h
    nlinarith
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (hS x),Real.sq_sqrt (hS y)]
  exact quadratic_discriminant (hS x) hpol

theorem shifted_operator_cross {k : ℝ} (hk : 0 ≤ k) {Q : E →L[ℝ] E}
    (hs : Q.IsSymmetric) (hQ : ∀ z, -k*‖z‖^2 ≤ ⟪z,Q z⟫) (x y : E) :
    |⟪x,Q y⟫| ≤ √(shiftedCost k Q x)*√(shiftedCost k Q y)+k*(‖x‖*‖y‖) := by
  let S := Q+k • ContinuousLinearMap.id ℝ E
  have hS : S.IsSymmetric := by
    intro a b
    change ⟪Q a+k • a,b⟫ = ⟪a,Q b+k • b⟫
    rw [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
    exact congrArg (fun r : ℝ => r+k*⟪a,b⟫) (hs a b)
  have hSC (z : E) : ⟪z,S z⟫ = shiftedCost k Q z := by
    unfold shiftedCost
    change ⟪z,Q z+k • z⟫ = _
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  have hS₀ (z : E) : 0 ≤ ⟪z,S z⟫ := by rw [hSC,shiftedCost]; linarith [hQ z]
  have h := positive_operator_cross hS hS₀ x y
  rw [hSC,hSC] at h
  have he : ⟪x,Q y⟫ = ⟪x,S y⟫-k*⟪x,y⟫ := by
    change _ = ⟪x,Q y+k • y⟫-k*⟪x,y⟫
    rw [inner_add_right,real_inner_smul_right]
    ring
  calc
    _ = |⟪x,S y⟫-k*⟪x,y⟫| := by rw [←he]
    _ ≤ |⟪x,S y⟫|+|k*⟪x,y⟫| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul,abs_of_nonneg hk]
      exact add_le_add h (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x y) hk)

private theorem sqrt_integrable_memLp {μ : Measure Ω} {g : Ω → ℝ} (hg : Integrable g μ)
    (h₀ : ∀ᵐ x ∂μ, 0 ≤ g x) : MemLp (fun x => √(g x)) 2 μ := by
  apply (memLp_two_iff_integrable_sq hg.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable).mpr
  exact hg.congr (h₀.mono fun x hx => (sq_sqrt hx).symm)

private theorem cauchy_nonneg {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x) :
    (∫ x, f x*g x ∂μ) ≤ √(∫ x, f x^2 ∂μ)*√(∫ x, g x^2 ∂μ) := by
  have h₂ : Real.HolderConjugate 2 2 := by rw [Real.holderConjugate_iff]; norm_num
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg h₂ (ae_of_all _ hf₀) (ae_of_all _ hg₀)
      (by simpa using hf) (by simpa using hg)
  simpa only [sqrt_eq_rpow,show (2:ℝ) = (2:ℕ) by norm_num,rpow_natCast] using h

set_option maxHeartbeats 260000 in
theorem shifted_integral_cross (μ : Measure Ω) {k : ℝ} (hk : 0 ≤ k)
    (Q : Ω → E →L[ℝ] E) {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hSym : ∀ᵐ x ∂μ, (Q x).IsSymmetric)
    (hLow : ∀ᵐ x ∂μ, ∀ z, -k*‖z‖^2 ≤ ⟪z,Q x z⟫)
    (hMeas : AEStronglyMeasurable (fun x => ⟪f x,Q x (g x)⟫) μ)
    (hF : Integrable (fun x => shiftedCost k (Q x) (f x)) μ)
    (hG : Integrable (fun x => shiftedCost k (Q x) (g x)) μ) :
    Integrable (fun x => ⟪f x,Q x (g x)⟫) μ ∧
    (∫ x, |⟪f x,Q x (g x)⟫| ∂μ) ≤
      √(∫ x, shiftedCost k (Q x) (f x) ∂μ)*√(∫ x, shiftedCost k (Q x) (g x) ∂μ)+
      k*(√(∫ x, ‖f x‖^2 ∂μ)*√(∫ x, ‖g x‖^2 ∂μ)) := by
  let A := fun x => shiftedCost k (Q x) (f x)
  let B := fun x => shiftedCost k (Q x) (g x)
  have hA₀ : ∀ᵐ x ∂μ, 0 ≤ A x := hLow.mono fun x hx => by dsimp [A,shiftedCost]; linarith [hx (f x)]
  have hB₀ : ∀ᵐ x ∂μ, 0 ≤ B x := hLow.mono fun x hx => by dsimp [B,shiftedCost]; linarith [hx (g x)]
  have hAF := sqrt_integrable_memLp hF hA₀
  have hBF := sqrt_integrable_memLp hG hB₀
  have hI₁ : Integrable (fun x => √(A x)*√(B x)) μ := hAF.integrable_mul hBF
  have hI₂ : Integrable (fun x => ‖f x‖*‖g x‖) μ := hf.norm.integrable_mul hg.norm
  have hPt : ∀ᵐ x ∂μ, |⟪f x,Q x (g x)⟫| ≤ √(A x)*√(B x)+k*(‖f x‖*‖g x‖) := by
    filter_upwards [hSym,hLow] with x hx hy
    exact shifted_operator_cross hk hx hy (f x) (g x)
  have hIt := hI₁.add (hI₂.const_mul k)
  have hI : Integrable (fun x => ⟪f x,Q x (g x)⟫) μ := by
    refine hIt.mono' hMeas ?_
    simpa only [Real.norm_eq_abs,Pi.add_apply] using hPt
  refine ⟨hI,?_⟩
  have h₁ := cauchy_nonneg hAF hBF (fun _ => sqrt_nonneg _) (fun _ => sqrt_nonneg _)
  have eA : (fun x=> (√(A x))^2) =ᵐ[μ] A := hA₀.mono fun x hx => sq_sqrt hx
  have eB : (fun x=> (√(B x))^2) =ᵐ[μ] B := hB₀.mono fun x hx => sq_sqrt hx
  rw [integral_congr_ae eA,integral_congr_ae eB] at h₁
  have h₂ := cauchy_nonneg hf.norm hg.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  calc
    _ ≤ ∫ x, √(A x)*√(B x)+k*(‖f x‖*‖g x‖) ∂μ := integral_mono_ae hI.abs hIt hPt
    _ = (∫ x, √(A x)*√(B x) ∂μ)+k*(∫ x, ‖f x‖*‖g x‖ ∂μ) := by
      rw [integral_add hI₁ (hI₂.const_mul k),integral_const_mul]
    _ ≤ _ := add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hk)

end
end ColdStartV13.VisitShiftedMomentumPair

open ColdStartV13.VisitShiftedMomentumPair
#print axioms shifted_operator_cross
#print axioms shifted_integral_cross
