import ColdStartV13.GibbsDensityLogSobolev
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Distributional first derivatives and exact mollification

We use the distributional derivative against compactly supported smooth
scalar tests for actual locally integrable functions on the ambient
Euclidean space. The weak gradient is a function valued in linear forms.
-/

namespace ColdStartV13.WeakSquareRootMollifier

open MeasureTheory Filter Set
open scoped Convolution Topology ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "H" => E →L[ℝ] ℝ
local notation "λ" => (volume : Measure E)

/-- Distributional first derivative on a finite-dimensional real inner
product space. Local integrability of both fields is part of the definition. -/
def HasWeakFDeriv (f : E → ℝ) (D : E → H) : Prop :=
  LocallyIntegrable f λ ∧ LocallyIntegrable D λ ∧
    ∀ (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ v : E,
      (∫ x, f x * fderiv ℝ φ x v ∂λ) = -(∫ x, φ x * D x v ∂λ)

private theorem local_eval (D : E → H) (hD : LocallyIntegrable D λ) (v : E) :
    LocallyIntegrable (fun x => D x v) λ :=
  fun x => by
    obtain ⟨S,hS,hI⟩ := hD x
    exact ⟨S,hS,(ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hI⟩

private theorem integrable_mul_test_left {f φ : E → ℝ} (hf : LocallyIntegrable f λ)
    (hc : Continuous φ) (hs : HasCompactSupport φ) :
    Integrable (fun x => φ x * f x) λ := by
  simpa [smul_eq_mul] using hf.integrable_smul_left_of_hasCompactSupport hc hs

private theorem integrable_mul_test_right {f φ : E → ℝ} (hf : LocallyIntegrable f λ)
    (hc : Continuous φ) (hs : HasCompactSupport φ) :
    Integrable (fun x => f x * φ x) λ := by
  simpa [mul_comm] using integrable_mul_test_left hf hc hs

/-- Distributional derivatives are unique in the a.e. local Haar class. -/
theorem HasWeakFDeriv.unique {f : E → ℝ} {D G : E → H}
    (hD : HasWeakFDeriv f D) (hG : HasWeakFDeriv f G) : D =ᵐ[λ] G := by
  apply ae_eq_of_integral_contDiff_smul_eq hD.2.1 hG.2.1
  intro φ hφ hφs
  ext v
  rw [ContinuousLinearMap.integral_apply
      (hD.2.1.integrable_smul_left_of_hasCompactSupport hφ.continuous hφs),
    ContinuousLinearMap.integral_apply
      (hG.2.1.integrable_smul_left_of_hasCompactSupport hφ.continuous hφs)]
  simp only [smul_apply,smul_eq_mul]
  exact neg_injective ((hD.2.2 φ hφ hφs v).symm.trans (hG.2.2 φ hφ hφs v))

/-- The weak derivative depends only on the Haar a.e. classes. -/
theorem HasWeakFDeriv.congr {f g : E → ℝ} {D G : E → H}
    (h : HasWeakFDeriv f D) (hfg : f =ᵐ[λ] g) (hDG : D =ᵐ[λ] G) :
    HasWeakFDeriv g G := by
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨S,hS,hI⟩ := h.1 x
    exact ⟨S,hS,Integrable.congr hI (ae_mono Measure.restrict_le_self hfg)⟩
  · intro x
    obtain ⟨S,hS,hI⟩ := h.2.1 x
    exact ⟨S,hS,Integrable.congr hI (ae_mono Measure.restrict_le_self hDG)⟩
  · intro φ hφ hφs v
    have h₁ : (fun x => f x * fderiv ℝ φ x v) =ᵐ[λ] (fun x => g x * fderiv ℝ φ x v) :=
      hfg.mono (fun x hx => congrArg (fun t => t * fderiv ℝ φ x v) hx)
    have h₂ : (fun x => φ x * D x v) =ᵐ[λ] (fun x => φ x * G x v) :=
      hDG.mono (fun x hx => congrArg (fun (t : H) => φ x * t v) hx)
    rw [← integral_congr_ae h₁,← integral_congr_ae h₂]
    exact h.2.2 _ hφ hφs _

/-- Compact smooth multiplication obeys the distributional product rule. -/
theorem HasWeakFDeriv.smooth_mul {f χ : E → ℝ} {D : E → H} (h : HasWeakFDeriv f D)
    (hχ : ContDiff ℝ ∞ χ) (hχs : HasCompactSupport χ) :
    HasWeakFDeriv (fun x => χ x * f x)
      (fun x => χ x • D x + f x • fderiv ℝ χ x) := by
  have hχd := hχ.differentiable (by simp)
  have hDχ : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by simp)
  have hχds : HasCompactSupport (fderiv ℝ χ) := hχs.fderiv ℝ
  refine ⟨(integrable_mul_test_left h.1 hχ.continuous hχs).locallyIntegrable,?_,?_⟩
  · exact ((h.2.1.integrable_smul_left_of_hasCompactSupport hχ.continuous hχs).add
      (h.1.integrable_smul_right_of_hasCompactSupport hDχ hχds)).locallyIntegrable
  intro φ hφ hφs v
  have hφd := hφ.differentiable (by simp)
  have hφv : Continuous (fun x => fderiv ℝ φ x v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hφ.continuous_fderiv (by simp))
  have hχv : Continuous (fun x => fderiv ℝ χ x v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp hDχ
  let A := fun x => f x * (χ x * fderiv ℝ φ x v)
  let B := fun x => f x * (φ x * fderiv ℝ χ x v)
  have hA : Integrable A λ :=
    integrable_mul_test_right h.1 (hχ.continuous.mul hφv) hχs.mul_right
  have hB : Integrable B λ :=
    integrable_mul_test_right h.1 (hφ.continuous.mul hχv) hφs.mul_right
  let C := fun x => (χ x * φ x) * D x v
  have hC : Integrable C λ :=
    integrable_mul_test_left (local_eval D h.2.1 v) (hχ.continuous.mul hφ.continuous)
      hχs.mul_right
  have h₁ := h.2.2 (fun x => χ x * φ x) (hχ.mul hφ) hχs.mul_right v
  have hd (x : E) : f x * fderiv ℝ (fun x => χ x * φ x) x v = A x + B x := by
    rw [fderiv_fun_mul (hχd x) (hφd x),add_apply,smul_apply,smul_apply,
      smul_eq_mul,smul_eq_mul]
    dsimp [A,B]
    ring
  simp_rw [hd] at h₁
  rw [integral_add hA hB] at h₁
  change (∫ x, A x ∂λ)+(∫ x, B x ∂λ) = -(∫ x, C x ∂λ) at h₁
  have hleft : (fun x => χ x * f x * fderiv ℝ φ x v) = A := by
    funext x
    dsimp [A]
    ring
  have hright : (fun x => φ x * (χ x • D x + f x • fderiv ℝ χ x) v) = (fun x => C x + B x) := by
    funext x
    simp only [add_apply,smul_apply,smul_eq_mul,C,B]
    ring
  rw [hleft,hright,integral_add hC hB]
  linarith

/-- Multiplying a weak derivative by a scalar multiplies the distributional
derivative, before taking any square or Fisher normalization. -/
theorem HasWeakFDeriv.const_smul {f : E → ℝ} {D : E → H} (h : HasWeakFDeriv f D)
    (a : ℝ) : HasWeakFDeriv (fun x => a*f x) (fun x => a • D x) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨S,hS,hI⟩ := h.1 x
    exact ⟨S,hS,hI.const_mul a⟩
  · intro x
    obtain ⟨S,hS,hI⟩ := h.2.1 x
    exact ⟨S,hS,Integrable.smul a hI⟩
  intro φ hφ hφs v
  have h₁ := h.2.2 φ hφ hφs v
  have hL : (fun x => a * f x * fderiv ℝ φ x v) =
      fun x => a * (f x * fderiv ℝ φ x v) := by funext x; ring
  have hR : (fun x => φ x * (a • D x) v) = fun x => a * (φ x * D x v) := by
    funext x
    simp only [smul_apply,smul_eq_mul]
    ring
  rw [hL,hR,integral_const_mul,integral_const_mul,h₁]
  ring

/-- A compact smooth mollifier differentiates a genuine weak derivative:
the derivative is the ordinary convolution of the given weak derivative
with the same kernel, as equality of continuous linear forms. -/
theorem fderiv_convolution_of_weak {f k : E → ℝ} {D : E → H}
    (h : HasWeakFDeriv f D) (hk : ContDiff ℝ ∞ k) (hks : HasCompactSupport k) (y : E) :
    fderiv ℝ (f ⋆[ContinuousLinearMap.mul ℝ ℝ, λ] k) y =
      (D ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, λ] k) y := by
  rw [(hks.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    h.1 (hk.of_le (by simp)) y).fderiv]
  ext v
  let φ := fun x : E => k (y-x)
  have hφ : ContDiff ℝ ∞ φ := hk.comp (contDiff_const.sub contDiff_id)
  have hφs : HasCompactSupport φ := by
    rw [show φ = k ∘ ((Homeomorph.neg E).trans (Homeomorph.addLeft y)) by
      funext x; change k (y-x) = k (y + -x); rw [sub_eq_add_neg]]
    exact hks.comp_homeomorph _
  have hφD (x : E) : fderiv ℝ φ x = -(fderiv ℝ k (y-x)) := by
    have hkd := hk.differentiable (by simp) (y-x)
    have hd := hkd.hasFDerivAt.comp x ((hasFDerivAt_const y x).sub (hasFDerivAt_id x))
    simpa only [φ,Function.comp_def,zero_sub,ContinuousLinearMap.comp_neg,ContinuousLinearMap.comp_id] using hd.fderiv
  have hcont : Continuous (fun x => fderiv ℝ k (y-x)) :=
    (hk.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)
  have hcomp : HasCompactSupport (fun x => fderiv ℝ k (y-x)) :=
    by
      rw [show (fun x => fderiv ℝ k (y-x)) = (fderiv ℝ k) ∘
        ((Homeomorph.neg E).trans (Homeomorph.addLeft y)) by
        funext x; change fderiv ℝ k (y-x) = fderiv ℝ k (y + -x); rw [sub_eq_add_neg]]
      exact (hks.fderiv ℝ).comp_homeomorph _
  have hiL : Integrable (fun x => f x • fderiv ℝ k (y-x)) λ :=
    h.1.integrable_smul_right_of_hasCompactSupport hcont hcomp
  have hiR : Integrable (fun x => k (y-x) • D x) λ :=
    h.2.1.integrable_smul_left_of_hasCompactSupport hφ.continuous hφs
  change (∫ x, f x • fderiv ℝ k (y-x) ∂λ) v =
    (∫ x, k (y-x) • D x ∂λ) v
  rw [ContinuousLinearMap.integral_apply hiL,ContinuousLinearMap.integral_apply hiR]
  have hi := h.2.2 φ hφ hφs v
  simp_rw [hφD, neg_apply, mul_neg, integral_neg] at hi
  simpa only [φ,smul_apply,smul_eq_mul,mul_comm,neg_inj] using hi

end

end ColdStartV13.WeakSquareRootMollifier
