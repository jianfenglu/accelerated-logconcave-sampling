import ColdStartV13.SmoothGibbsCurvature
import ColdStartV13.GainActualForwardClock
import ColdStartV13.LocalResidualNodes
import ColdStartV13.ClockTableHessian
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Sharp tested first-force price for the actual output derivative.
The spectral inequality is proved algebraically at a*z−J*z, so
no spectral decomposition package is needed. -/
namespace ColdStartV13.LocalOutputClockEnergy
open InnerProductSpace Set MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.GainActualForwardClock ColdStartV13.GaussianConvolution
open scoped InnerProduct ContDiff NNReal
noncomputable section

section General
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem symmetric_positive_square_le (J : E→L[ℝ]E) {a : ℝ} (ha : 0<a)
    (hS : ∀ x y, inner ℝ (J x) y=inner ℝ x (J y))
    (hp : ∀ x,0 ≤ inner ℝ (J x) x) (hA : ∀ x,inner ℝ (J x) x≤a*‖x‖^2)
    (x : E) : ‖J x‖^2 ≤ a*inner ℝ (J x) x := by
  have h := hp (a • x-J x)
  have hB := hA (J x)
  simp only [map_sub,map_smul,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
    conj_trivial,hS (J x) x,real_inner_self_eq_norm_sq] at h
  have h₁ : a*‖J x‖^2≤a*(a*inner ℝ (J x) x) := by
    nlinarith only [h,hB]
  exact le_of_mul_le_mul_left h₁ ha

end General

section Concrete
variable {ι : Type} [Fintype ι]

set_option maxHeartbeats 1300000 in
theorem actual_meanForce_adjoint_energy {U : V ι→ℝ} {κ a ρ : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hρ : 0<ρ) (hρ₁ : ρ≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x) (x z : V ι) :
    let F := scaledPotential U a
    let μ := gibbs F
    let J := fderiv ℝ (meanForce μ F ρ) x
    ‖(J†) z‖^2≤a*smoothHessian μ ρ x z z := by
  intro F μ J
  let P := smoothedPotential μ ρ
  let f := meanForce μ F ρ
  have hg := v13_normalized_posterior_curvature hk ha hρ hρ₁ hsc
    (hU.differentiable one_ne_zero) hLip x₀ hmode
  let : IsProbabilityMeasure μ := hg.1
  have hScale : ContDiff ℝ 1 (fun z : V ι => Real.sqrt a • z) := by fun_prop
  have hF : ContDiff ℝ 1 F := hU.comp hScale
  let a₀ : ℝ≥0 := ⟨a,ha.le⟩
  have hFL : LipschitzWith a₀ (gradient F) := ColdStartV13.GainFieldLipschitz.lipschitz_scaled_gradient
    (hU.differentiable one_ne_zero) hLip a₀
  have hZ := scaled_integrable ha (gibbs_integrable_of_mode
    (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  have hG : f=gradient P := funext (meanForce_eq_gradient_smoothed hF hFL hZ hρ)
  have hP : ContDiff ℝ 2 P := smoothedPotential_contDiff μ hρ
  have hf : ContDiff ℝ 1 f := ColdStartV13.ClockTableHessian.actual_physical_force_smooth
    hk ha hU hsc hLip x₀ hmode ρ hρ 1
  have hPair (v w : V ι) : inner ℝ (J v) w=smoothHessian μ ρ x v w := by
    let L := innerSL ℝ w
    let A := ContinuousLinearMap.apply ℝ ℝ w
    have hS : (fun y => L (f y)) = fun y => A (fderiv ℝ P y) := by
      funext y
      change inner ℝ w (f y)=fderiv ℝ P y w
      rw [hG,real_inner_comm,inner_gradient_left]
    have h₁ : fderiv ℝ (fun y => L (f y)) x = L.comp J :=
      (L.hasFDerivAt.comp x (hf.differentiable one_ne_zero x).hasFDerivAt).fderiv
    have h₂ : fderiv ℝ (fun y => A (fderiv ℝ P y)) x =
        A.comp (fderiv ℝ (fderiv ℝ P) x) :=
      (A.hasFDerivAt.comp x ((hP.fderiv_right (show (1:ℕ∞ω)+1≤2 by norm_num)).differentiable
        one_ne_zero x).hasFDerivAt).fderiv
    rw [hS,h₂] at h₁
    have he := DFunLike.congr_fun h₁ v
    change smoothHessian μ ρ x v w=inner ℝ w (J v) at he
    exact (real_inner_comm w (J v)).trans he.symm
  have hSym (v w : V ι) : inner ℝ (J v) w=inner ℝ v (J w) := by
    rw [real_inner_comm (J w) v, hPair, hPair]
    change fderiv ℝ (fderiv ℝ P) x v w = fderiv ℝ (fderiv ℝ P) x w v
    rw [hg.2.2 x v w,hg.2.2 x w v,covarianceBilin_comm (μ:=posterior μ ρ x) v w,real_inner_comm w v]
  have hIs : IsSelfAdjoint J := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hSym
  have hPos (v : V ι) : 0 ≤ inner ℝ (J v) v := by
    rw [hPair]
    exact (mul_nonneg (by positivity : 0≤a/(κ+a)) (sq_nonneg ‖v‖)).trans (hg.2.1 x v).1
  have hUp (v : V ι) : inner ℝ (J v) v≤a*‖v‖^2 := by
    rw [hPair]
    exact (hg.2.1 x v).2
  rw [hIs.adjoint_eq,← hPair]
  exact symmetric_positive_square_le J ha hSym hPos hUp z


open ColdStartV13.LocalResidualNodes ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitShift ColdStartV13.VisitGrid

set_option maxHeartbeats 900000 in
/-- Literal output force derivative along the local fitted center:
the derivative is r·endpoint times the actual Hessian at the output. -/
theorem actual_outForce_adjoint_energy {U : V ι→ℝ} {κ a r q L : ℝ} {p : ℕ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr₁ : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x)
    (F : Frame p q L (V ι))
    (hForce : ∀ t,F.force t=meanForce (gibbs (scaledPotential U a)) (scaledPotential U a) t)
    (x C z : V ι) :
    let μ := gibbs (scaledPotential U a)
    let y := x+(r*endpoint (q^2)) • C
    ‖((fderiv ℝ (outForce F r x) C)†) z‖^2 ≤ a*r^2*smoothHessian μ (r*q^2) y z z := by
  intro μ y
  let ρ := r*q^2
  let f := meanForce μ (scaledPotential U a) ρ
  let b := r*endpoint (q^2)
  let J := fderiv ℝ f y
  have hρ : 0<ρ := mul_pos hr (sq_pos_of_pos F.q_pos)
  have hρ₁ : ρ≤1 := (mul_le_of_le_one_right hr.le (F.q_ceil.trans (by norm_num))).trans hr₁
  have hf : ContDiff ℝ 1 f := ColdStartV13.ClockTableHessian.actual_physical_force_smooth
    hk ha hU hsc hLip x₀ hmode ρ hρ 1
  have hO : fderiv ℝ (outForce F r x) C = b • J := by
    have hF' : outForce F r x = fun W => f (x+b • W) := by
      funext W
      unfold outForce f ρ b
      rw [hForce]
    rw [hF']
    have h := ((hasFDerivAt_id (𝕜:=ℝ) C).const_smul b).const_add x
    have h' := ((hf.differentiable one_ne_zero y).hasFDerivAt).comp C h
    change fderiv ℝ (f ∘ fun W : V ι => x+(b • id) W) C = _
    rw [h'.fderiv]
    apply ContinuousLinearMap.ext
    intro w
    change J (b • w) = b • J w
    exact map_smul J b w
  let Adj := (ContinuousLinearMap.adjoint : (V ι→L[ℝ]V ι) ≃ₗᵢ[ℝ] (V ι→L[ℝ]V ι))
  have he : (b • J)† = b • J† := map_smul Adj b J
  rw [hO,he,smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have hJ := actual_meanForce_adjoint_energy hk ha hρ hρ₁ hU hsc hLip x₀ hmode y z
  have hbr : b≤r := mul_le_of_le_one_right hr.le (endpoint_le_one _)
  have hb : 0≤b := mul_nonneg hr.le (Real.sqrt_nonneg _)
  have hH : 0≤smoothHessian μ ρ y z z := by
    have hm := (v13_normalized_posterior_curvature hk ha hρ hρ₁ hsc (hU.differentiable one_ne_zero)
      hLip x₀ hmode).2.1 y z
    change _ ≤ smoothHessian μ ρ y z z ∧ _ at hm
    exact (mul_nonneg (by positivity : 0≤a/(κ+a)) (sq_nonneg ‖z‖)).trans hm.1
  calc
    _ ≤ b^2*(a*smoothHessian μ ρ y z z) := mul_le_mul_of_nonneg_left hJ (sq_nonneg _)
    _ ≤ r^2*(a*smoothHessian μ ρ y z z) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hbr 2) (mul_nonneg ha.le hH)
    _ = _ := by ring

end Concrete
end
end ColdStartV13.LocalOutputClockEnergy
