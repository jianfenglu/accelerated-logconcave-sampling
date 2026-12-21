import ColdStartV13.VisitGaussianBessel
import ColdStartV13.GaussianSobolev

/-!
# Gaussian integration by parts for the OU smoothing estimate

At fixed retained data and fixed upper row, the lower row is the
literal affine channel x ↦ r·o + σ·x. No differentiation of the
conditional measure is performed. Differentiability and the two
integrability requirements are stated at that fixed upper row.
-/

namespace ColdStartV13.VisitGaussianBesselDerivative

open MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap Finset
open VisitGaussianBessel GaussianGibbsIBP
open scoped RealInnerProductSpace

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev V := EuclideanSpace ℝ ι

def lowerRow (r σ : ℝ) (x z : V (ι:=ι)) : V (ι:=ι) := r • x + σ • z

def axis (i : ι) : V (ι:=ι) := EuclideanSpace.single i (1:ℝ)

omit [DecidableEq ι] in
private theorem gaussian_integral (b : ℝ) (hb : 0 < b) :
    Integrable (fun z : V (ι:=ι) => Real.exp (-b*‖z‖^2)) volume := by
  have hi := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (b := (b : ℂ)) (by simpa using hb) 0 (0 : V (ι:=ι))
  have hre := Complex.reCLM.integrable_comp hi
  simpa only [ContinuousLinearMap.coe_comp, Function.comp_apply, Complex.reCLM_apply,
    zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
    Complex.exp_ofReal_re] using hre

omit [DecidableEq ι] in
private theorem gaussian_normalizer : Integrable
    (fun z : V (ι:=ι) => Real.exp (-GaussianSobolev.potential z)) volume := by
  convert gaussian_integral (ι:=ι) (1/2) (by norm_num) using 2
  unfold GaussianSobolev.potential
  ring

private theorem potential_axis (z : V (ι:=ι)) (i : ι) :
    fderiv ℝ GaussianSobolev.potential z (axis i) = z i := by
  unfold GaussianSobolev.potential
  rw [fderiv_const_mul (hasStrictFDerivAt_norm_sq z).differentiableAt, fderiv_norm_sq_apply]
  simp [smul_apply,two_smul,innerSL_apply_apply,axis,EuclideanSpace.inner_single_right]
  ring

private theorem section_deriv {r σ : ℝ} {x z : V (ι:=ι)} {g : V (ι:=ι) → ℝ}
    (hg : Differentiable ℝ g) (i : ι) :
    fderiv ℝ (fun y => g (lowerRow r σ x y)) z (axis i) =
      σ*fderiv ℝ g (lowerRow r σ x z) (axis i) := by
  have hF : HasFDerivAt (lowerRow r σ x) (σ • ContinuousLinearMap.id ℝ (V (ι:=ι))) z := by
    convert ((hasFDerivAt_id (𝕜:=ℝ) z).const_smul σ).const_add (r • x) using 1
    rfl
  have hc := (hg (lowerRow r σ x z)).hasFDerivAt.comp z hF
  change fderiv ℝ (g ∘ lowerRow r σ x) z (axis i) = _
  rw [hc.fderiv,comp_apply,smul_apply,id_apply,map_smul,smul_eq_mul]

theorem row_gaussian_integration_by_parts {r σ : ℝ} (hσ : 0 < σ) (x : V (ι:=ι))
    (g : V (ι:=ι) → ℝ) (hg : Differentiable ℝ g)
    (hL2 : MemLp (fun z => g (lowerRow r σ x z)) 2 (gamma (V (ι:=ι))))
    (i : ι) (hDi : Integrable (fun z => fderiv ℝ g (lowerRow r σ x z) (axis i))
      (gamma (V (ι:=ι)))) :
    (∫ z, fderiv ℝ g (lowerRow r σ x z) (axis i) ∂gamma (V (ι:=ι))) =
      σ⁻¹ * ∫ z, ⟪axis i,z⟫*g (lowerRow r σ x z) ∂gamma (V (ι:=ι)) := by
  let W := GaussianSobolev.potential (ι:=ι)
  let f := fun z => g (lowerRow r σ x z)
  let γ := gamma (V (ι:=ι))
  have hLaw : gibbs W = γ := GaussianSobolev.gaussian_eq_stdGaussian
  have hWd : Differentiable ℝ W := by
    unfold W GaussianSobolev.potential
    exact ((contDiff_const.mul (contDiff_norm_sq ℝ)) :
      ContDiff ℝ 2 (fun z : V (ι:=ι) => (1/2:ℝ)*‖z‖^2)).differentiable (by norm_num)
  have hfd : Differentiable ℝ f := by unfold f lowerRow; fun_prop
  have hCoord : (fun z : V (ι:=ι) => fderiv ℝ W z (axis i)) = fun z => ⟪axis i,z⟫ := by
    funext z
    rw [potential_axis,axis,EuclideanSpace.inner_single_left]
    simp
  have hS : MemLp (fun z => fderiv ℝ W z (axis i)) 2 (gibbs W) := by
    rw [hLaw,hCoord]
    exact IsGaussian.memLp_two_id.const_inner _
  have hD : Integrable (fun z => fderiv ℝ f z (axis i)) (gibbs W) := by
    rw [hLaw]
    have he : (fun z => fderiv ℝ f z (axis i)) =
        fun z => σ*fderiv ℝ g (lowerRow r σ x z) (axis i) := funext fun _ => section_deriv hg i
    rw [he]
    exact hDi.const_mul _
  have h := integral_fderiv_eq_integral_score_mul W f (axis i) hWd hfd gaussian_normalizer hS
    (by rw [hLaw]; exact hL2) hD
  rw [hLaw] at h
  have he : (fun z => fderiv ℝ f z (axis i)) =
      fun z => σ*fderiv ℝ g (lowerRow r σ x z) (axis i) := funext fun _ => section_deriv hg i
  simp_rw [he,integral_const_mul] at h
  have hR : (fun z => fderiv ℝ W z (axis i) * f z) = fun z => ⟪axis i,z⟫*f z := by
    funext z
    exact congrArg (fun q => q*f z) (congrFun hCoord z)
  rw [hR] at h
  have hh := congrArg (fun u : ℝ => σ⁻¹*u) h
  simpa only [← mul_assoc,inv_mul_cancel₀ hσ.ne',one_mul,f] using hh

theorem row_affine_gaussian_smoothing_bound {κ : Type*} [Fintype κ] {r σ : ℝ}
    (hσ : 0 < σ) (x : V (ι:=ι)) (g : κ → V (ι:=ι) → ℝ)
    (hg : ∀ j, Differentiable ℝ (g j))
    (hL2 : ∀ j, MemLp (fun z => g j (lowerRow r σ x z)) 2 (gamma (V (ι:=ι))))
    (hD : ∀ j i, Integrable (fun z => fderiv ℝ (g j) (lowerRow r σ x z) (axis i))
      (gamma (V (ι:=ι)))) :
    (∑ j, ∑ i, (∫ z, fderiv ℝ (g j) (lowerRow r σ x z) (axis i) ∂gamma (V (ι:=ι)))^2) ≤
      σ⁻¹^2 * ∫ z, ∑ j, (g j (lowerRow r σ x z))^2 ∂gamma (V (ι:=ι)) := by
  have ho : Orthonormal ℝ (axis (ι:=ι)) := by
    rw [orthonormal_iff_ite]
    intro i j
    unfold axis
    rw [EuclideanSpace.inner_single_left]
    simp [PiLp.single_apply]
  exact projected_derivative_square axis ho (fun j z => g j (lowerRow r σ x z)) hL2
    (fun j i => ∫ z, fderiv ℝ (g j) (lowerRow r σ x z) (axis i) ∂gamma (V (ι:=ι))) σ
    (fun j i => row_gaussian_integration_by_parts hσ x (g j) (hg j) (hL2 j) i (hD j i))

end
end ColdStartV13.VisitGaussianBesselDerivative
