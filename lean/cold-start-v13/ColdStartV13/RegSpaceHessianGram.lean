import ColdStartV13.ImplicitRowBlockHessian
import ColdStartV13.ForceTestedFrechet
import Mathlib.Analysis.Matrix.Order

/-!
# Actual posterior Hessian tests as finite Gram energies
-/

namespace ColdStartV13.RegSpaceHessianGram

open Finset Matrix MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
open ColdStartV13.CumulantMajorant ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.ForceTestedFrechet ColdStartV13.V13PosteriorForce
open private ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz from ColdStartV13.ForceTestedFrechet
open private ColdStartV13.ImplicitRowStarCML.basisDir_sum from ColdStartV13.ImplicitRowStarCML
open scoped MatrixOrder ContDiff

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every real PSD matrix admits exactly its quadratic form as a
spatial Gram energy in the original Euclidean coordinate space. -/
theorem matrix_psd_gram (A : Matrix ι ι ℝ) (hA : A.PosSemidef) :
    ∃ U : V ι→L[ℝ] V ι, ∀ w, gramEnergy U w=dotProduct w (A.mulVec w) := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  let U := (Matrix.toEuclideanLin B).toContinuousLinearMap
  refine ⟨U,fun w=>?_⟩
  have he : gramEnergy U w=dotProduct (B.mulVec w) (B.mulVec w) := by
    simp only [gramEnergy,energy,U,dotProduct,pow_two]
    rfl
  rw [he,hB,Matrix.star_eq_conjTranspose,← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec w Bᴴ (B.mulVec w),Matrix.vecMul_conjTranspose]
  simp

private def bilinearMatrix (D : V ι→L[ℝ] V ι→L[ℝ] ℝ) (γ : ℝ) : Matrix ι ι ℝ :=
  fun i j=>γ*D (basisDir j) (basisDir i)

private theorem bilinearMatrix_quadratic (D : V ι→L[ℝ] V ι→L[ℝ] ℝ) (γ : ℝ) (w : ι→ℝ) :
    dotProduct w ((bilinearMatrix D γ).mulVec w) =
      γ*D (WithLp.toLp 2 w) (WithLp.toLp 2 w) := by
  let x : V ι := WithLp.toLp 2 w
  have hx : (∑ i,w i • basisDir i) = x :=
    ColdStartV13.ImplicitRowStarCML.basisDir_sum x
  have hR (i : ι) : D x (basisDir i) = ∑ j,w j*D (basisDir j) (basisDir i) := by
    have hh := congrArg (fun z => D z (basisDir i)) hx
    simpa only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul] using hh.symm
  have hL : D x x = ∑ i,w i*D x (basisDir i) := by
    have hh := congrArg (D x) hx
    simpa only [map_sum,map_smul,smul_eq_mul] using hh.symm
  change _=γ*D x x
  simp only [dotProduct,Matrix.mulVec,bilinearMatrix,hL,hR]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

/-- The actual Hessian D²P at y gives a Gram operator for any
nonnegative scalar multiple, once the physical Hessian is PSD. -/
theorem physical_hessian_gram (P : V ι→ℝ) (hP : ContDiff ℝ 2 P)
    (y : V ι) {γ : ℝ} (hγ : 0≤γ)
    (hPos : ∀ v,0≤fderiv ℝ (fderiv ℝ P) y v v) :
    ∃ U : V ι→L[ℝ] V ι, ∀ w,
      gramEnergy U w = γ*fderiv ℝ (fderiv ℝ P) y (WithLp.toLp 2 w) (WithLp.toLp 2 w) := by
  let D := fderiv ℝ (fderiv ℝ P) y
  let A := bilinearMatrix D γ
  have hD := (hP.fderiv_right (m:=1) (by norm_num)).differentiable_one y
  have hSym : ∀ v w, D v w=D w v :=
    second_derivative_symmetric (fun z=>(hP.differentiable (by norm_num) z).hasFDerivAt) hD.hasFDerivAt
  have hHer : A.IsHermitian := by
    unfold Matrix.IsHermitian
    ext i j
    simp only [conjTranspose_apply,star_trivial,A,bilinearMatrix]
    rw [hSym]
  have hPSD : A.PosSemidef := PosSemidef.of_dotProduct_mulVec_nonneg hHer (fun w=>by
    have hh : star w=w := by funext i; rfl
    rw [hh,show A=bilinearMatrix D γ from rfl,bilinearMatrix_quadratic]
    exact mul_nonneg hγ (hPos _))
  obtain ⟨U,hU⟩ := matrix_psd_gram A hPSD
  exact ⟨U,fun w=>(hU w).trans (bilinearMatrix_quadratic D γ w)⟩

/-- True normalized posterior Hessian from Appendix A: its Gram
energy is exactly H_r[y](w)/a, including the nullspace case. -/
theorem posterior_hessian_gram {U : V ι→ℝ} {κ : ℝ} {a : NNReal} {r : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r)
    (hsc : StrongConvexOn Set.univ κ⁻¹ U) (hd : Differentiable ℝ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x) (y : V ι) :
    ∃ G : V ι→L[ℝ] V ι, ∀ w,
      gramEnergy G w = observationHessian (scaledPotential U a) r y (WithLp.toLp 2 w)/(a:ℝ) := by
  let F := scaledPotential U a
  let P := smoothedPotential (gibbs F) r
  have ha' : (0:ℝ)<a := ha
  have hL := ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz hd a hLip
  have hZ : Integrable (fun z=>Real.exp (-F z)) volume :=
    scaled_integrable ha' (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk))
      hsc hd.continuous x₀ hmode)
  let _ : IsProbabilityMeasure (gibbs F) := gibbs_probability hZ
  have hPos (v : V ι) : 0≤observationHessian F r y v := by
    have hV : 0≤forceVariance F r y v := by
      unfold forceVariance
      have hv : AEMeasurable (fun z=>fderiv ℝ F z v) (posterior (gibbs F) r y) :=
        ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp hL.continuous).aemeasurable
      rw [covariance_self hv]
      exact variance_nonneg _ _
    have hb := ColdStartV13.BLPairEnergy.v13_force_bound hk ha' hr hsc hd hLip x₀ hmode y v
    exact nonneg_of_mul_nonneg_right (hV.trans hb) (by positivity : 0<(a:ℝ)*r^2)
  obtain ⟨G,hG⟩ := physical_hessian_gram P (smoothedPotential_contDiff (gibbs F) hr)
    y (inv_nonneg.mpr ha'.le) hPos
  refine ⟨G,fun w=>?_⟩
  rw [hG,div_eq_mul_inv,mul_comm]
  rfl

end
end ColdStartV13.RegSpaceHessianGram
