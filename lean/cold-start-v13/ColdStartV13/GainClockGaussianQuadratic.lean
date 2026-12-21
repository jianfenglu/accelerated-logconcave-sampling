import ColdStartV13.GaussianSobolevGrowth
import ColdStartV13.GainAngularL2

/-! Conditional spare-row energy of a quadratic Gaussian mark,
obtained from the checked noncompact Gaussian Bochner identity. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Finset
open scoped RealInnerProductSpace
namespace ColdStartV13.GainClockGaussianQuadratic

noncomputable section
open ColdStartV13.GaussianSobolev
open ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.GainAngularL2

variable {ι : Type*} [Fintype ι]
set_option maxHeartbeats 1000000

open private adjoint_growth adjoint_pair growth_finset_sum
  from ColdStartV13.GaussianSobolevGrowth

/-- A general real matrix is allowed, including the nonsymmetric
coefficient matrix produced by the directional derivatives. -/
def row (A : ι→ι→ℝ) (i : ι) (z : V ι) : ℝ :=
  inner ℝ (WithLp.toLp 2 (A i) : V ι) z

theorem row_eq (A : ι→ι→ℝ) (i : ι) (z : V ι) :
    row A i z = ∑ j, A i j*z j := by
  simp only [row,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,star_trivial]
  apply sum_congr rfl
  intro j _
  exact mul_comm _ _

private theorem row_contDiff (A : ι→ι→ℝ) (i : ι) {n : WithTop ℕ∞} :
    ContDiff ℝ n (row A i) :=
  (innerSL ℝ (WithLp.toLp 2 (A i) : V ι)).contDiff

variable [DecidableEq ι]

private theorem row_partial (A : ι→ι→ℝ) (i j : ι) :
    partialD j (row A i) = fun _ => A i j := by
  funext z
  let L := innerSL ℝ (WithLp.toLp 2 (A i) : V ι)
  change fderiv ℝ (⇑L) z (basisDir j) = _
  rw [L.hasFDerivAt.fderiv]
  simp [L,basisDir,innerSL_apply_apply,EuclideanSpace.inner_single_right]

private theorem partialD_const_eq (i : ι) (c : ℝ) :
    partialD i (fun _ : V ι => c) = fun _ => 0 := by
  funext z
  simp only [partialD, fderiv_const_apply, zero_apply]

private theorem row_growth (A : ι→ι→ℝ) (i : ι) : GrowthTwo (row A i) := by
  refine ⟨?_,fun j => ?_,fun j k => ?_⟩
  · simp_rw [show row A i = _ from funext (row_eq A i)]
    exact growth_finset_sum univ _ (fun j _ => (growth_const (A i j)).mul (growth_coord j))
  · rw [row_partial]
    exact growth_const _
  · rw [row_partial,partialD_const_eq]
    exact growth_const _

private theorem div_row_zero (A : ι→ι→ℝ) :
    (∫ z, divergence (row A) z ∂gaussian ι) = 0 := by
  have hI (i : ι) : Integrable (adjoint i (row A i)) (gaussian ι) := by
    have hc : Continuous (adjoint i (row A i)) := by
      unfold adjoint
      rw [row_partial]
      exact ((EuclideanSpace.proj i).continuous.mul (row_contDiff A i (n:=1)).continuous).sub
        continuous_const
    exact (adjoint_growth (row_growth A i).value ((row_growth A i).first i)).integrable
      hc.measurable
  have hRow (i : ι) : ∫ z, adjoint i (row A i) z ∂gaussian ι = 0 := by
    have hp : PolyGrowth (partialD i (fun _ : V ι => (1:ℝ))) := by
      rw [partialD_const_eq]
      exact growth_const 0
    have h := adjoint_pair i (row_contDiff A i) (contDiff_const (c:=(1:ℝ)))
      (row_growth A i).value (growth_const 1) ((row_growth A i).first i) hp
    simpa only [mul_one,partialD_const_eq,mul_zero,integral_zero]
      using h
  unfold divergence
  rw [integral_finsetSum univ (fun i _ => hI i)]
  simp_rw [hRow,sum_const_zero]

private theorem div_row_squares (A : ι→ι→ℝ) :
    (∫ z, (divergence (row A) z)^2 ∂gaussian ι) =
      (∑ i, ∑ j, (A i j)^2) + ∑ i, ∑ j, A i j*A j i := by
  have h := GaussianSobolevGrowth.divergence_energy_eq (row A) (fun i => row_contDiff A i) (row_growth A)
  simp_rw [row_partial, integral_const] at h
  have hP : IsProbabilityMeasure (gaussian ι) := by
    rw [gaussian_eq_stdGaussian]; infer_instance
  let := hP
  simp only [probReal_univ,one_smul] at h
  rw [h]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [gaussian_eq_stdGaussian]
  simpa only [row,EuclideanSpace.real_norm_sq_eq,WithLp.ofLp_toLp] using
    (stdGaussian_inner_square (WithLp.toLp 2 (A i) : V ι))

/-- Exact squared energy including a deterministic drift, conditional on
the independent horizontal row. The trace is kept together with c;
centering or separately bounding those two quantities can lose the cancellation. -/
theorem affine_quadratic_gaussian_energy (A : ι→ι→ℝ) (c : ℝ) :
    (∫ z, (c+∑ i, z i*row A i z)^2 ∂stdGaussian (V ι)) =
      (c+∑ i, A i i)^2 + ((∑ i, ∑ j, (A i j)^2) + ∑ i, ∑ j, A i j*A j i) := by
  rw [← gaussian_eq_stdGaussian]
  let D := divergence (row A)
  let C := c+∑ i, A i i
  have hId (z : V ι) : c+∑ i, z i*row A i z = C+D z := by
    simp only [C,D,divergence,adjoint,row_partial,sum_sub_distrib]
    ring
  have hDG : PolyGrowth D := growth_finset_sum univ _ (fun i _ =>
    adjoint_growth (row_growth A i).value ((row_growth A i).first i))
  have hDC : Continuous D := by
    unfold D divergence
    simp only [adjoint,row_partial]
    exact continuous_finsetSum _ (fun i _ =>
      ((EuclideanSpace.proj i).continuous.mul (row_contDiff A i (n:=1)).continuous).sub
        continuous_const)
  have hD1 : Integrable D (gaussian ι) := hDG.integrable hDC.measurable
  have hD2 : Integrable (fun z => D z^2) (gaussian ι) := by
    simpa only [pow_two] using (hDG.mul hDG).integrable (hDC.mul hDC).measurable
  let : IsProbabilityMeasure (gaussian ι) := by rw [gaussian_eq_stdGaussian]; infer_instance
  calc
    _ = ∫ z, ((C^2+2*C*D z)+D z^2) ∂gaussian ι :=
      integral_congr_ae (ae_of_all _ (fun z => by rw [hId]; ring))
    _ = _ := by
      have hD0 : (∫ z, D z ∂gaussian ι) = 0 := div_row_zero A
      have hDE : (∫ z, (D z)^2 ∂gaussian ι) = _ := div_row_squares A
      have hAdd := integral_add ((integrable_const (C^2)).add (hD1.const_mul (2*C))) hD2
      simp only [Pi.add_apply] at hAdd
      rw [hAdd, integral_add (integrable_const (C^2)) (hD1.const_mul (2*C)),
        integral_const,integral_const_mul,hD0,hDE]
      simp [C]

end
end ColdStartV13.GainClockGaussianQuadratic
