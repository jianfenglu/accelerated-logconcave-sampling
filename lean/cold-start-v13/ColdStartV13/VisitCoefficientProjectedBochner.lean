import ColdStartV13.WeightedRowBochner
import Mathlib.LinearAlgebra.Matrix.Trace

/-! §6.2, increasing one coefficient. The trace of the derivative of a projected
row F Cᵀ must only charge the derivatives of F in the C-columns. Taking the
full unprojected Bochner bound would introduce a dimension factor. -/

open MeasureTheory Finset
open ColdStartV13.GaussianGibbsIBP
open ColdStartV13.GaussianSobolev (V partialD basisDir)
open ColdStartV13.WeightedRowBochner (divergence weighted_row_bochner_eq)
open private partial_contDiff partial_compact from ColdStartV13.GaussianSobolev

namespace ColdStartV13.VisitCoefficientProjectedBochner
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J]

theorem trace_square_le (K : Matrix J J ℝ) :
    (K*K).trace ≤ ∑ i, ∑ j, (K i j)^2 := by
  have h := sum_le_sum (s:=univ) (fun i _ =>
    sum_le_sum (s:=univ) (fun j _ =>
      show 2*(K i j*K j i) ≤ (K i j)^2 + (K j i)^2 by
        nlinarith [sq_nonneg (K i j-K j i)]))
  simp only [sum_add_distrib, ← mul_sum] at h
  rw [show (∑ i, ∑ j, (K j i)^2) = (∑ i, ∑ j, (K i j)^2) from sum_comm] at h
  change (∑ i, ∑ j, K i j * K j i) ≤ _
  linarith

theorem restricted_trace (C : Matrix I J ℝ) (G : Matrix J I ℝ) :
    ((C*G)*(C*G)).trace ≤ ∑ i, ∑ j, ((G*C) i j)^2 := by
  have h : ((C*G)*(C*G)).trace = ((G*C)*(G*C)).trace := by
    calc
      _ = (C*(G*(C*G))).trace := by rw [Matrix.mul_assoc]
      _ = ((G*(C*G))*C).trace := Matrix.trace_mul_comm _ _
      _ = ((G*C)*(G*C)).trace := by rw [← Matrix.mul_assoc G C G, Matrix.mul_assoc]
  rw [h]
  exact trace_square_le _

variable [DecidableEq I]
def projected (C : Matrix I J ℝ) (f : J→V I→ℝ) (i : I) (x : V I) : ℝ :=
  ∑ a, C i a * f a x

def jac (f : J→V I→ℝ) (x : V I) : Matrix J I ℝ := fun a j => partialD j (f a) x

theorem projected_deriv (C : Matrix I J ℝ) (f : J→V I→ℝ)
    (hf : ∀ a, Differentiable ℝ (f a)) (i j : I) (x : V I) :
    partialD j (projected C f i) x = (C * jac f x) i j := by
  have h := HasFDerivAt.fun_sum (u:=Finset.univ) (fun a _ =>
    ((hf a x).hasFDerivAt.const_mul (C i a)))
  unfold partialD
  rw [show fderiv ℝ (projected C f i) x = _ from h.fderiv]
  simp [Matrix.mul_apply, jac, partialD, smul_eq_mul]

theorem projected_signed_trace (C : Matrix I J ℝ) (f : J→V I→ℝ)
    (hf : ∀ a, Differentiable ℝ (f a)) (x : V I) :
    (∑ i, ∑ j, partialD j (projected C f i) x * partialD i (projected C f j) x) ≤
      ∑ a, ∑ b, ((jac f x*C) a b)^2 := by
  simp only [projected_deriv C f hf]
  exact restricted_trace C (jac f x)

private theorem hcompact_sum {X : Type*} [TopologicalSpace X] {K : Type*} [Fintype K]
    (f : K → X → ℝ) (hf : ∀ k, HasCompactSupport (f k)) :
    HasCompactSupport (fun x => ∑ k, f k x) := by
  have he : (fun x => ∑ k, f k x) = ∑ k, f k := by ext x; simp only [Finset.sum_apply]
  rw [he]
  exact HasCompactSupport.finset_sum (s:=Finset.univ) (f:=f)
    (fun k _ => hf k)

set_option maxHeartbeats 650000 in
/-- Weighted Bochner with the derivative slots restricted to C, not all input
directions. The Hessian is bounded by L, and c is the operator norm upper
bound of the insertion. No rank, dimension, or trace of the ambient space
enters the estimate. This is the compact test field version for a single row. -/
theorem projected_bochner (W : V I → ℝ) (hW : ContDiff ℝ 2 W)
    (hZ : Integrable (fun x => Real.exp (-W x)) (volume : Measure (V I)))
    (C : Matrix I J ℝ) (f : J→V I→ℝ) (hf : ∀ a, ContDiff ℝ 2 (f a))
    (hs : ∀ a, HasCompactSupport (f a)) (L c : ℝ) (hL : 0 ≤ L)
    (hHess : ∀ x (v : I→ℝ), (∑ i, ∑ j, v i*(partialD i (partialD j W) x*v j))
      ≤ L * ∑ i, (v i)^2)
    (hC : ∀ v : J→ℝ, (∑ i, (∑ a, C i a * v a)^2) ≤ c^2 * ∑ a, (v a)^2) :
    (∫ x, (divergence W (projected C f) x)^2 ∂gibbs W) ≤
      ∫ x, L*c^2*(∑ a, (f a x)^2) + ∑ a, ∑ b, ((jac f x*C) a b)^2 ∂gibbs W := by
  classical
  let μ := gibbs W
  let : IsProbabilityMeasure μ := isProbabilityMeasure_tilted hZ
  let u := projected C f
  have hu (i : I) : ContDiff ℝ 2 (u i) :=
    ContDiff.sum (fun a _ => contDiff_const.mul (hf a))
  have huc (i : I) : HasCompactSupport (u i) :=
    hcompact_sum _ (fun a => (hs a).mul_left)
  let H (i j : I) (x : V I) := u i x * (partialD i (partialD j W) x * u j x)
  let D (i j : I) (x : V I) := partialD j (u i) x * partialD i (u j) x
  have hHi (i j : I) : Integrable (H i j) μ :=
    ((hu i).continuous.mul (((partial_contDiff (k:=0) (partial_contDiff (k:=1) hW j) i).continuous).mul
      (hu j).continuous)).integrable_of_hasCompactSupport (huc i).mul_right
  have hDi (i j : I) : Integrable (D i j) μ :=
    ((partial_contDiff (k:=1) (hu i) j).continuous.mul
      (partial_contDiff (k:=1) (hu j) i).continuous).integrable_of_hasCompactSupport
      (partial_compact (huc i) j).mul_right
  let A (x : V I) := ∑ i, ∑ j, (H i j x + D i j x)
  have hA : Integrable A μ := integrable_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun j _ => (hHi i j).add (hDi i j)))
  have he :
      (∫ x, (divergence W u x)^2 ∂μ) = ∫ x, A x ∂μ := by
    rw [weighted_row_bochner_eq W hW hZ u hu huc]
    change (∑ i, ∑ j, ((∫ x, H i j x ∂μ) + ∫ x, D i j x ∂μ)) = _
    unfold A
    have houter (i : I) : Integrable (fun x => ∑ j, (H i j x + D i j x)) μ :=
      integrable_finsetSum _ (fun j _ => (hHi i j).add (hDi i j))
    rw [integral_finsetSum univ (fun i _ => houter i)]
    apply sum_congr rfl
    intro i _
    have hinner (j : I) : Integrable (fun x => H i j x + D i j x) μ := (hHi i j).add (hDi i j)
    rw [integral_finsetSum univ (fun j _ => hinner j)]
    exact sum_congr rfl (fun j _ => (integral_add (hHi i j) (hDi i j)).symm)
  have hp (a b : J) : Continuous (fun x => (jac f x*C) a b) :=
    continuous_finsetSum _ (fun i _ =>
      (partial_contDiff (k:=1) (hf a) i).continuous.mul continuous_const)
  have hpc (a b : J) : HasCompactSupport (fun x => (jac f x*C) a b) :=
    hcompact_sum _ (fun i => (partial_compact (hs a) i).mul_right)
  have hB : Integrable (fun x => L*c^2*(∑ a, (f a x)^2) +
      ∑ a, ∑ b, ((jac f x*C) a b)^2) μ := by
    apply Integrable.add
    · apply Integrable.const_mul
      apply integrable_finsetSum
      intro a _
      have hh : Integrable (fun x => f a x * f a x) μ :=
        ((hf a).continuous.mul (hf a).continuous).integrable_of_hasCompactSupport (hs a).mul_right
      simpa only [pow_two] using hh
    · exact integrable_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => by
        have hh : Integrable (fun x => (jac f x*C) a b * (jac f x*C) a b) μ :=
          ((hp a b).mul (hp a b)).integrable_of_hasCompactSupport (hpc a b).mul_right
        simpa only [pow_two] using hh))
  rw [he]
  apply integral_mono hA hB
  intro x
  unfold A
  simp only [sum_add_distrib]
  apply add_le_add
  · calc
      _ ≤ L*(∑ i, (u i x)^2) := hHess x (fun i => u i x)
      _ ≤ L*(c^2*(∑ a, (f a x)^2)) := mul_le_mul_of_nonneg_left (hC fun a => f a x) hL
      _ = _ := by ring
  · exact projected_signed_trace C f (fun a => (hf a).differentiable (by norm_num)) x

end
end ColdStartV13.VisitCoefficientProjectedBochner
#print axioms ColdStartV13.VisitCoefficientProjectedBochner.projected_signed_trace
#print axioms ColdStartV13.VisitCoefficientProjectedBochner.projected_bochner
