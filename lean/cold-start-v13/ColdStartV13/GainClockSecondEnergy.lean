import ColdStartV13.GainClockGaussianQuadratic

/-! Trace cancellation and a dimension-free second-clock Sobolev reduction
for the scalar tested mark, before applying physical coefficient bounds. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Finset
open scoped Topology
namespace ColdStartV13.GainClockSecondEnergy
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.GainClockGaussianQuadratic

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open private partial_mul partial_contDiff adjoint_growth growth_finset_sum
  from ColdStartV13.GaussianSobolevGrowth

/-- Column j is the actual Gaussian-coordinate vector field M e_j. -/
def skewColDivergence (m : ι→ι→V ι→ℝ) (j : ι) (w : V ι) : ℝ :=
  divergence (fun i => m i j) w

/-- D k_j[M e_i], where k_j is the tested first clock read on the jth spare column. -/
def mixedCoeff (m : ι→ι→V ι→ℝ) (k : ι→V ι→ℝ) (w : V ι) (i j : ι) : ℝ :=
  ∑ l, m l i w * partialD l (k j) w

/-- Vector field for the exact conditional mean after trace/drift cancellation. -/
def meanField (m : ι→ι→V ι→ℝ) (k : ι→V ι→ℝ) (i : ι) (w : V ι) : ℝ :=
  ∑ j, k j w * m i j w

/-- The vertical acceleration evaluated at the horizontal Gaussian row. -/
def drift (m : ι→ι→V ι→ℝ) (k : ι→V ι→ℝ) (w : V ι) : ℝ :=
  -(∑ j, k j w * skewColDivergence m j w)

/-- The drift and trace have to be combined before taking absolute values. -/
def mark (m : ι→ι→V ι→ℝ) (k : ι→V ι→ℝ) (w g : V ι) : ℝ :=
  drift m k w + ∑ i, g i * row (mixedCoeff m k w) i g

private theorem partialD_finsetSum {α : Type*} (s : Finset α) (f : α→V ι→ℝ)
    (w : V ι) (h : ∀ j ∈ s, DifferentiableAt ℝ (f j) w) (i : ι) :
    partialD i (fun z => ∑ j ∈ s, f j z) w = ∑ j ∈ s, partialD i (f j) w := by
  unfold partialD
  rw [fderiv_fun_sum h,_root_.sum_apply]

set_option maxHeartbeats 750000 in
theorem drift_trace_eq_neg_divergence (m : ι→ι→V ι→ℝ) (k : ι→V ι→ℝ)
    (hm : ∀ i j, Differentiable ℝ (m i j)) (hk : ∀ j, Differentiable ℝ (k j))
    (w : V ι) :
    drift m k w + ∑ j, mixedCoeff m k w j j = -divergence (meanField m k) w := by
  have hT (i l : ι) : partialD l (meanField m k i) w =
      ∑ j, (partialD l (k j) w * m i j w + k j w * partialD l (m i j) w) := by
    unfold meanField
    rw [partialD_finsetSum univ (fun j z => k j z*m i j z) w (fun j _ => (hk j w).mul (hm i j w))]
    apply sum_congr rfl
    intro j _
    exact partial_mul (hk j w) (hm i j w) l
  unfold drift skewColDivergence mixedCoeff divergence adjoint
  simp only [hT,meanField,mul_sum,mul_sub,sum_add_distrib,sum_sub_distrib]
  have h₁ : (∑ i, ∑ j, w i * (k j w*m i j w)) =
      ∑ j, ∑ i, k j w * (w i*m i j w) := by
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun i j => w i*(k j w*m i j w))]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    ring
  have h₂ : (∑ i, ∑ j, partialD i (k j) w * m i j w) =
      ∑ j, ∑ i, m i j w * partialD i (k j) w := by
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun i j => partialD i (k j) w*m i j w)]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    ring
  have h₃ : (∑ i, ∑ j, k j w * partialD i (m i j) w) =
      ∑ j, ∑ i, k j w * partialD i (m i j) w := sum_comm
  rw [h₁,h₂,h₃]
  ring

omit [DecidableEq ι] in
private theorem unsym_cross_le (A : ι→ι→ℝ) :
    (∑ i, ∑ j, A i j*A j i) ≤ ∑ i, ∑ j, (A i j)^2 := by
  have h (i j : ι) : 2*(A i j*A j i) ≤ (A i j)^2+(A j i)^2 := by
    nlinarith [sq_nonneg (A i j-A j i)]
  have hsum := sum_le_sum (s:=(univ : Finset ι)) (fun i _ =>
    sum_le_sum (s:=(univ : Finset ι)) (fun j _ => h i j))
  simp_rw [sum_add_distrib,← mul_sum] at hsum
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i j => (A j i)^2)] at hsum
  linarith

/-- At a fixed W, exactly subtract the Gaussian conditional trace before
bounding the remaining variance. This is the dimension-free contraction. -/
theorem mark_conditional_sobolev_bound (m : ι→ι→V ι→ℝ) (k : ι→V ι→ℝ)
    (hm : ∀ i j, Differentiable ℝ (m i j)) (hk : ∀ j, Differentiable ℝ (k j))
    (w : V ι) :
    (∫ g, (mark m k w g)^2 ∂stdGaussian (V ι)) ≤
      (divergence (meanField m k) w)^2 + 2*(∑ i, ∑ j, (mixedCoeff m k w i j)^2) := by
  unfold mark
  rw [affine_quadratic_gaussian_energy,drift_trace_eq_neg_divergence m k hm hk,neg_sq]
  linarith [unsym_cross_le (mixedCoeff m k w)]

end
end ColdStartV13.GainClockSecondEnergy
