import ColdStartV13.VisitFejerSpacing
import Mathlib.Topology.Algebra.InfiniteSum.Real
namespace ColdStartV13.VisitFejerWeightError
open Set MeasureTheory Real Finset
open ColdStartV13.Quadrature ColdStartV13.VisitFejerSpacing
noncomputable section
set_option maxHeartbeats 800000
def fourierSum (x : ℝ) := ∑'j : ℕ,amp j*cos (2*(j+1:ℝ)*x)
theorem amp_tail (n : ℕ) : (∑'j : ℕ,amp (j+n))≤1/((order n:ℝ)-1) := by
  have hb (m : ℕ) : (∑ j∈range m,amp j)≤1 := by
    have h : 0 < (order m:ℝ)-1 := by rw [cast_order]; nlinarith [Nat.cast_nonneg (α:=ℝ) m]
    rw [sum_amp]
    exact sub_le_self _ (one_div_nonneg.mpr h.le)
  have hs := summable_of_sum_range_le (fun j=>(amp_pos j).le) hb
  have H := hs.sum_add_tsum_nat_add n
  rw [sum_amp] at H
  linarith [hs.tsum_le_of_sum_range_le hb]
theorem sine_tail (n : ℕ) (x : ℝ) (hi : π/2*sin x=1-fourierSum x) :
    |(1-∑ j∈range n,amp j*cos (2*(j+1:ℝ)*x))-π/2*sin x|≤1/((order n:ℝ)-1) := by
  have hb (m : ℕ) : (∑ j∈range m,amp j)≤1 := by
    have h : 0 < (order m:ℝ)-1 := by rw [cast_order]; nlinarith [Nat.cast_nonneg (α:=ℝ) m]
    rw [sum_amp]
    exact sub_le_self _ (one_div_nonneg.mpr h.le)
  have hs := summable_of_sum_range_le (fun j=>(amp_pos j).le) hb
  let g := fun j : ℕ=>amp j*cos (2*(j+1:ℝ)*x)
  have ht (j : ℕ) : ‖g j‖≤amp j := by
    dsimp [g]; rw [abs_mul,abs_of_pos (amp_pos j)]
    exact mul_le_of_le_one_right (amp_pos j).le (abs_cos_le_one _)
  have hG : Summable g := hs.of_norm_bounded ht
  rw [hi,show fourierSum x=∑'j,g j from rfl,←hG.sum_add_tsum_nat_add n]
  change |1-(∑ j∈range n,g j)-(1-((∑ j∈range n,g j)+∑'j,g (j+n)))|≤_
  rw [show ∀ A B : ℝ,1-A-(1-(A+B))=B from fun A B=>by ring]
  have hJ : Summable (fun j=>g (j+n)) := (summable_nat_add_iff n).mpr hG
  have hA : Summable (fun j=>amp (j+n)) := (summable_nat_add_iff n).mpr hs
  exact ((norm_tsum_le_tsum_norm hJ.norm).trans (hJ.norm.tsum_le_tsum (fun j=>ht (j+n)) hA)).trans (amp_tail n)
theorem weight_error (n i : ℕ) (h0 : 0 < i) (hn : i < order n)
    (hs : π/2*sin (angle (order n) i)=1-fourierSum (angle (order n) i)) :
    |fejer n i-(π/(2*(order n:ℝ)))*sin (angle (order n) i)|≤
      2/((order n:ℝ)*((order n:ℝ)-1)) := by
  have hₚ : (0:ℝ)<order n := by exact_mod_cast order_pos n
  have hD : (0:ℝ)<(order n:ℝ)-1 := by rw [cast_order]; nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have hS := sine_tail n (angle (order n) i) hs
  have he : fejer n i-(π/(2*(order n:ℝ)))*sin (angle (order n) i) =
      ((1-oscillation n (order n) i-π/2*sin (angle (order n) i))-(-1:ℝ)^i/((order n:ℝ)-1))/(order n:ℝ) := by
    unfold fejer weight endpointFactor
    rw [ite_eq_right (fun h=>h.elim (fun h=>h0.ne' h) (fun h=>hn.ne h))]
    ring
  rw [he,abs_div,abs_of_pos hₚ]
  have hQ := abs_sub (1-oscillation n (order n) i-π/2*sin (angle (order n) i))
    ((-1:ℝ)^i/((order n:ℝ)-1))
  rw [abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_pos hD] at hQ
  refine (div_le_div_of_nonneg_right (hQ.trans (add_le_add_left hS _)) hₚ.le).trans_eq ?_
  rw [← add_div,div_div,mul_comm ((order n:ℝ)-1)]
  norm_num
end
end ColdStartV13.VisitFejerWeightError
#print axioms ColdStartV13.VisitFejerWeightError.weight_error
