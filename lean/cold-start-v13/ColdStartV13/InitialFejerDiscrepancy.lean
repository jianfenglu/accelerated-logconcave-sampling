import ColdStartV13.InitialFejerDensity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Uniform exact fixed-interval discrepancy of the source Fejér
initial clock. -/
namespace ColdStartV13.InitialFejerDiscrepancy
open Finset Set MeasureTheory
open ColdStartV13.Quadrature ColdStartV13.QuadratureTail ColdStartV13.QuadratureError
open ColdStartV13.InitialFejerDensity
noncomputable section

private theorem angle_mem {N i : ℕ} (hN : 0<N) (hi : i≤N) :
    angle N i∈Icc (0:ℝ) Real.pi := by
  have hNr : (0:ℝ)<N := by exact_mod_cast hN
  refine ⟨by unfold angle; positivity,?_⟩
  unfold angle
  rw [div_le_iff₀ hNr,mul_comm Real.pi]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) Real.pi_pos.le

private theorem angle_mono {N i j : ℕ} (hN : 0<N) (hij : i≤j) :
    angle N i≤angle N j := by
  unfold angle
  gcongr

private theorem node_mono {N i j : ℕ} (hN : 0<N) (hij : i≤j) (hj : j≤N) :
    node N i≤node N j := by
  have hc := Real.strictAntiOn_cos.antitoneOn (angle_mem hN (hij.trans hj))
    (angle_mem hN hj) (angle_mono hN hij)
  unfold node
  linarith

private theorem angle_gap {N : ℕ} (j : ℕ) :
    angle N (j+1)-angle N j=Real.pi/N := by
  simp only [angle,Nat.cast_add,Nat.cast_one]
  ring

private theorem node_gap_le {N : ℕ} (_hN : 0<N) (j : ℕ) :
    node N (j+1)-node N j≤Real.pi/(2*N) := by
  have he := Real.abs_cos_sub_cos_le (angle N j) (angle N (j+1))
  rw [abs_sub_comm (angle N j) _,angle_gap,
    abs_of_nonneg (div_nonneg Real.pi_pos.le (Nat.cast_nonneg N))] at he
  have hh := (le_abs_self _).trans he
  unfold node
  calc
    _ = (Real.cos (angle N j)-Real.cos (angle N (j+1)))/2 := by ring
    _ ≤ (Real.pi/N)/2 := by linarith
    _ = _ := by ring

/-- The source preceding clock spacing approximates its right-hand
nodal sine density with a quadratic gap error. -/
theorem spacing_sine_error {N : ℕ} (hN : 0<N) (j : ℕ) :
    |node N (j+1)-node N j-(Real.pi/2)*Real.sin (angle N (j+1))/(N:ℝ)|≤
      Real.pi^2/(2*(N:ℝ)^2) := by
  let a := angle N j
  let b := angle N (j+1)
  let f := fun t : ℝ => Real.sin t/2
  have hg : b-a=Real.pi/N := angle_gap j
  have hab : a≤b := angle_mono hN (Nat.le_succ _)
  have hfc : Continuous f := Real.continuous_sin.div_const 2
  have hI : (∫ t in a..b, f t)=node N (j+1)-node N j :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => shiftedNode_hasDerivAt t) (hfc.intervalIntegrable _ _)
  have hConst : (∫ _t in a..b, f b)=(Real.pi/2)*Real.sin b/(N:ℝ) := by
    rw [intervalIntegral.integral_const,smul_eq_mul,hg]
    dsimp [f]
    ring
  have hval : (∫ t in a..b, f t-f b) =
      node N (j+1)-node N j-(Real.pi/2)*Real.sin (angle N (j+1))/(N:ℝ) := by
    rw [intervalIntegral.integral_sub (hfc.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),hI,hConst]
  rw [← hval,← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=a) (b:=b) (C:=(b-a)/2) (f:=fun t => f t-f b) (fun t ht => by
        rw [uIoc_of_le hab] at ht
        rw [Real.norm_eq_abs,show f t-f b=(Real.sin t-Real.sin b)/2 by unfold f; ring,
          abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
        have ht' := Real.abs_sin_sub_sin_le t b
        rw [abs_of_nonpos (sub_nonpos.mpr ht.2),neg_sub] at ht'
        linarith [ht.1.le])
  rw [abs_of_nonneg (sub_nonneg.mpr hab),hg] at h
  exact h.trans_eq (by ring)

private theorem fejer_gap_error (n j : ℕ) (hj : j+1≤order n) :
    |fejer n (j+1)-(node (order n) (j+1)-node (order n) j)|≤
      (4+Real.pi^2/2)/(order n:ℝ)^2 := by
  let N := (order n:ℝ)
  let u := (Real.pi/2)*Real.sin (angle (order n) (j+1))/N
  have hN : 2≤N := by dsimp [N]; exact_mod_cast order_ge_two n
  have hN0 : 0<N := by linarith
  have h₁ := fejer_sine_error n (j+1) hj
  have h₂ := spacing_sine_error (order_pos n) j
  have h₃ : 2/(N*(N-1))≤4/N^2 :=
    (div_le_div_iff₀ (mul_pos hN0 (by linarith)) (sq_pos_of_pos hN0)).2 (by nlinarith)
  have hd := abs_sub_le (fejer n (j+1)) u (node (order n) (j+1)-node (order n) j)
  change |fejer n (j+1)-u|≤2/(N*(N-1)) at h₁
  change |node (order n) (j+1)-node (order n) j-u|≤Real.pi^2/(2*N^2) at h₂
  rw [abs_sub_comm u] at hd
  calc
    _ ≤ _ := hd
    _ ≤ 4/N^2+Real.pi^2/(2*N^2) := add_le_add (h₁.trans h₃) h₂
    _ = _ := by ring

private theorem sum_node_gaps (N k : ℕ) :
    (∑ j ∈ range k, (node N (j+1)-node N j))=node N k := by
  induction k with
  | zero => simp [node,angle]
  | succ k ih => rw [sum_range_succ,ih]; ring

theorem cumulative_at_node (n k : ℕ) (hk : k≤order n) :
    |(∑ i ∈ range (k+1), fejer n i)-node (order n) k|≤
      (4+Real.pi^2/2)/(order n:ℝ) := by
  let N := (order n:ℝ)
  let C := 4+Real.pi^2/2
  have hN : 0<N := by dsimp [N]; exact_mod_cast order_pos n
  have hC : 0≤C := by positivity
  rw [sum_range_succ', (fejer_endpoint_zero n).1, add_zero, ← sum_node_gaps (order n) k,
    ← sum_sub_distrib,← Real.norm_eq_abs]
  calc
    _ ≤ ∑ j ∈ range k, ‖fejer n (j+1)-(node (order n) (j+1)-node (order n) j)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j ∈ range k, C/N^2 := by
      refine sum_le_sum fun j hj => ?_
      rw [Real.norm_eq_abs]
      exact fejer_gap_error n j (by have := mem_range.mp hj; omega)
    _ ≤ C/N := by
      rw [sum_const,card_range,nsmul_eq_mul]
      have hk' : (k:ℝ)≤N := by dsimp [N]; exact_mod_cast hk
      calc
        _ ≤ N*(C/N^2) := mul_le_mul_of_nonneg_right hk' (by positivity)
        _ = _ := by field_simp [hN.ne']

/-- Exactly the manuscript's cumulative mass on the interval [0,c],
with absolute error ≤ (4+π²/2+π/2)c/N. The padded endpoint
zero weights do not change the interior Fejér measure. -/
theorem fejer_initial_discrepancy (n : ℕ) {c t : ℝ}
    (hc : 0<c) (ht : t∈Icc (0:ℝ) c) :
    |(∑ i ∈ range (order n+1), if c*node (order n) i≤t then
        c*fejer n i else 0)-t|≤
      (4+Real.pi^2/2+Real.pi/2)*c/(order n:ℝ) := by
  classical
  let N := order n
  let H := fun i => c*node N i≤t
  let k := Nat.findGreatest H N
  have hk : k≤N := Nat.findGreatest_le _
  have h0 : H 0 := by simpa [H,node,angle] using ht.1
  have hh : H k := Nat.findGreatest_spec (Nat.zero_le _) h0
  have hI (i : ℕ) (hi : i≤N) : H i ↔ i≤k := by
    refine ⟨fun hh => ?_,fun hi' => ?_⟩
    · by_contra! hki
      exact (Nat.findGreatest_is_greatest hki hi) hh
    · exact (mul_le_mul_of_nonneg_left (node_mono (order_pos n) hi' hk) hc.le).trans hh
  have hs : (∑ i ∈ range (N+1), if H i then c*fejer n i else 0)=
      ∑ i ∈ range (k+1), c*fejer n i := by
    have he : (∑ i ∈ range (k+1), if H i then c*fejer n i else 0) =
        ∑ i ∈ range (k+1), c*fejer n i := by
      apply sum_congr rfl
      intro i hi
      have hi' : i≤k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [ite_eq_left ((hI i (hi'.trans hk)).mpr hi')]
    rw [← he]
    symm
    refine sum_subset (range_mono (Nat.succ_le_succ hk)) ?_
    intro i hi hn
    have hi' : i≤N := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hn' : ¬i≤k := fun hh => hn (Finset.mem_range.mpr (Nat.lt_succ_of_le hh))
    rw [ite_eq_right ((hI i hi').not.mpr hn')]
  have hN : (0:ℝ)<N := by exact_mod_cast order_pos n
  have hgap : |c*node N k-t|≤c*Real.pi/(2*N) := by
    rw [abs_of_nonpos (sub_nonpos.mpr hh),neg_sub]
    rcases hk.eq_or_lt with h|h
    · have hLast : node N N=1 := by
        unfold node angle
        rw [mul_div_cancel_left₀ _ hN.ne',Real.cos_pi]
        norm_num
      rw [h,hLast,mul_one]
      exact (sub_nonpos.mpr ht.2).trans (by positivity)
    · have hnext := Nat.findGreatest_is_greatest (show k<k+1 by omega)
        (show k+1≤N by omega)
      have ht' : t<c*node N (k+1) := lt_of_not_ge hnext
      calc
        _ ≤ c*(node N (k+1)-node N k) := by linarith
        _ ≤ c*(Real.pi/(2*N)) :=
          mul_le_mul_of_nonneg_left (node_gap_le (order_pos n) k) hc.le
        _ = _ := by ring
  change |(∑ i ∈ range (N+1), if H i then c*fejer n i else 0)-t|≤_
  rw [hs,← mul_sum]
  have har : |c*(∑ i ∈ range (k+1), fejer n i)-c*node N k|≤
      c*((4+Real.pi^2/2)/(N:ℝ)) := by
    rw [← mul_sub,abs_mul,abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left (cumulative_at_node n k hk) hc.le
  exact ((abs_sub_le _ (c*node N k) _).trans (add_le_add har hgap)).trans_eq (by ring)

/-- The first interior source root is already at least c/N²; this
holds pointwise for every nonzero clock index, more strongly as (i/N)². -/
theorem initial_node_lower {N i : ℕ} (hN : 0<N) (hi : i≤N) {c : ℝ} (hc : 0≤c) :
    c*((i:ℝ)/N)^2≤c*node N i := by
  let θ := angle N i/2
  have hθ := angle_mem hN hi
  have hs := Real.mul_le_sin (x:=θ) (by dsimp [θ]; linarith [hθ.1])
    (by dsimp [θ]; linarith [hθ.2])
  have hEq : (2/Real.pi)*θ=(i:ℝ)/N := by
    unfold θ angle
    field_simp [Real.pi_ne_zero]
  rw [hEq] at hs
  have hn : node N i=(Real.sin θ)^2 := by
    unfold node
    rw [show angle N i=2*θ by unfold θ; ring, Real.cos_two_mul']
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [hn]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 2) hc

end
end ColdStartV13.InitialFejerDiscrepancy

#print axioms ColdStartV13.InitialFejerDiscrepancy.spacing_sine_error
#print axioms ColdStartV13.InitialFejerDiscrepancy.fejer_initial_discrepancy
#print axioms ColdStartV13.InitialFejerDiscrepancy.initial_node_lower
