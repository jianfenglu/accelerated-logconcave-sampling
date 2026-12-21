import ColdStartV13.RoundingController

/-!
# Comparison-only public cap for zero-noise rounding

Start at 1, double until the threshold is reached, and use the first
successful integer. Logarithms occur only in the correctness and cost
certificates; none are needed to compute the cap.
-/

namespace ColdStartV13.RoundingDyadicCap

open Set InnerProductSpace Metric MeasureTheory
open ColdStartV13.ProxEllipsoid ColdStartV13.RoundingController ColdStartV13.RoundingMidpoints
open scoped RealInnerProductSpace NNReal

noncomputable section

theorem pow_two_unbounded (x : ℝ) : ∃ n : ℕ, x ≤ (2:ℝ)^n := by
  obtain ⟨n,hn⟩ := exists_nat_gt x
  have h (k : ℕ) : k ≤ 2^k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      have h' : 1 ≤ 2^k := Nat.one_le_two_pow
      omega
  exact ⟨n,hn.le.trans (by exact_mod_cast h n)⟩

def firstDyadic (x : ℝ) : ℕ := Nat.find (pow_two_unbounded x)

theorem firstDyadic_spec (x : ℝ) :
    x ≤ (2:ℝ)^firstDyadic x ∧ ∀ j < firstDyadic x, (2:ℝ)^j < x := by
  refine ⟨Nat.find_spec (pow_two_unbounded x),?_⟩
  intro j hj
  exact lt_of_not_ge (Nat.find_min (pow_two_unbounded x) hj)

theorem firstDyadic_upper {x : ℝ} (hx : 1 ≤ x) :
    (firstDyadic x : ℝ) ≤ Real.log x/Real.log 2+1 := by
  let y := Real.log x/Real.log 2
  let k := ⌈y⌉₊
  have hL : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hy : 0 ≤ y := div_nonneg (Real.log_nonneg hx) hL.le
  have hyk : y ≤ (k:ℝ) := Nat.le_ceil _
  have hmul := (div_le_iff₀ hL).1 hyk
  have hk : x ≤ (2:ℝ)^k := by
    have h' := Real.exp_le_exp.mpr hmul
    rwa [Real.exp_log hx0,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)] at h'
  have hh := Nat.find_min' (pow_two_unbounded x) hk
  have hh' : (firstDyadic x : ℝ) ≤ k := by unfold firstDyadic; exact_mod_cast hh
  exact hh'.trans (Nat.ceil_lt_add_one hy).le

def publicRoundLimit (d : ℕ) (κ : ℝ) : ℕ :=
  2+8*d^2*firstDyadic (8*Real.sqrt κ)

theorem publicRoundLimit_sufficient (d : ℕ) {κ : ℝ} (hκ : 1 ≤ κ) :
    8*(d:ℝ)^2*Real.log (8*Real.sqrt κ) < (publicRoundLimit d κ : ℝ) := by
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  let x := 8*Real.sqrt κ
  have hx : 0 < x := by unfold x; positivity
  have hh := Real.log_le_log hx (firstDyadic_spec x).1
  rw [Real.log_pow] at hh
  have hL : Real.log (2:ℝ) ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have he (j : ℕ) : (j:ℝ)*Real.log 2 ≤ j := mul_le_of_le_one_right (Nat.cast_nonneg _) hL
  have hlog := hh.trans (he (firstDyadic x))
  have hh' := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 8*(d:ℝ)^2 by positivity)
  change 8*(d:ℝ)^2*Real.log x < ((2+8*d^2*firstDyadic x : ℕ):ℝ)
  push_cast
  linarith only [hh']

theorem publicRoundLimit_cost (d : ℕ) {κ : ℝ} (hκ : 1 ≤ κ) :
    (publicRoundLimit d κ : ℝ) ≤ 2+8*(d:ℝ)^2*(Real.log (8*Real.sqrt κ)/Real.log 2+1) := by
  have hx : 1 ≤ 8*Real.sqrt κ := by
    have h := Real.sqrt_le_sqrt hκ
    rw [Real.sqrt_one] at h
    linarith
  have h := firstDyadic_upper hx
  unfold publicRoundLimit
  push_cast
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (show 0 ≤ 8*(d:ℝ)^2 by positivity))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

/-- The exact normalized rounding controller succeeds at the public
comparison-only cap. -/
theorem dyadic_normalized_rounding {F : E → ℝ} (hF : StrongConvexOn univ 1 F)
    (hD : Differentiable ℝ F) (h0 : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    {κ : ℝ≥0} (hκ : 1 ≤ κ) (hG : LipschitzWith κ (gradient F))
    (hd : 1 ≤ Module.finrank ℝ E) :
    let n := publicRoundLimit (Module.finrank ℝ E) κ
    let out := search (gradient F) n (Ellipsoid.start 2)
    out.1 ≤ 2*(Module.finrank ℝ E)*n ∧
    ∃ S : Ellipsoid E, out.2 = some S ∧ 0 < S.det ∧ sublevel F ⊆ S.region ∧
      ∀ x, ‖x‖ ≤ 1 → F (innerCenter S+innerFactor S x) ≤ 1 := by
  intro n out
  let d : ℝ := Module.finrank ℝ E
  let r : ℝ := 1/(4*Real.sqrt κ)
  let S : Ellipsoid E := Ellipsoid.start 2
  have hd0 : 0 < d := by unfold d; exact_mod_cast (zero_lt_one.trans_le hd)
  have hκ0 : 0 < (κ:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hκ)
  have hr : 0 < r := by unfold r; positivity
  have hS : 0 < S.det := by unfold S; rw [Ellipsoid.start_det]; positivity
  have ⟨hBall,hOuter⟩ := initial_ball_certificates hF hD h0 hn hκ hG
  have hK : sublevel F ⊆ S.region := by
    unfold S
    rw [Ellipsoid.start_region (by norm_num : (0:ℝ) < 2)]
    exact hOuter.trans (closedBall_subset_closedBall ((Real.sqrt_le_iff).2 (by norm_num)))
  have hCv := strongConvexOn_zero.mp (hF.mono (by norm_num))
  refine ⟨search_cost (gradient F) n S,?_⟩
  cases hOut : (search (gradient F) n S).2 with
  | some S' => exact ⟨S',rfl,search_success hCv hD h0 hn hd n S S' hS hK hOut⟩
  | none =>
    exfalso
    have hfail := search_failure_det hCv hD hn hd hr hBall n S hS hK hOut
    unfold S at hfail
    rw [Ellipsoid.start_det] at hfail
    have hh := Real.log_le_log (pow_pos hr _) hfail
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,Real.log_exp] at hh
    change d*Real.log r ≤ d*Real.log 2+(n:ℝ)*(-(1/(8*d))) at hh
    have hN : 8*d^2*Real.log (8*Real.sqrt κ) < (n:ℝ) :=
      publicRoundLimit_sufficient _ (by exact_mod_cast hκ)
    have he : 2/r = 8*Real.sqrt κ := by unfold r; rw [div_div_eq_mul_div,div_one]; ring
    have hh' := (lt_div_iff₀ (show 0 < 8*d by positivity)).2 (show
      d*Real.log (8*Real.sqrt κ)*(8*d) < (n:ℝ) by
        convert hN using 1
        ring)
    rw [← he,Real.log_div (by norm_num) hr.ne'] at hh'
    rw [show -(1/(8*d)) = -(8*d)⁻¹ by simp] at hh
    rw [div_eq_inv_mul] at hh'
    nlinarith only [hh,hh']

end
end ColdStartV13.RoundingDyadicCap
