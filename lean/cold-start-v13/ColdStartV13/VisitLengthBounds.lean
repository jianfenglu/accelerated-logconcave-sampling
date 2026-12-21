import ColdStartV13.VisitLengthHazard

/-!
# Interior and tail bounds of the length density

The exact derivative of the controller's interior length density is
bounded in terms of the inverse remaining squared radius. The cutoff
at 64L yields the two pointwise estimates used before (6.1).
-/

namespace ColdStartV13.VisitLengthBounds

open Real Set VisitLengthHazard

noncomputable section

def precision (x : ℝ) : ℝ := (1-x^2)⁻¹

def lengthDensity (x : ℝ) : ℝ := 64*x*precision x^2*exp (1-precision x)

def slopeFormula (x : ℝ) : ℝ :=
  (2048*precision x^2+8192*x^2*precision x^3-4096*x^2*precision x^4)*exp (1-precision x)

private theorem precision_denom_pos {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    0 < 1-x^2 := sub_pos.mpr (by simpa using pow_lt_pow_left₀ h1 h0 (by decide : 2 ≠ 0))

theorem precision_ge_one {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : 1 ≤ precision x := by
  unfold precision
  rw [← one_div,le_div_iff₀ (precision_denom_pos h0 h1)]
  nlinarith

theorem survivalX_eq_precision {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    survivalX x = exp (1-precision x) := by
  unfold survivalX precision
  congr 1
  field_simp [ne_of_gt (precision_denom_pos h0 h1)]
  ring

theorem interiorDensity_eq_lengthDensity {s : ℝ} (hs : s ∈ Ioo ((1/16:ℝ)/2) (1/16)) :
    interiorDensity (1/16) s = lengthDensity (lengthX (1/16) s) := by
  have hx := lengthX_interval (by norm_num : 0 < (1/16:ℝ)) hs
  rw [interiorDensity,survivalX_eq_precision hx.1.le hx.2]
  unfold hazardX lengthDensity precision
  field_simp [ne_of_gt (precision_denom_pos hx.1.le hx.2)]
  ring

private theorem precision_hasDerivAt {x : ℝ} (hx : 1-x^2 ≠ 0) :
    HasDerivAt precision (2*x*precision x^2) x := by
  have hA : HasDerivAt (fun r : ℝ => r^2) (2*x) x := by
    convert ((hasDerivAt_id x).pow 2) using 1
    · rfl
    · norm_num
  have hB : HasDerivAt (fun r : ℝ => 1-r^2) (-(2*x)) x := by
    convert ((hasDerivAt_const x (1:ℝ)).sub hA) using 1
    exact (zero_sub _).symm
  convert (hB.inv hx) using 1
  · rfl
  · unfold precision
    field_simp

private theorem lengthDensity_hasDerivAt {x : ℝ} (hx : 1-x^2 ≠ 0) :
    HasDerivAt lengthDensity (slopeFormula x/32) x := by
  have hP := precision_hasDerivAt hx
  have hR : HasDerivAt (fun r : ℝ => 1-precision r) (-(2*x*precision x^2)) x := by
    convert ((hasDerivAt_const x (1:ℝ)).sub hP) using 1
    exact (zero_sub _).symm
  have hX := (hasDerivAt_id x).const_mul (64:ℝ)
  have hD := (hX.mul (hP.pow 2)).mul hR.exp
  convert hD using 1
  · rfl
  · unfold slopeFormula
    simp only [Pi.pow_apply, Pi.mul_apply, id_eq]
    norm_num
    ring

theorem interiorDensity_deriv {s : ℝ} (hs : s ∈ Ioo ((1/16:ℝ)/2) (1/16)) :
    HasDerivAt (interiorDensity (1/16)) (slopeFormula (lengthX (1/16) s)) s := by
  have hx := lengthX_interval (by norm_num : 0 < (1/16:ℝ)) hs
  have hX : HasDerivAt (lengthX (1/16)) 32 s := by
    have hm := (hasDerivAt_id s).const_mul (2:ℝ)
    convert ((hm.div_const (1/16)).sub_const 1) using 1
    · rfl
    · norm_num
  have hc := (lengthDensity_hasDerivAt (ne_of_gt (precision_denom_pos hx.1.le hx.2))).comp s hX
  have hE : HasDerivAt (fun r => lengthDensity (lengthX (1/16) r)) (slopeFormula (lengthX (1/16) s)) s := by
    convert hc using 1
    · rfl
    · ring
  refine hE.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
  exact interiorDensity_eq_lengthDensity hr

private theorem pointwise_bound {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    lengthDensity x + |slopeFormula x| ≤ 14400*precision x^4*exp (1-precision x) := by
  let z := precision x
  have hz1 : 1 ≤ z := precision_ge_one h0 h1
  have hz : 0 ≤ z := by linarith
  have h2 : z^2 ≤ z^4 := pow_le_pow_right₀ hz1 (by decide)
  have h3 : z^3 ≤ z^4 := pow_le_pow_right₀ hz1 (by decide)
  have hxx : x^2 ≤ 1 := by simpa using pow_le_pow_left₀ h0 h1.le 2
  have ha : 64*x*z^2 ≤ 64*z^4 := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      (show x*z^2 ≤ z^4 from (mul_le_of_le_one_left (sq_nonneg _) h1.le).trans h2)
      (by norm_num : 0 ≤ (64:ℝ)))
  have hb : 2048*z^2 ≤ 2048*z^4 := by gcongr
  have hc : 8192*x^2*z^3 ≤ 8192*z^4 := by
    calc
      _ = 8192*(x^2*z^3) := by ring
      _ ≤ 8192*(1*z^4) := by gcongr
      _ = _ := by ring
  have hd : 4096*x^2*z^4 ≤ 4096*z^4 := by
    calc
      _ = 4096*(x^2*z^4) := by ring
      _ ≤ 4096*(1*z^4) := by gcongr
      _ = _ := by ring
  have hT :
      |2048*z^2+8192*x^2*z^3-4096*x^2*z^4| ≤ 14336*z^4 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ 2048*z^2+8192*x^2*z^3),
        abs_of_nonneg (by positivity : 0 ≤ 4096*x^2*z^4)]
    linarith
  change (64*x*z^2)*exp (1-z)+
      |(2048*z^2+8192*x^2*z^3-4096*x^2*z^4)*exp (1-z)| ≤ _
  rw [abs_mul,abs_of_nonneg (exp_pos _).le,← add_mul]
  exact mul_le_mul_of_nonneg_right (by change _ ≤ 14400*z^4; linarith) (exp_pos _).le

theorem cutoff_density_slope {s L : ℝ} (hs : s ∈ Ioo ((1/16:ℝ)/2) (1/16))
    (hL : precision (lengthX (1/16) s) ≤ 64*L) :
    interiorDensity (1/16) s + |deriv (interiorDensity (1/16)) s| ≤
      14400*(64*L)^4*survivalX (lengthX (1/16) s) := by
  have hx := lengthX_interval (by norm_num : 0 < (1/16:ℝ)) hs
  rw [interiorDensity_eq_lengthDensity hs,(interiorDensity_deriv hs).deriv,
    survivalX_eq_precision hx.1.le hx.2]
  refine (pointwise_bound hx.1.le hx.2).trans ?_
  have hz := precision_ge_one hx.1.le hx.2
  gcongr

private theorem exp_dominates_fourth {z : ℝ} (hz : 0 ≤ z) :
    z^4*exp (1-z) ≤ 384*exp 1*exp (-z/2) := by
  have h := pow_div_factorial_le_exp (z/2) (show 0 ≤ z/2 by positivity) 4
  have h' : z^4 ≤ 384*exp (z/2) := by
    norm_num [Nat.factorial] at h
    linear_combination 384*h
  calc
    _ ≤ (384*exp (z/2))*exp (1-z) := mul_le_mul_of_nonneg_right h' (exp_pos _).le
    _ = _ := by
      rw [mul_assoc,← Real.exp_add,mul_assoc,← Real.exp_add]
      congr 2
      ring

theorem tail_density_slope {s L : ℝ} (hs : s ∈ Ioo ((1/16:ℝ)/2) (1/16))
    (hL : 0 ≤ L) (hT : 64*L ≤ precision (lengthX (1/16) s)) :
    interiorDensity (1/16) s + |deriv (interiorDensity (1/16)) s| ≤
      5529600*exp 1*exp (-32*L) := by
  have hx := lengthX_interval (by norm_num : 0 < (1/16:ℝ)) hs
  rw [interiorDensity_eq_lengthDensity hs,(interiorDensity_deriv hs).deriv]
  refine (pointwise_bound hx.1.le hx.2).trans ?_
  let z := precision (lengthX (1/16) s)
  calc
    14400*z^4*exp (1-z) ≤ 14400*(384*exp 1*exp (-z/2)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (exp_dominates_fourth (z:=z)
        (by dsimp [z]; linarith [precision_ge_one hx.1.le hx.2])) (by norm_num)
    _ = 5529600*exp 1*exp (-z/2) := by ring
    _ ≤ _ := by
      gcongr
      linarith

theorem tail_density_slope_dyadic {s L : ℝ}
    (hs : s ∈ Ioo ((1/16:ℝ)/2) (1/16))
    (hL : 0 ≤ L) (hT : 64*L ≤ precision (lengthX (1/16) s)) :
    interiorDensity (1/16) s + |deriv (interiorDensity (1/16)) s| ≤
      5529600*exp 1*(2:ℝ)^(-30*L) := by
  refine (tail_density_slope hs hL hT).trans ?_
  rw [rpow_def_of_pos (by norm_num : 0 < (2:ℝ))]
  have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))
  norm_num at h
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr h) hL]

end
end ColdStartV13.VisitLengthBounds
