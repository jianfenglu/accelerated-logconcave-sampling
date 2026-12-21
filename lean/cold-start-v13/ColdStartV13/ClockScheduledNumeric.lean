import ColdStartV13.VisitShift
import Mathlib.Analysis.Complex.Exponential

/-! An explicit polynomial clock parameter and top-jet budget for
the actual row scope in Appendix A. No angular or mixed jet estimate. -/
namespace ColdStartV13.ClockScheduledNumeric
open ColdStartV13.VisitShift
noncomputable section

def clockLambda (m : ℕ) : ℝ := 26000 * (m : ℝ)^3

private theorem product_le_one {x y : ℝ} (hx : x ≤ 1) (hy0 : 0 ≤ y) (hy : y ≤ 1) :
    x*y≤1 := ((mul_le_mul_of_nonneg_right hx hy0).trans_eq (one_mul y)).trans hy

/-- Appendix A clock smallness, from the actual visit-tree scope rather
than an independent analytic or numerical assumption. -/
theorem actual_clock_fast_scale {A K N : ℕ} (hK : 1 ≤ K) (hn : 2 ≤ Precision.n A K)
    (hA : 22 ≤ A) {r δ : ℝ} (row : VisitScales.InScope (Precision.q A K) N r δ) :
    Precision.a A K * (r*δ) ≤ (VisitScales.R (Precision.q A K) (r*δ)/2)^2 := by
  let q := Precision.q A K
  obtain ⟨hq,hq2,_⟩ := VisitScales.schedule_q hK hn
  obtain ⟨hr,_,hδ,hcap,_⟩ := row.bounds hq hq2
  have hq0 : 0 ≤ q := hq.le
  have hq1 : q ≤ 1 := le_trans hq2 (by norm_num)
  have hτ : 0 ≤ r*δ := mul_nonneg hr.le (by linarith)
  have hAq : q^A ≤ q^(16+6) := pow_le_pow_of_le_one hq0 hq1 hA
  have hR : q^2 ≤ VisitScales.R q (r*δ) := VisitScales.R_lower q (r*δ)
  have hh : q^2 ≤ 1/4 := by
    calc
      q^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ hq0 hq2 2
      _ = 1/4 := by norm_num
  change q^A * (r*δ) ≤ (VisitScales.R q (r*δ)/2)^2
  calc
    _ ≤ q^(16+6) * (q^16)⁻¹ :=
      mul_le_mul hAq (hcap.trans (VisitScales.cap_le hq)) hτ (by positivity)
    _ = q^6 := by
      rw [pow_add, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ hq.ne'), one_mul]
    _ = (q^2)^2 * q^2 := by ring
    _ ≤ (q^2)^2 * (1/4) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = (q^2/2)^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) 2

set_option maxHeartbeats 650000 in
/-- Exact parameters for `actual_scheduled_within_slice`. The top jet
has the explicit cap `√d * m^(45*m)` for `m=k₀+4`. -/
theorem actual_scheduled_clock_numeric {A K N : ℕ}
    (hK : 1 ≤ K) (hn : 2 ≤ Precision.n A K) (hA : 22 ≤ A)
    {r δ : ℝ} (row : VisitScales.InScope (Precision.q A K) N r δ)
    {m : ℕ} (hm : 2 ≤ m) (t θ : ℝ) (d : ℕ) :
    let a := Precision.a A K
    let R := VisitScales.R (Precision.q A K) (r*δ)
    let ρ := R/2
    let s := Real.sqrt (1-R^2)
    let h := r*radial t θ
    let G := Real.exp (a*r^2*s)
    let C := |δ/ρ^2| * (G*(16*a*r*s))
    let k := 2*m-1
    let D := 4*(16*(k:ℝ))*((k:ℝ)+1)*(1+G*(16*a*r^2*s))
    let lam := clockLambda m
    let B := Real.sqrt (d:ℝ)*(a*h*(3*Real.exp 1*C*lam^2)^m)
    64*(m:ℝ)≤lam ∧ D≤lam*(1/(2*(m:ℝ))) ∧
    0≤B ∧ B≤Real.sqrt (d:ℝ)*(m:ℝ)^(45*m) := by
  intro a R ρ s h G C k D lam B
  obtain ⟨hq,hq2,_⟩ := VisitScales.schedule_q hK hn
  obtain ⟨hr,hr1,hδ,hcap,_⟩ := row.bounds hq hq2
  have hδ0 : 0 < δ := by linarith
  obtain ⟨_,hR1,_⟩ := VisitScales.one_step hq hq2 (mul_pos hr hδ0) hcap
  have hR0 : 0 < R := VisitScales.R_pos hq _
  have hρ0 : 0 < ρ := by dsimp [ρ]; positivity
  have hρ2 : 0 < ρ^2 := by positivity
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg R])
  have ha0 : 0 ≤ a := (Precision.a_pos hK).le
  have ha1 : a ≤ 1 := pow_le_one₀ hq.le (hq2.trans (by norm_num))
  have hh0 : 0 ≤ h := mul_nonneg hr.le (Real.sqrt_nonneg _)
  have hh1 : h ≤ 1 := product_le_one hr1
    (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg t, sq_nonneg θ]))
  have hab : a*h ≤ 1 := product_le_one ha1 hh0 hh1
  have hab0 : 0 ≤ a*h := by positivity
  have hE0 : 0 ≤ a*r^2*s := by positivity
  have hE1 : a*r^2*s ≤ 1 := product_le_one
    (product_le_one ha1 (sq_nonneg r) (pow_le_one₀ hr.le hr1)) hs0 hs1
  have hG0 : 0 ≤ G := (Real.exp_pos _).le
  have hexp : Real.exp 1 ≤ 3 := by
    have hh := Real.exp_le_two_add_div_two_sub (x := 1) (by norm_num) (by norm_num)
    norm_num at hh
    exact hh
  have hG3 : G ≤ 3 := (Real.exp_le_exp.mpr hE1).trans hexp
  have hfast : a*(r*δ) ≤ ρ^2 := actual_clock_fast_scale hK hn hA row
  have hf1 : a*(r*δ)/ρ^2 ≤ 1 := (div_le_iff₀ hρ2).2 (by simpa only [one_mul] using hfast)
  have heC : C = (G*(16*s))*(a*(r*δ)/ρ^2) := by
    dsimp [C]
    rw [abs_of_pos (div_pos hδ0 hρ2)]
    ring
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hC48 : C ≤ 48 := by
    rw [heC]
    calc
      _ ≤ (G*(16*s))*1 := mul_le_mul_of_nonneg_left hf1 (by positivity)
      _ ≤ 3*16 := by
        rw [mul_one]
        exact mul_le_mul hG3 (by linarith) (by positivity) (by norm_num)
      _ = _ := by norm_num
  have hG48 : G*(16*a*r^2*s) ≤ 48 := by
    have H : G*(16*(a*r^2*s)) ≤ 3*16 :=
      mul_le_mul hG3 (by linarith) (by positivity) (by norm_num)
    linarith only [show G*(16*a*r^2*s) = G*(16*(a*r^2*s)) by ring, H]
  have hmR : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m:ℝ) := by linarith
  have hkR : (k:ℝ) ≤ 2*(m:ℝ) := by
    exact_mod_cast (show k ≤ 2*m by dsimp [k]; omega)
  have hk1R : (k:ℝ)+1 ≤ 2*(m:ℝ) := by
    exact_mod_cast (show k+1 ≤ 2*m by dsimp [k]; omega)
  have hD : D ≤ 12544*(m:ℝ)^2 := by
    have hcc : 0 ≤ 1+G*(16*a*r^2*s) := by positivity
    have hh : 4*(16*(k:ℝ))*((k:ℝ)+1) ≤ 4*(16*(2*(m:ℝ)))*(2*(m:ℝ)) :=
      mul_le_mul (by linarith) hk1R (by positivity) (by positivity)
    calc
      D ≤ (4*(16*(2*(m:ℝ)))*(2*(m:ℝ)))*49 :=
        mul_le_mul hh (by linarith) hcc (by positivity)
      _ = _ := by ring
  have hmp : (m:ℝ) ≤ (m:ℝ)^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℝ)≤m by linarith) (show 1≤3 by decide)
  have hL' : lam*(1/(2*(m:ℝ))) = 13000*(m:ℝ)^2 := by
    dsimp [lam,clockLambda]
    field_simp [hm0.ne']
    ring
  have hL0 : 0 ≤ lam := by dsimp [lam,clockLambda]; positivity
  have hbase : 3*Real.exp 1*C*lam^2 ≤ (m:ℝ)^45 := by
    have H1 : 3*Real.exp 1*C ≤ 9*48 :=
      mul_le_mul (by linarith only [hexp]) hC48 hC0 (by norm_num)
    have H2 : (2:ℝ)^39 ≤ (m:ℝ)^39 := pow_le_pow_left₀ (by norm_num) hmR 39
    calc
      _ ≤ (9*48)*lam^2 := mul_le_mul_of_nonneg_right H1 (by positivity)
      _ = ((9*48)*26000^2)*(m:ℝ)^6 := by dsimp [lam,clockLambda]; ring
      _ ≤ (2:ℝ)^39 * (m:ℝ)^6 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ (m:ℝ)^39 * (m:ℝ)^6 := mul_le_mul_of_nonneg_right H2 (by positivity)
      _ = _ := by rw [← pow_add]
  refine ⟨?_,?_,?_,?_⟩
  · dsimp [lam,clockLambda]
    linarith only [hmp,hm0]
  · rw [hL']
    exact hD.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  · dsimp [B]; positivity
  · dsimp [B]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    calc
      _ ≤ 1 * ((m:ℝ)^45)^m :=
        mul_le_mul hab (pow_le_pow_left₀ (by positivity) hbase m) (by positivity) zero_le_one
      _ = _ := by rw [one_mul,← pow_mul]

end
end ColdStartV13.ClockScheduledNumeric

#print axioms ColdStartV13.ClockScheduledNumeric.actual_clock_fast_scale
#print axioms ColdStartV13.ClockScheduledNumeric.actual_scheduled_clock_numeric
