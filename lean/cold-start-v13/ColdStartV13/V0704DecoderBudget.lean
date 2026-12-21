import ColdStartV13.V0704ExactDecoderPath
import ColdStartV13.VisitScheduledAccuracy

/-! Payment of the three actual terminal decoder costs in the original
ε₀(√d+|X|) units, at its true first-leaf radius. -/
namespace ColdStartV13.V0704DecoderBudget
open V0704ExactDecoderPath
noncomputable section

theorem terminal_estimate (p k d : ℕ) {q a x m : ℝ} (hq : 0<q) (hQ : q≤1/2)
    (hk : 16≤k) (h4 : 4∣k) (hd : 1≤d) (ha : 0≤a) (ha1 : a≤1) (hx : 0≤x)
    (hm : m≤((q^4)⁻¹*(1+x+2*Real.sqrt (d:ℝ)))^2) :
    let e := q^(k/4)
    let n := k/2-1
    let r := rayRadius p q n
    let M := 1+x+2*Real.sqrt (d:ℝ)
    (e^3*M+Real.sqrt (2*r^2*(d:ℝ)+r^4*a^2*m)+((n:ℝ)+1)*e^8)/(2*e)+
      e*Real.sqrt ((1+a)*(d:ℝ))/2≤4*e*(Real.sqrt (d:ℝ)+x) := by
  intro e n r M
  let D := Real.sqrt (d:ℝ)
  let S := D+x
  have hD : 1≤D := Real.one_le_sqrt.mpr (by exact_mod_cast hd)
  have hS : 0≤S := by unfold S;linarith
  have hM : 0≤M := by unfold M;positivity
  have hDn : D^2=(d:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hq1 : q≤1 := hQ.trans (by norm_num)
  have he : 0<e := pow_pos hq _
  have he1 : e≤1/2 := (pow_le_pow_of_le_one hq.le hq1 (show 1≤k/4 by omega)).trans
    (by simpa only [pow_one] using hQ)
  have ek : e^4=q^k := by rw [show e=q^(k/4) from rfl,←pow_mul,Nat.div_mul_cancel h4]
  have en : 2*n+2=k := by obtain ⟨j,hj⟩ := h4;dsimp only [n];omega
  have hroot : Real.sqrt (1-firstGain p^2)≤1 := Real.sqrt_le_one.mpr (by nlinarith only [sq_nonneg (firstGain p)])
  have hr0 : 0≤r := by unfold r rayRadius;positivity
  have hr : r≤q^(2*n) := by
    rw [pow_mul]
    exact (mul_le_mul_of_nonneg_right hroot (pow_nonneg (sq_nonneg q) _)).trans_eq (one_mul _)
  have hr3 : r≤e^3 := by
    change r≤(q^(k/4))^3
    rw [←pow_mul]
    exact hr.trans (pow_le_pow_of_le_one hq.le hq1 (by omega))
  have hr4 : r≤q^4 := hr.trans (pow_le_pow_of_le_one hq.le hq1 (by omega))
  have hmul : r*(q^4)⁻¹≤1 := by
    simpa only [mul_inv_cancel₀ (pow_pos hq 4).ne'] using
      mul_le_mul_of_nonneg_right hr4 (inv_nonneg.mpr (pow_nonneg hq.le 4))
  have hA : r^2*a*((q^4)⁻¹*M)≤r*M := by
    calc
      _ = ((r*(q^4)⁻¹)*a)*(r*M) := by ring
      _ ≤ 1*(r*M) := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hmul ha).trans (by simpa only [one_mul] using ha1))
        (mul_nonneg hr0 hM)
      _ = _ := one_mul _
  have hVar : r^4*a^2*m≤(r*M)^2 := by
    calc
      _ ≤ r^4*a^2*((q^4)⁻¹*M)^2 := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = (r^2*a*((q^4)⁻¹*M))^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hA 2
  have hstd : Real.sqrt (2*r^2*(d:ℝ)+r^4*a^2*m)≤e^3*(2*D+M) := by
    refine (Real.sqrt_le_iff.mpr ⟨(by positivity : 0≤r*(2*D+M)),?_⟩).trans
      (mul_le_mul_of_nonneg_right hr3 (by positivity))
    rw [←hDn]
    nlinarith only [hVar,sq_nonneg (r*D),mul_nonneg (mul_nonneg (sq_nonneg r) (by linarith : 0≤D)) hM]
  have hn : n+1≤k := by omega
  have hb := VisitScheduledAccuracy.all_clock_residuals_le_one hq hQ hn
  push_cast at hb
  have hPath : ((n:ℝ)+1)*e^8≤e^3 := by
    calc
      _ = (((n:ℝ)+1)*q^k)*e^4 := by rw [←ek];ring
      _ ≤ e^4 := (mul_le_mul_of_nonneg_right hb (pow_nonneg he.le 4)).trans_eq (one_mul _)
      _ ≤ _ := pow_le_pow_of_le_one he.le (he1.trans (by norm_num)) (by omega)
  have hBlur : Real.sqrt ((1+a)*(d:ℝ))≤2*D := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have h := mul_le_mul_of_nonneg_right (by linarith only [ha1] : 1+a≤4) (Nat.cast_nonneg d)
    nlinarith only [h,hDn]
  have hSum : M+(2*D+M)+1≤9*S := by
    change (1+x+2*D)+(2*D+(1+x+2*D))+1≤9*(D+x)
    linarith
  have hTop : e^3*M+Real.sqrt (2*r^2*(d:ℝ)+r^4*a^2*m)+((n:ℝ)+1)*e^8≤e^3*(9*S) := by
    calc
      _ ≤ e^3*M+e^3*(2*D+M)+e^3 := add_le_add (add_le_add le_rfl hstd) hPath
      _ = e^3*(M+(2*D+M)+1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hSum (pow_nonneg he.le _)
  have hDiv : (e^3*(9*S))/(2*e)≤3*e*S := by
    apply (div_le_iff₀ (by positivity : 0<2*e)).mpr
    have h := mul_le_mul_of_nonneg_right he1 (by positivity : 0≤e^2*S)
    nlinarith only [h,mul_nonneg (sq_nonneg e) hS]
  have hs : D≤S := le_add_of_nonneg_right hx
  have hE := mul_le_mul_of_nonneg_left (hBlur.trans (mul_le_mul_of_nonneg_left hs (by norm_num))) he.le
  refine (add_le_add ((div_le_div_of_nonneg_right hTop (by positivity)).trans hDiv)
    (div_le_div_of_nonneg_right hE (by norm_num : 0≤(2:ℝ)))).trans_eq ?_
  change 3*e*S+e*(2*S)/2=4*e*S
  ring

end
end ColdStartV13.V0704DecoderBudget
#print axioms ColdStartV13.V0704DecoderBudget.terminal_estimate
