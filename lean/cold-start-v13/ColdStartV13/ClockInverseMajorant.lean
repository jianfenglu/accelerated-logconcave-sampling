import ColdStartV13.ClockDivergenceSobolev

/-! Geometric majorant for the normalized Leibniz recurrence of
a matrix inverse. No complex enlargement of the physical input
domain is used. -/
namespace ColdStartV13.ClockInverseMajorant
open Finset

private theorem powered_sum_le (x : ℝ) (hx : 0≤x) (hx₂ : x≤1/2) (n : ℕ) :
    (∑ i ∈ range n, x^i)≤2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ',← mul_sum,pow_zero]
    have h := mul_le_mul_of_nonneg_left ih hx
    linarith only [h,hx₂]

/-- If B supplies the coefficient bound for the nonconstant part
of J and G bounds J⁻¹, the normalized inverse recurrence closes
with the explicit coefficient base 2K(1+GB). -/
theorem inverse_geometric_cap (v : ℕ→ℝ) {G B K : ℝ}
    (hG : 0≤G) (hB : 0≤B) (hK : 0<K) (h0 : v 0≤G)
    (hV : ∀ n, v (n+1)≤G*B*∑ j ∈ range (n+1),K^(j+1)*v (n-j)) :
    ∀ n,v n≤G*(2*K*(1+G*B))^n := by
  let L := 2*K*(1+G*B)
  let q := K/L
  have hGB : 0≤G*B := mul_nonneg hG hB
  have hL : 0<L := by dsimp [L]; positivity
  have hq : 0≤q := div_nonneg hK.le hL.le
  have hq' : q≤1/2 := by
    dsimp [q,L]
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_nonneg hK.le hGB]
  have hqG : 2*(G*B)*q≤1 := by
    dsimp [q,L]
    rw [← mul_div_assoc,div_le_one (by positivity)]
    nlinarith only [hK]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa using h0
    | succ n =>
      have hterm (j : ℕ) (hj : j∈range (n+1)) :
          K^(j+1)*v (n-j)≤G*L^(n+1)*q^(j+1) := by
        have hI : v (n-j) ≤ G*L^(n-j) := ih (n-j) (by omega)
        refine (mul_le_mul_of_nonneg_left hI (pow_nonneg hK.le _)).trans_eq ?_
        have hJ := mem_range.mp hj
        have hE : n+1=(j+1)+(n-j) := by omega
        rw [hE,pow_add]
        have hKq : L*q=K := by dsimp [q]; field_simp
        nth_rw 1 [← hKq]
        rw [mul_pow, ← hKq]
        ring
      have hs : (∑ j∈range (n+1),q^(j+1))≤2*q := by
        simp_rw [pow_succ',← mul_sum]
        simpa only [mul_comm q 2] using mul_le_mul_of_nonneg_left (powered_sum_le q hq hq' (n+1)) hq
      calc
        _ ≤ G*B*∑ j ∈ range (n+1),K^(j+1)*v (n-j) := hV n
        _ ≤ G*B*∑ j ∈ range (n+1),G*L^(n+1)*q^(j+1) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hterm) hGB
        _ ≤ G*L^(n+1) := by
          rw [← mul_sum]
          have hW := mul_le_mul_of_nonneg_left hs (mul_nonneg hGB (mul_nonneg hG (pow_nonneg hL.le (n+1))))
          have hZ := mul_le_mul_of_nonneg_right hqG (mul_nonneg hG (pow_nonneg hL.le (n+1)))
          nlinarith only [hW,hZ]
        _ = _ := rfl

end ColdStartV13.ClockInverseMajorant
#print axioms ColdStartV13.ClockInverseMajorant.inverse_geometric_cap
