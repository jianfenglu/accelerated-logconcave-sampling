import ColdStartV13.Precision
import ColdStartV13.ComparisonTableBounds
import Mathlib.Tactic.GCongr

namespace ColdStartV13.VisitInitialNeumannDyadic
open ColdStartV13.Precision ColdStartV13.ComparisonTableBounds
open scoped NNReal
noncomputable section

private theorem schedule_arithmetic (L : ℕ) (hL : 12≤L) :
    100*L+10≤2^L := by
  induction L, hL using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    omega

/-- Initial-clock inverse tail after the genuine Gaussian regression
price. This is exact dyadic arithmetic, independent of any p-side
uniform posterior law. Bound constants include the 2 bound on the
actual inverse, and true posterior quadratic contraction price 3pd. -/
theorem inverse_tail {L d : ℕ} (hL : 12≤L) (hd : d≤2^L)
    {p : ℝ} (_hp₀ : 0≤p) (hp : p≤100*(L:ℝ)+10) :
    2*(1/256:ℝ)^L*(3*p*(d:ℝ))≤(((2:ℝ)^L)⁻¹)^4 := by
  let Z := (2:ℝ)^L
  have hZ : 0<Z := by dsimp [Z]; positivity
  have hP : p≤Z := by
    change p≤(2:ℝ)^L
    exact hp.trans (by exact_mod_cast schedule_arithmetic L hL)
  have hD : (d:ℝ)≤Z := by
    change (d:ℝ)≤(2:ℝ)^L
    exact_mod_cast hd
  have h6 : (6:ℝ)≤Z := by
    have h : (2:ℝ)^12≤Z := pow_le_pow_right₀ (by norm_num) hL
    norm_num at h
    linarith
  have hPow : (1/256:ℝ)^L=(Z^8)⁻¹ := by
    rw [show (1/256:ℝ)=((2:ℝ)^8)⁻¹ by norm_num,inv_pow,←pow_mul,Nat.mul_comm 8 L,pow_mul]
  calc
    _ ≤ 2*(1/256:ℝ)^L*(3*Z*Z) := by gcongr
    _ = 6/Z^6 := by rw [hPow]; field_simp [hZ.ne']; ring
    _ ≤ 1/Z^4 := by
      apply (div_le_div_iff₀ (by positivity : 0<Z^6) (by positivity : 0<Z^4)).2
      rw [show Z^6=Z^2*Z^4 by ring,one_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [sq_nonneg (Z-6)]
    _ = _ := by
      change 1/Z^4=(Z⁻¹)^4
      rw [inv_pow,one_div]

/-- The comparison floor absorbs ε₀⁴ directly at the manuscript
schedule, without requiring a separate numerical value of T. -/
theorem absorb_floor {A K s : ℕ} (hA : 90≤A) (hK₁ : 16≤K) (hdy : K=2^s) (hAK : A^2≤K)
    {T : ℝ} (hT : (ε₀ A K)^2≤T) :
    (ε₀ A K)^4≤√(a A K)*T := by
  have hK : 1≤K := by omega
  have hq : 0<q A K := q_pos hK
  have hq1 : q A K≤1 := (scheduled_row_inputs hA hK₁ hdy hAK).2.2.1.trans (by norm_num)
  have h4 : 4*A≤K := by
    have h0 := Nat.mul_le_mul_right A (show 4≤A by omega)
    exact h0.trans (by simpa only [pow_two] using hAK)
  have h4' : A≤K/4 := (Nat.le_div_iff_mul_le (by decide : 0<4)).2
    (by simpa only [Nat.mul_comm] using h4)
  have he : ε₀ A K≤a A K := pow_le_pow_of_le_one hq.le hq1 h4'
  have he0 : 0<ε₀ A K := ε₀_pos hK
  have he1 : ε₀ A K≤1 := pow_le_one₀ hq.le hq1
  have he4' : (ε₀ A K)^4≤ε₀ A K := by
    simpa only [pow_one] using (pow_le_pow_of_le_one he0.le he1 (show 1≤4 by decide))
  have he4 : (ε₀ A K)^4≤a A K := he4'.trans he
  have he2 : (ε₀ A K)^2≤√(a A K) := by
    apply (sq_le_sq₀ (sq_nonneg _) (Real.sqrt_nonneg _)).1
    rwa [Real.sq_sqrt (a_pos hK).le,←pow_mul]
  calc
    _ = (ε₀ A K)^2*(ε₀ A K)^2 := by ring
    _ ≤ √(a A K)*T := mul_le_mul he2 hT (sq_nonneg _) (Real.sqrt_nonneg _)

#print axioms inverse_tail
#print axioms absorb_floor
end
end ColdStartV13.VisitInitialNeumannDyadic
