import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Explicit negligible fourth-tail threshold for the Appendix B
matrix entropy test. The numerical precision and dimension envelopes
are inputs; the full physical-average operator is not used here. -/
namespace ColdStartV13.VisitSpectralTailDecay
open Real

noncomputable def threshold (B L v : ℝ) : ℝ := 4*v^2*(B+20)^2*L

set_option maxHeartbeats 240000 in
theorem spectral_tail_negligible {B L v d : ℝ} (hB : 0 ≤ B) (hL : 1 ≤ L)
    (hv : 10 ≤ v) (hvL : v ≤ exp L) (hdL : d ≤ exp L) :
    let b := threshold B L v
    let k := 4*v^2
    2*v ≤ b ∧ 8*d*exp (-(b-1)/k)*(b^4+24*k^4) ≤ (2:ℝ)^(-L*B) := by
  dsimp only
  let A := B+20
  let k := 4*v^2
  let b := k*A^2*L
  have hAA : 20 ≤ A := by dsimp [A]; linarith
  have hA : 0 ≤ A := by linarith
  have hL₀ : 0 ≤ L := by linarith
  have hv₀ : 0 ≤ v := by linarith
  have hk : 0 < k := by dsimp [k]; positivity
  have hk₁ : 1 ≤ k := by
    have ht := pow_le_pow_left₀ (by norm_num : 0 ≤ (10:ℝ)) hv (2:ℕ)
    dsimp [k]
    nlinarith
  have hA₂ : 1 ≤ A^2 := by
    have ht := pow_le_pow_left₀ (by norm_num : 0 ≤ (20:ℝ)) hAA (2:ℕ)
    nlinarith
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hbk : k ≤ b := by
    dsimp [b]
    nlinarith [mul_nonneg hk.le (sub_nonneg.mpr hA₂),
      mul_nonneg (mul_nonneg hk.le (sq_nonneg A)) (sub_nonneg.mpr hL)]
  have hBound : 2*v ≤ b :=
    (by dsimp [k]; nlinarith [mul_nonneg hv₀ (show 0 ≤ v-10 by linarith)] : 2*v ≤ k).trans hbk
  refine ⟨hBound,?_⟩
  change 8*d*exp (-(b-1)/k)*(b^4+24*k^4) ≤ (2:ℝ)^(-L*B)
  have hAe : A ≤ exp A := by linarith [add_one_le_exp A]
  have hLe : L ≤ exp L := by linarith [add_one_le_exp L]
  have hkE : k ≤ 4*exp (2*L) := by
    rw [show 2*L = (2:ℕ)*L from by norm_num,exp_nat_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv₀ hvL 2) (by norm_num)
  have hAe2 : A^2 ≤ exp (2*A) := by
    rw [show 2*A = (2:ℕ)*A from by norm_num,exp_nat_mul]
    exact pow_le_pow_left₀ hA hAe 2
  have hbE : b ≤ 4*exp (3*L+2*A) := calc
    b ≤ (4*exp (2*L))*exp (2*A)*exp L :=
      mul_le_mul (mul_le_mul hkE hAe2 (sq_nonneg A) (by positivity)) hLe hL₀ (by positivity)
    _ = _ := by
      rw [show 3*L+2*A = (2*L+2*A)+L by ring,exp_add,exp_add]
      ring
  let S := 12*L+8*A
  have hb4 : b^4 ≤ 256*exp S := calc
    b^4 ≤ (4*exp (3*L+2*A))^4 := pow_le_pow_left₀ hb hbE 4
    _ = _ := by
      rw [mul_pow,←exp_nat_mul]
      norm_num [S]
      ring_nf
  have hk4 : k^4 ≤ 256*exp S := (pow_le_pow_left₀ hk.le hbk 4).trans hb4
  have hsum : b^4+24*k^4 ≤ 6400*exp S := by linarith
  have hconst : (51200:ℝ) ≤ exp 16 := by
    have h2 : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
    apply (show (51200:ℝ) ≤ (2:ℝ)^16 by norm_num).trans
    rw [show (16:ℝ) = (16:ℕ)*(1:ℝ) by norm_num,exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) h2 16
  let t := -(b-1)/k
  have ht1 : t ≤ -(A^2*L)+1 := by
    have he : t = -(A^2*L)+1/k := by dsimp [t,b]; field_simp; ring
    rw [he]
    have hh : 1/k ≤ (1:ℝ) := (div_le_iff₀ hk).mpr (by simpa only [one_mul] using hk₁)
    exact add_le_add_right hh _
  have hPoly : B+13+8*A+17 ≤ A^2 := by dsimp [A]; nlinarith [sq_nonneg B]
  have hExp : 16+L+t+S ≤ -L*B := by
    have hm := mul_le_mul_of_nonneg_right hPoly hL₀
    have hA17 : 0 ≤ 8*A+17 := by positivity
    have hL17 := mul_le_mul_of_nonneg_left hL hA17
    dsimp [S]
    nlinarith
  have hLog : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
  have hLogTerm : -L*B ≤ log 2*(-L*B) :=
    by simpa using mul_le_mul_of_nonpos_right hLog (show -L*B ≤ 0 from mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL₀) hB)
  calc
    _ ≤ 8*exp L*exp t*(6400*exp S) := by
      have hdexp : 8*d*exp t ≤ 8*exp L*exp t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdL (by norm_num)) (exp_pos _).le
      exact mul_le_mul hdexp hsum (by positivity) (by positivity)
    _ = 51200*exp (L+t+S) := by rw [exp_add (x:=L+t) (y:=S),exp_add (x:=L) (y:=t)]; ring
    _ ≤ exp 16 * exp (L+t+S) := mul_le_mul_of_nonneg_right hconst (exp_pos _).le
    _ = exp (16+L+t+S) := by
      rw [show 16+L+t+S = 16+(L+t+S) by ring]
      exact (exp_add (x:=16) (y:=L+t+S)).symm
    _ ≤ exp (log 2*(-L*B)) := exp_le_exp_of_le (hExp.trans hLogTerm)
    _ = _ := (Real.rpow_def_of_pos (by norm_num : 0 < (2:ℝ)) _).symm

theorem spectral_tail_negligible_log {B L v d : ℝ} (hB : 0 ≤ B) (hL : 1 ≤ L)
    (hv : 10 ≤ v) (hvL : log v ≤ L) (hd : 0 < d) (hdL : log d ≤ L) :
    let b := threshold B L v
    let k := 4*v^2
    2*v ≤ b ∧ 8*d*exp (-(b-1)/k)*(b^4+24*k^4) ≤ (2:ℝ)^(-L*B) := by
  have hv₀ : 0 < v := by linarith
  exact spectral_tail_negligible hB hL hv
    (by simpa only [exp_log hv₀] using exp_le_exp_of_le hvL)
    (by simpa only [exp_log hd] using exp_le_exp_of_le hdL)

end ColdStartV13.VisitSpectralTailDecay

open ColdStartV13.VisitSpectralTailDecay
#print axioms spectral_tail_negligible
#print axioms spectral_tail_negligible_log
