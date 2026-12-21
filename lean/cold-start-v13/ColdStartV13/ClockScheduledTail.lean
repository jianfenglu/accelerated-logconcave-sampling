import ColdStartV13.QuadratureTensor
import ColdStartV13.Precision

/-!
# Explicit negligible error budget for the Appendix A pure clock slice

Here L is the manuscript's `bits A K s`, M₀ its interpolation
cutoff, and N₀=M₀² the pure-u polynomial degree. The derivative cap
provided by the scheduled pure-u analysis is √d L^(45L).
-/
namespace ColdStartV13.ClockScheduledTail
open ColdStartV13.QuadratureTensor
noncomputable section

private theorem exponent_budget {m A j : ℕ} (hm : 32 ≤ m) (hA : 2*(j+150) ≤ A) :
    (136+j)*m+6*A+4 ≤ (A-1)*(m-3) := by
  have h1 : (136+j)*m ≤ (A-1)*(m-16) := calc
    _ ≤ (136+j)*(2*(m-16)) := Nat.mul_le_mul_left _ (by omega)
    _ = (2*(136+j))*(m-16) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have h2 : 6*A+4 ≤ (A-1)*13 := by omega
  calc
    _ = (136+j)*m+(6*A+4) := by ring
    _ ≤ (A-1)*(m-16)+(A-1)*13 := add_le_add h1 h2
    _ = _ := by rw [← Nat.mul_add]; congr 1; omega

set_option maxHeartbeats 950000 in
/-- Numerical part of `O(ε₀^∞)`: for each target power `j`, one can
choose the absolute manuscript constant `A` large enough. The result
bounds both unchanged pure-u DCT-I errors with zero hidden constants. -/
theorem actual_u_tail_budget {A K s d j : ℕ}
    (hK : 16 ≤ K) (hdyadic : K=2^s) (hAK : A^2≤K)
    (hA : 2*(j+150)≤A) (hd : (d:ℝ)≤Precision.W K) :
    let m := Precision.bits A K s
    let k := m-4
    let M := Precision.M₀ A K
    let p := M^2
    let B := Real.sqrt (d:ℝ)*(m:ℝ)^(45*m)
    0<p ∧ M≤p+1 ∧ 2*(k+4)≤M ∧
    (1+valueNorm p)*baseError M k B≤(Precision.ε₀ A K)^j ∧
    (2+slopeNorm p)*baseError M k B≤(Precision.ε₀ A K)^j := by
  intro m k M p B
  have hK2 : 2≤K := by omega
  have hK2R : (2:ℝ)≤K := by exact_mod_cast hK2
  have hKR : (1:ℝ)≤K := by linarith
  have hK0 : 0<(K:ℝ) := by linarith
  have hAN : 1≤A := by omega
  have hs : 0<s := by cases s <;> simp_all
  have hmLow : K^2≤m := by
    change K^2≤K^2*(s*A)
    exact (Nat.mul_one _).symm.le.trans (Nat.mul_le_mul_left _ (Nat.mul_pos hs (by omega)))
  have hm32 : 32≤m := (show 32≤16^2 by decide).trans
    ((Nat.pow_le_pow_left hK 2).trans hmLow)
  have hmHigh : m≤K^3 := Precision.bits_le hK hdyadic hAK
  have hmHighR : (m:ℝ)≤(K:ℝ)^3 := by exact_mod_cast hmHigh
  have hk : k+4=m := by dsimp [k]; omega
  have hk1 : k+1=m-3 := by dsimp [k]; omega
  have hMr : (M:ℝ)=(K:ℝ)^A := by simp only [M,Precision.M₀,Nat.cast_pow]
  have hM2 : 2≤M := hK2.trans ((pow_one K).symm.le.trans (Nat.pow_le_pow_right (by omega) hAN))
  have hM1R : (1:ℝ)≤M := by exact_mod_cast (show 1≤M by omega)
  have hp1 : 1≤p := one_le_pow₀ (by omega)
  have hp1R : (1:ℝ)≤p := by exact_mod_cast hp1
  have hMp : M≤p := (pow_one M).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hfreq : 2*(k+4)≤M := calc
    _ = 2*m := by rw [hk]
    _ ≤ 2*K^3 := Nat.mul_le_mul_left _ hmHigh
    _ ≤ K^4 := by rw [pow_succ]; exact (Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_left _ hK2)
    _ ≤ M := Nat.pow_le_pow_right (by omega) (by omega)
  have hbig : (K:ℝ)^(A-1)≤((M-1:ℕ):ℝ) := by
    have hZ : 1≤K^(A-1) := one_le_pow₀ (by omega)
    have hId : K^(A-1)*K=M := by
      rw [← pow_succ,show A-1+1=A by omega]
      rfl
    have hDb : K^(A-1)*2≤M := (Nat.mul_le_mul_left _ hK2).trans_eq hId
    exact_mod_cast (show K^(A-1)≤M-1 by omega)
  let D : ℝ := ((M-1:ℕ):ℝ)^(k+1)
  have hD : 0<D := by
    have h : (0:ℝ)<((M-1:ℕ):ℝ) := by exact_mod_cast (show 0<M-1 by omega)
    exact pow_pos h _
  have hDlow : (K:ℝ)^((A-1)*(m-3))≤D := by
    dsimp [D]
    rw [hk1,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hbig _
  have hDim : Real.sqrt (d:ℝ)≤(K:ℝ)^m := by
    have hW : 1≤Precision.W K := one_le_pow₀ hKR
    have hDsq : (d:ℝ)≤(Precision.W K)^2 :=
      hd.trans (by simpa only [pow_one] using pow_le_pow_right₀ hW (show 1≤2 by decide))
    exact ((Real.sqrt_le_iff).mpr ⟨by positivity,hDsq⟩).trans
      (pow_le_pow_right₀ hKR hmLow)
  have hJet : (m:ℝ)^(45*m)≤(K:ℝ)^(135*m) := by
    calc
      _ ≤ ((K:ℝ)^3)^(45*m) := pow_le_pow_left₀ (by positivity) hmHighR _
      _ = _ := by rw [← pow_mul]; congr 1; omega
  have hBcap : B≤(K:ℝ)^(136*m) := by
    calc
      _ ≤ (K:ℝ)^m*(K:ℝ)^(135*m) := mul_le_mul hDim hJet (by positivity) (by positivity)
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hp6 : (p:ℝ)^3=(K:ℝ)^(6*A) := by
    have hpR : (p:ℝ)=(M:ℝ)^2 := Nat.cast_pow _ _
    rw [hpR,hMr,← pow_mul,← pow_mul]
    congr 1
    omega
  have hN : 2*(2+slopeNorm p)*B≤(K:ℝ)^(136*m+6*A+4) := by
    have h0 : (1:ℝ)≤(p:ℝ)^3 := one_le_pow₀ hp1R
    have h16 : (16:ℝ)≤(K:ℝ)^4 := by
      exact (show (16:ℝ)=(2:ℝ)^4 by norm_num).le.trans (pow_le_pow_left₀ (by norm_num) hK2R _)
    calc
      _ ≤ (16*(p:ℝ)^3)*B := mul_le_mul_of_nonneg_right (by dsimp [slopeNorm]; linarith) (by positivity)
      _ ≤ ((K:ℝ)^4*(p:ℝ)^3)*(K:ℝ)^(136*m) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h16 (by positivity)) hBcap (by positivity) (by positivity)
      _ = _ := by rw [hp6,← pow_add,← pow_add]; congr 1; omega
  let R : ℝ := (2:ℝ)^(m*j)
  have hR : 0<R := by dsimp [R]; positivity
  have heR : (Precision.ε₀ A K)^j=1/R := by
    rw [Precision.ε₀_dyadic hK hdyadic,inv_pow,← pow_mul,one_div]
  have hND : (2*(2+slopeNorm p)*B)*R≤D := by
    have hRp : R≤(K:ℝ)^(m*j) := pow_le_pow_left₀ (by norm_num) hK2R _
    calc
      _ ≤ (K:ℝ)^(136*m+6*A+4)*(K:ℝ)^(m*j) :=
        mul_le_mul hN hRp hR.le (by positivity)
      _ = (K:ℝ)^((136+j)*m+6*A+4) := by rw [← pow_add]; congr 1; ring
      _ ≤ (K:ℝ)^((A-1)*(m-3)) := pow_le_pow_right₀ hKR (exponent_budget hm32 hA)
      _ ≤ _ := hDlow
  have hSlope : (2+slopeNorm p)*baseError M k B≤(Precision.ε₀ A K)^j := by
    rw [heR,baseError]
    change (2+slopeNorm p)*((2*B)/D) ≤ 1/R
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hD hR).mpr
    rwa [one_mul,show (2+slopeNorm p)*(2*B)=2*(2+slopeNorm p)*B by ring]
  have hpn : (p:ℝ)≤(p:ℝ)^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hp1R (show 1≤3 by decide)
  have hNorm : 1+valueNorm p≤2+slopeNorm p := by
    dsimp [valueNorm,slopeNorm]
    linarith
  have hBase : 0≤baseError M k B := by unfold baseError B; positivity
  exact ⟨by omega,by omega,hfreq,(mul_le_mul_of_nonneg_right hNorm hBase).trans hSlope,hSlope⟩

end
end ColdStartV13.ClockScheduledTail

#print axioms ColdStartV13.ClockScheduledTail.actual_u_tail_budget
