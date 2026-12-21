
import ColdStartV13.ModerateInitializationBudget
import ColdStartV13.ModerateFinalBudget
import ColdStartV13.VisitPrecisionAverage

/-! The small entropy tail in the actual path bracket is on the precise
xi*K scale in T, for the selected moderate branch (no extra lower bound
on xi is assumed). -/
namespace ColdStartV13.ClockSelectedTableTail
open ColdStartV13.Precision ColdStartV13.ModerateInitializationBudget ColdStartV13.ModerateFinalBudget
open ColdStartV13.VisitPrecisionAverage
noncomputable section

theorem selected_entropy_tail_xi {A cutoff d : ℕ} {κ ε : ℝ}
    (hAB : 16*(cutoff+10)≤A) (hκ : 1≤κ) (hκu : κ≤size d ε ^ cutoff) :
    let s := depthExponent A (size d ε)
    let K := 2^s
    let L := bits A K s
    10*(a A K)*(endPoint L+2)*Real.exp (1-100*(L:ℝ)) ≤
      (10*(endPoint L+2))*(ξ A K κ) := by
  intro s K L
  obtain ⟨hAK,_,_,_,_,heDy,hgrowth⟩ := selected_small_growth (d:=d) hAB (zero_le_one.trans hκ) hκu
  have hpars := selected_start_parameters (d:=d) hAB hκ hκu
  change 0<a A K ∧ a A K≤1 ∧ 1≤L ∧ _ at hpars
  have hL : 1≤(L:ℝ) := by exact_mod_cast hpars.2.2.1
  have hK : 1≤K := Nat.one_le_pow _ 2 (by decide)
  let e := ε₀ A K
  let θ := ξ A K κ
  change e=((2:ℝ)^L)⁻¹ at heDy
  have he : 0<e := ε₀_pos hK
  have he1 : e≤1 := by rw [heDy]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hθ : 0<θ := by change 0<(1/32:ℝ)*√(m A K κ); positivity [m_pos (A:=A) hK (by linarith : 0≤κ)]
  let N := steps A K s κ
  have hN : (A:ℝ)*(L:ℝ) ≤ (N:ℝ)*θ :=
    (div_le_iff₀ hθ).mp (Nat.le_ceil _)
  have hAL : (1:ℝ)≤(A:ℝ)*(L:ℝ) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1≤A by omega)) hL
  have hinv : θ⁻¹≤(N:ℝ) := (inv_le_iff_one_le_mul₀ hθ).2 (hAL.trans hN)
  have hg := small_growth_inverse_sqrt he he1 hgrowth
  change (N:ℝ)+_ ≤(√e)⁻¹ at hg
  have hInv2 := hinv.trans (by linarith only [hg,Real.sqrt_nonneg ((d:ℝ)*L/m A K κ)] :
    (N:ℝ) ≤ (√e)⁻¹)
  have hsθ : √e≤θ := (inv_le_inv₀ hθ (Real.sqrt_pos.mpr he)).1 hInv2
  have hse1 : √e≤1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt he1
  have heθ : e≤θ := (by nlinarith [Real.sq_sqrt he.le,mul_nonneg (Real.sqrt_nonneg e) (sub_nonneg.mpr hse1)] : e≤√e).trans hsθ
  have hExp : Real.exp (1-100*(L:ℝ))≤e := by
    rw [heDy]
    apply (Real.log_le_log_iff (Real.exp_pos _) (by positivity)).mp
    rw [Real.log_exp,Real.log_inv,Real.log_pow]
    have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    nlinarith only [hl,hL,mul_nonneg (show 0≤(L:ℝ) by positivity) (show 0≤1-Real.log 2 by linarith)]
  have hP : 0≤endPoint L+2 := by unfold endPoint; positivity
  calc
    _ ≤ 10*1*(endPoint L+2)*Real.exp (1-100*(L:ℝ)) := by
      gcongr; exact hpars.2.1
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hExp.trans heθ) (mul_nonneg (by norm_num : (0:ℝ)≤10) hP)
end
end ColdStartV13.ClockSelectedTableTail
