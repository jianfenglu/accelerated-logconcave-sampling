import ColdStartV13.StandardAxiomAudit
import ColdStartV13.ModerateFinalBudget
import ColdStartV13.KineticTerminal

/-! Exact dyadic schedule closure for the source kinetic constants.
No condition on the chosen accuracy besides the manuscript's input range
and no separate smallness or exponential cutoff assumption. -/
namespace ColdStartV13.KineticScheduledTerminalNumbers
open ColdStartV13.Precision ColdStartV13.ModerateFinalBudget ColdStartV13.KineticTerminal
noncomputable section

theorem selected_kinetic_terminal_numbers {A cutoff d : ℕ} {κ ε V0 : ℝ}
    (hAB : 16*(cutoff+10) ≤ A) (hA : 262144 ≤ A) (hκ : 1 ≤ κ)
    (hκu : κ ≤ size d ε ^ cutoff) (heε : 0 < ε) (heε₁ : ε ≤ 1/4) (hV0 : 0 ≤ V0) :
    let s := depthExponent A (size d ε)
    let K := 2^s
    let L := bits A K s
    let e := ε₀ A K
    let θ := ξ A K κ
    let N := steps A K s κ
    V0 ≤ 8*(d:ℝ)*(L:ℝ) →
      0 < θ ∧ θ ≤ 1 ∧ 0 < e ∧ e^2 ≤ θ/524288 ∧
      8*(Real.exp (-(N:ℝ)*(θ/131072))*V0+262144*e^2/θ) ≤ 2*e := by
  intro s K L e θ N hInit
  obtain ⟨hAK,hfit,hfour,_,_,heDy,hgrowth⟩ :=
    selected_small_growth (d:=d) hAB (show 0 ≤ κ by linarith) hκu
  have hK : 1 ≤ K := Nat.one_le_pow s 2 (by decide)
  have hK16 : 16 ≤ K := by
    change A^2 ≤ K at hAK
    nlinarith only [hAK,hA]
  have hLnat : 1 ≤ L := by
    have hs := exponent_ge_four hK16 (s:=s) rfl
    change 1 ≤ K^2*(s*A)
    have hp : 0 < K^2*(s*A) :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.mul_pos (by omega) (by omega))
    omega
  have hL : (1:ℝ) ≤ L := by exact_mod_cast hLnat
  have he : 0 < e := ε₀_pos hK
  have he₁ : e ≤ 1 := by
    change e = ((2:ℝ)^L)⁻¹ at heDy
    rw [heDy,inv_le_one₀ (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have ha : 0 < a A K := a_pos hK
  have hm : 0 < m A K κ := m_pos hK (by linarith)
  have hm₁ : m A K κ ≤ 1 := by
    unfold m
    apply (div_le_one (by linarith only [hκ,ha])).2
    linarith only [hκ]
  have hθ : 0 < θ := by change 0 < (1/32:ℝ)*√(m A K κ); positivity
  have hθ₁ : θ ≤ 1 := by
    have hs := Real.sqrt_le_sqrt hm₁
    change (1/32:ℝ)*√(m A K κ) ≤ 1
    rw [Real.sqrt_one] at hs
    linarith only [hs]
  have htime : (A:ℝ)*(L:ℝ) ≤ (N:ℝ)*θ := (div_le_iff₀ hθ).1 (Nat.le_ceil _)
  have hAL : (1:ℝ) ≤ (A:ℝ)*(L:ℝ) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1≤A by omega)) hL
  have hGrowth : (N:ℝ)+√((d:ℝ)*(L:ℝ)/m A K κ) ≤ e^(-(1:ℝ)/16) := by
    simpa only [neg_div] using hgrowth
  have hdL : (d:ℝ)*(L:ℝ) ≤ e^(-(1:ℝ)/8) ∧ θ⁻¹ ≤ e^(-(1:ℝ)/16) :=
    smallGrowth_terminal hm hm₁ (by positivity) hθ he hAL htime hGrowth
  have hePow : e = (2:ℝ)^(-(L:ℝ)) := by
    change e = ((2:ℝ)^L)⁻¹ at heDy
    rw [heDy,Real.rpow_neg (by norm_num),Real.rpow_natCast]
  have hExp := exp_cutoff he (scheduled_cutoff (by exact_mod_cast hA) (by positivity) hePow htime)
  have hRoot : (8+262144:ℝ)*8*√e ≤ ε :=
    chosen_epsilon_compensates (A:=A) (K:=K) (d:=d) (j:=6) heε hK hfour hfit
      (by omega) (by norm_num) (by norm_num)
  have hPos : 0 ≤ (8+262144:ℝ)*8 := by norm_num
  have hSmall : 524288*√e ≤ 1 := by
    have hC : (524288:ℝ) ≤ (8+262144)*8 := by norm_num
    linarith only [mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg e),hRoot,heε₁]
  have hpow (t : ℝ) (ht : -(1/2:ℝ) ≤ t) : e^2*e^t ≤ e*√e := by
    have heq : e*√e = e^((1:ℝ)+1/2) := by
      rw [Real.rpow_add he,Real.rpow_one,← Real.sqrt_eq_rpow]
    rw [heq,← Real.rpow_natCast,← Real.rpow_add he]
    apply Real.rpow_le_rpow_of_exponent_ge he he₁
    push_cast
    linarith only [ht]
  have hN : e^2/θ ≤ e*√e := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left hdL.2 (sq_nonneg _)).trans (hpow _ (by norm_num))
  have hEsmall : e^2 ≤ θ/524288 := by
    have hsq : e*√e ≤ √e := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right he₁ (Real.sqrt_nonneg e)
    have ht : e^2/θ ≤ (1:ℝ)/524288 :=
      (hN.trans hsq).trans ((le_div_iff₀ (by norm_num : (0:ℝ)<524288)).2 (by linarith only [hSmall]))
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<524288)).2
    have hu := (div_le_iff₀ hθ).1 ht
    linarith only [mul_le_mul_of_nonneg_right hu (by norm_num : 0≤(524288:ℝ))]
  have hF : Real.exp (-(N:ℝ)*(θ/131072))*V0 ≤ 8*(e*√e) := by
    calc
      _ ≤ e^2*V0 := mul_le_mul_of_nonneg_right hExp hV0
      _ ≤ e^2*(8*((d:ℝ)*(L:ℝ))) := mul_le_mul_of_nonneg_left (by linarith only [hInit]) (sq_nonneg _)
      _ ≤ e^2*(8*e^(-(1:ℝ)/8)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdL.1 (by norm_num)) (sq_nonneg _)
      _ = 8*(e^2*e^(-(1:ℝ)/8)) := by ring
      _ ≤ 8*(e*√e) := mul_le_mul_of_nonneg_left (hpow _ (by norm_num)) (by norm_num)
  refine ⟨hθ,hθ₁,he,hEsmall,?_⟩
  calc
    _ ≤ 8*((8+262144)*(e*√e)) := by
      rw [mul_div_assoc]
      linarith only [hF,mul_le_mul_of_nonneg_left hN (by norm_num : 0≤(262144:ℝ))]
    _ = ((8+262144)*8*√e)*e := by ring
    _ ≤ ε*e := mul_le_mul_of_nonneg_right hRoot he.le
    _ ≤ 2*e := mul_le_mul_of_nonneg_right (by linarith only [heε₁]) he.le

end
end ColdStartV13.KineticScheduledTerminalNumbers

#print axioms ColdStartV13.KineticScheduledTerminalNumbers.selected_kinetic_terminal_numbers

#assert_standard_axioms ColdStartV13.KineticScheduledTerminalNumbers.selected_kinetic_terminal_numbers
