import ColdStartV13.VisitPostChartPhysicalRaw
import ColdStartV13.Precision
namespace ColdStartV13.VisitPostChartClockRank
open ColdStartV13.Precision
theorem parameters {A B d:ℕ} {ε κ:ℝ} (hA:16*(B+10)≤A) (hκ:0≤κ) (hmod:κ≤size d ε^B) :
    let s:=depthExponent A (size d ε)
    let K:=2^s
    let R:ℝ:=(2:ℝ)^bits A K s
    (d:ℝ)≤R ∧ 0<ξ A K κ ∧ (ξ A K κ)⁻¹≤R := by
  intro s K R
  obtain ⟨hcut,hfit,h4,_,hbits,hdya,_⟩ := selected_small_growth hA hκ hmod
  change A^2≤K at hcut
  change size d ε≤W K at hfit
  change ε₀ A K=R⁻¹ at hdya
  have hw := W_ge (K:=K) (by nlinarith)
  have hw1 : 1≤W K := by linarith
  have hR : (W K)^A=R := by
    have h:=congrArg Inv.inv hdya
    rw [inv_ε₀ h4,inv_inv] at h;exact h
  have hW : W K≤R := (le_self_pow₀ hw1 (by omega : A≠0)).trans_eq hR
  have hu : 0≤size d ε := (show (0:ℝ)≤16 by norm_num).trans (le_max_right _ _)
  have hM := m_pos (A:=A) (show 1≤K by nlinarith) hκ
  have hξ : 0<ξ A K κ := by unfold ξ;positivity
  refine ⟨(show (d:ℝ)≤size d ε from (le_max_left _ _).trans (le_max_left _ _)).trans (hfit.trans hW),hξ,?_⟩
  have hs : 4≤s:=exponent_ge_four (show 16≤K by nlinarith) rfl
  have hKne : K≠0 := pow_ne_zero _ (by decide : (2:ℕ)≠0)
  have hsne : s≠0 := by omega
  have hAne : A≠0 := by omega
  have hB : 1≤bits A K s := by unfold bits;exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hKne) (mul_ne_zero hsne hAne))
  have hAL : (1:ℝ)≤(A:ℝ)*bits A K s := one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1≤A by omega)) (by exact_mod_cast hB)
  have hsteps:=steps_le (A:=A) (K:=K) (s:=s) (B:=B) (by nlinarith) hcut hbits hκ (hmod.trans (pow_le_pow_left₀ hu hfit _))
  calc
    _ = 1/ξ A K κ := by rw [one_div]
    _ ≤ (A:ℝ)*bits A K s/ξ A K κ := div_le_div_of_nonneg_right hAL hξ.le
    _ ≤ (steps A K s κ:ℝ) := Nat.le_ceil _
    _ ≤ _ := hsteps
    _ ≤ _ := (pow_le_pow_right₀ hw1 (by omega : B+9≤A)).trans_eq hR
end ColdStartV13.VisitPostChartClockRank
#print axioms ColdStartV13.VisitPostChartClockRank.parameters


